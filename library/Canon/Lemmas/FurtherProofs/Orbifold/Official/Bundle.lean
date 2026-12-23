/-
The metric of a bifold and its bundles of quaternion algebras.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.BundleIso
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.FrameMap
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FrameChange
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Moves

/-!
# The Riemannian orbifold of a bifold

The moves of the orbifold of a bifold are changes of charts.  So they are isometries for the metric
of the bifold, and its bundles with connections are invariant: the moves lift to them by the changes
of frames, which extend to the singular points.

## Main definitions

* `FurtherProofs.Orbifold.Official.metricFrame`: the orbifold with the metric.
* `FurtherProofs.Orbifold.Official.quaternionBundle`: the bundle of quaternion algebras.

## Main results

* `FurtherProofs.Orbifold.Official.isIsometry_move`: moves are isometries.
* `FurtherProofs.Orbifold.Official.isInvariant_overQuaternions`: bundles are invariant.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb GaugeAnalysis
open GaugeAnalysis.ConvexCharts (inv inv_spec)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot.Official (coordinates exists_contDiff_quaternionTurn
  exists_mfderiv_frame formValue_apply imAction imAction_coe imAction_mul_apply quaternionTurn
  quaternionTurn_eq quaternionTurn_mul quaternionTurn_mul_apply re_add_imQuaternion_vecPart)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))

/-- The frames of the charts on the manifold over the bifold. -/
def overFrame : InstantonKnot.MetricFrame 𝓘(ℝ, Coord n) (Over A) n :=
  (InstantonKnot.Official.frameCover (overMetric g) (isOriented_overAtlas A)
    fun i => hA i.1).toMetricFrame

include ho in
theorem isIsometry_move (m : Move 𝓘(ℝ, Coord n) (Bifold A)) :
    (overFrame g hA).IsIsometry (overFrame g hA) (move m) := by
  refine ⟨contMDiffOn_move m, contMDiffOn_move_symm m, fun y hy => ?_⟩
  obtain ⟨U, ψ, hl, hx, he⟩ := exists_isLift_move hy
  have h1 := (contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hy)
  rw [← y.mk_coord] at h1
  have h2 := exists_mfderiv_frame (A := overAtlas A) (A' := overAtlas A) (i := y.index)
    (j := Over.index (move m y)) (overMetric g) (isOriented_overAtlas A) (fun i => hA i.1)
    (overMetric g) (isOriented_overAtlas A) (fun i => hA i.1) y.coord_mem (hl.2.2.1 hx)
    ((hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hx)).differentiableAt (by simp))
    (g.gram_lift _ _ _ _ hl _ hx) (ho _ _ _ _ hl _ hx) (h1.mdifferentiableAt (by simp))
    (by filter_upwards [hl.1.mem_nhds hx] with x hx using (he x hx).2)
  exact (show (overAtlas A).chart y.index y.coord = y from y.mk_coord) ▸ h2

/-- The bundle with a connection on the manifold over the bifold. -/
def overQuaternions {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B) :
    InstantonKnot.QuaternionBundle (overFrame g hA) :=
  InstantonKnot.Official.quaternionBundle (overMetric g) (isOriented_overAtlas A)
    (fun i => hA i.1) (isConnection_overForm hB)

/-- The change of frames of a bundle along a move, also at the singular points. -/
def rotation (P : BifoldBundle A) (m : Move 𝓘(ℝ, Coord n) (Bifold A)) (y : Over A) : End3 :=
  limUnder (𝓝[regular] y) fun z => P.transition z.index (Over.index (move m z)) z.coord
    (Over.coord (move m z))

/-- Near `y` the move `m` is the change of charts `ψ`, with the change of frames `k`. -/
private structure IsLifted (P : BifoldBundle A) (m : Move 𝓘(ℝ, Coord n) (Bifold A)) (y : Over A)
    (U : Set (Coord n)) (ψ : Coord n → Coord n) (k : Coord n → End3) : Prop where
  isFrameChange : IsFrameChange P y.index (Over.index (move m y)) U ψ k
  mem : y.coord ∈ U
  move_mk (x) : x ∈ U → Over.mk y.index x ∈ (move m).source ∧
    move m (Over.mk y.index x) = Over.mk (Over.index (move m y)) (ψ x)

section Rotation

variable {P : BifoldBundle A} {m : Move 𝓘(ℝ, Coord n) (Bifold A)} {y z : Over A}
  {U : Set (Coord n)} {ψ : Coord n → Coord n} {k : Coord n → End3}

private theorem exists_isLifted (P : BifoldBundle A) (hy : y ∈ (move m).source) :
    ∃ U ψ k, IsLifted P m y U ψ k := by
  obtain ⟨U, ψ, hl, hx, he⟩ := exists_isLift_move hy
  obtain ⟨k, hk⟩ := exists_isFrameChange P hl
  exact ⟨U, ψ, k, hk, hx, he⟩

private theorem IsLifted.eventually (h : IsLifted P m y U ψ k) : ∀ᶠ z : Over A in 𝓝 y,
    IsLifted P m z U ψ k ∧ z ∈ (move m).source ∧ Over.coord (move m z) = ψ z.coord := by
  rw [y.nhds_eq, eventually_map]
  filter_upwards [h.isFrameChange.isLift.1.mem_nhds h.mem] with x hx
  have h1 := h.move_mk x hx
  have h2 : (Over.mk y.index x).coord = x := Over.coord_mk (h.isFrameChange.isLift.2.1 hx)
  have h3 : Over.index (move m (Over.mk y.index x)) = Over.index (move m y) := by
    rw [h1.2, Over.index_mk]
  refine ⟨⟨?_, h2.symm ▸ hx, ?_⟩, h1.1, ?_⟩
  · rw [h3, Over.index_mk]
    exact h.isFrameChange
  · rw [h3, Over.index_mk]
    exact h.move_mk
  · rw [h1.2, h2, Over.coord_mk (h.isFrameChange.isLift.2.2.1 hx)]

private theorem neBot_regular (y : Over A) : (𝓝[regular] y).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (dense_regular y)

private theorem IsLifted.tendsto (h : IsLifted P m y U ψ k) : Tendsto (fun z : Over A =>
    P.transition z.index (Over.index (move m z)) z.coord (Over.coord (move m z)))
      (𝓝[regular] y) (𝓝 (k y.coord)) := by
  have h1 : ContinuousAt (fun z : Over A => k z.coord) y :=
    (h.isFrameChange.contDiffOn.continuousOn.continuousAt
      (h.isFrameChange.isLift.1.mem_nhds h.mem)).comp
        Over.contMDiff_coord.continuous.continuousAt
  refine (h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h.eventually] with z hz ⟨h2, _, h3⟩
  rw [h3]
  exact h2.isFrameChange.apply_eq h2.mem (mem_regular_iff.1 hz)

private theorem IsLifted.rotation_eq (h : IsLifted P m y U ψ k) : rotation P m y = k y.coord :=
  have := neBot_regular y
  h.tendsto.limUnder_eq

private theorem isRotation_rotation (P : BifoldBundle A) (hy : y ∈ (move m).source) :
    IsRotation (rotation P m y) := by
  obtain ⟨U, ψ, k, h⟩ := exists_isLifted P hy
  exact h.rotation_eq ▸ h.isFrameChange.isRotation h.mem

end Rotation

theorem tendsto_transition (P : BifoldBundle A) {m : Move 𝓘(ℝ, Coord n) (Bifold A)} {y : Over A}
    (hy : y ∈ (move m).source) : Tendsto (fun z : Over A => P.transition z.index
      (Over.index (move m z)) z.coord (Over.coord (move m z))) (𝓝[regular] y)
        (𝓝 (rotation P m y)) := by
  obtain ⟨U, ψ, k, h⟩ := exists_isLifted P hy
  exact h.rotation_eq ▸ h.tendsto

section Matched

variable {m : Move 𝓘(ℝ, Coord n) (Bifold A)} {y z : Over A} (P : BifoldBundle A)

private theorem isRegularPoint (hy : y ∈ (regular : Set (Over A))) :
    A.IsRegularPoint y.index y.coord := ⟨y.coord_mem, mem_regular_iff.1 hy⟩

private theorem chart_eq (h : proj y = proj z) :
    A.chart y.index y.coord = A.chart z.index z.coord :=
  (chart_coord y).trans (h.trans (chart_coord z).symm)

/-- At a regular point the change of frames is that of the bundle. -/
private theorem rotation_of_regular (hy : y ∈ (move m).source) (hr : y ∈ regular) :
    rotation P m y = P.transition y.index (Over.index (move m y)) y.coord
      (Over.coord (move m y)) := by
  obtain ⟨U, ψ, k, h⟩ := exists_isLifted P hy
  rw [h.rotation_eq, h.eventually.self_of_nhds.2.2]
  exact h.isFrameChange.apply_eq h.mem (mem_regular_iff.1 hr)

/-- The frames at a chosen point are not changed. -/
private theorem rotation_base_lift (x : Bifold A) :
    rotation P (base (lift x : Over A)) (lift x) = 1 := by
  have := neBot_regular (lift x : Over A)
  have h1 := lift_mem_source (lift x : Over A)
  rw [proj_lift] at h1
  refine tendsto_nhds_unique (tendsto_transition P h1) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (base_lift x)] with z hz hz'
  rw [hz', P.transition_self _ _ (isRegularPoint hz)]

/-- At matched points the changes of frames compose. -/
private theorem rotation_mul (h : IsMatched m y) :
    rotation P m y * rotation P (base y) (lift (proj y)) =
      rotation P (base (move m y)) (lift (proj y)) := by
  obtain ⟨hm, hy | ⟨hy, hb⟩⟩ := h
  · have h1 := lift_mem_source y
    have h2 := lift_mem_source (move m y)
    have h3 := move_base (move m y)
    rw [proj_move m hm] at h2 h3
    have h4 : lift (proj y) ∈ (regular : Set (Over A)) := lift_mem_regular_iff.2 hy
    rw [rotation_of_regular P hm hy, rotation_of_regular P h1 h4, rotation_of_regular P h2 h4,
      move_base, h3]
    exact P.transition_comp _ _ _ _ _ _ (isRegularPoint h4) (isRegularPoint hy)
      (isRegularPoint ((move_mem_regular_iff m hm).2 hy)) (chart_eq (proj_lift _))
        (chart_eq (proj_move m hm).symm)
  · have h1 := rotation_base_lift P (proj y)
    rw [hb]
    rw [← hy] at h1 ⊢
    rw [h1, mul_one]

end Matched

section Derivative

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The differential of a function on the manifold over the bifold. -/
private def differential (f : Over A → V) (y : Over A) : Coord n →L[ℝ] V :=
  mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, V) f y

/-- The differential of a move. -/
private def push (m : Move 𝓘(ℝ, Coord n) (Bifold A)) (y : Over A) : Coord n →L[ℝ] Coord n :=
  mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) (move m) y

variable {P : BifoldBundle A} {B : FrameOneForm A} {m : Move 𝓘(ℝ, Coord n) (Bifold A)} {y : Over A}
  {U : Set (Coord n)} {ψ : Coord n → Coord n} {k : Coord n → End3}

private theorem mdifferentiableAt_coord :
    MDifferentiableAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) Over.coord y :=
  Over.contMDiff_coord.contMDiffAt.mdifferentiableAt (by simp)

private theorem differential_comp_coord {f : Coord n → V} (hf : DifferentiableAt ℝ f y.coord) :
    differential (f ∘ Over.coord) y = (fderiv ℝ f y.coord).comp (differential Over.coord y) := by
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp y hf.mdifferentiableAt mdifferentiableAt_coord

private theorem differential_comp_move (hy : y ∈ (move m).source) {f : Over A → V}
    (hf : MDifferentiableAt 𝓘(ℝ, Coord n) 𝓘(ℝ, V) f (move m y)) :
    differential (f ∘ move m) y = (differential f (move m y)).comp (push m y) :=
  mfderiv_comp y hf (((contMDiffOn_move m).contMDiffAt
    ((move m).open_source.mem_nhds hy)).mdifferentiableAt (by simp))

private theorem IsLifted.differential_push (h : IsLifted P m y U ψ k) :
    (differential Over.coord (move m y)).comp (push m y) =
      (fderiv ℝ ψ y.coord).comp (differential Over.coord y) := by
  have h1 : Over.coord ∘ move m =ᶠ[𝓝 y] ψ ∘ Over.coord := h.eventually.mono fun z hz => hz.2.2
  rw [← differential_comp_move h.eventually.self_of_nhds.2.1 mdifferentiableAt_coord,
    ← differential_comp_coord ((h.isFrameChange.isLift.2.2.2.1.contDiffAt
      (h.isFrameChange.isLift.1.mem_nhds h.mem)).differentiableAt (by simp))]
  exact h1.mfderiv_eq

/-- The value of a one-form on the tangent vector with the given coordinates. -/
private def value (B : FrameOneForm A) (y : Over A) : Coord n →ₗ[ℝ] End3 :=
  ∑ μ, (EuclideanSpace.proj μ : Coord n →L[ℝ] ℝ).toLinearMap.smulRight (B y.index y.coord μ)

private theorem value_apply (B : FrameOneForm A) (y : Over A) (v : Coord n) :
    value B y v = ∑ μ, v μ • B y.index y.coord μ := by
  simp [value]

/-- The law of a connection. -/
private theorem IsLifted.value_mul (h : IsLifted P m y U ψ k) (hB : P.IsConnection B)
    (v : Coord n) : value B (move m y) (fderiv ℝ ψ y.coord v) * k y.coord =
      k y.coord * value B y v - fderiv ℝ k y.coord v := by
  let L : Coord n →ₗ[ℝ] End3 := LinearMap.mulRight ℝ (k y.coord) ∘ₗ value B (move m y) ∘ₗ
    (fderiv ℝ ψ y.coord).toLinearMap
  let L' : Coord n →ₗ[ℝ] End3 := LinearMap.mulLeft ℝ (k y.coord) ∘ₗ value B y -
    (fderiv ℝ k y.coord).toLinearMap
  have h1 : L = L' := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun μ => by
    have h2 := h.isFrameChange.mul_connection hB h.mem μ
    have h3 : value B y (EuclideanSpace.single μ 1) = B y.index y.coord μ := by
      simp [value_apply, ite_smul]
    rw [← h.eventually.self_of_nhds.2.2, ← h3] at h2
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact (congrArg (· * k y.coord) (value_apply B _ _)).trans h2
  exact congrArg (fun L : Coord n →ₗ[ℝ] End3 => L v) h1

/-- The covariant derivative in the chart. -/
private def covariant (B : FrameOneForm A) (f : Over A → ℍ[ℝ]) (y : Over A) :
    Coord n →ₗ[ℝ] ℍ[ℝ] :=
  (differential f y).toLinearMap +
    (imAction.flip (f y) ∘ₗ value B y) ∘ₗ (differential Over.coord y).toLinearMap

/-- The changes of frames keep the covariant derivatives. -/
private theorem covariant_push (hB : P.IsConnection B) (hy : y ∈ (move m).source)
    {φ f : Over A → ℍ[ℝ]} (hφ : MDifferentiableAt 𝓘(ℝ, Coord n) 𝓘(ℝ, ℍ[ℝ]) φ (move m y))
    (hf : MDifferentiableAt 𝓘(ℝ, Coord n) 𝓘(ℝ, ℍ[ℝ]) f y)
    (he : ∀ z, quaternionTurn (rotation P m z) (f z) = φ (move m z)) (w : Coord n) :
    covariant B φ (move m y) (push m y w) =
      quaternionTurn (rotation P m y) (covariant B f y w) := by
  obtain ⟨U, ψ, k, h⟩ := exists_isLifted P hy
  obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
  have hr := isRotation_rotation P hy
  have hk := (h.isFrameChange.contDiffOn.contDiffAt
    (h.isFrameChange.isLift.1.mem_nhds h.mem)).differentiableAt (by simp)
  have h1 : ∀ᶠ z : Over A in 𝓝 y, ∀ p, Λ (k z.coord) p = (p.re : ℍ[ℝ]) + imAction (k z.coord) p ∧
      Λ (k z.coord) p = quaternionTurn (rotation P m z) p := by
    filter_upwards [h.eventually] with z hz p
    have h2 := isRotation_rotation P hz.2.1
    rw [← hz.1.rotation_eq, hΛ' _ h2]
    exact ⟨quaternionTurn_eq h2 p, rfl⟩
  have h2 : MDifferentiableAt 𝓘(ℝ, Coord n) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (fun z : Over A => Λ (k z.coord)) y :=
    ((hΛ.differentiable (by simp) _).comp _ hk).mdifferentiableAt.comp y mdifferentiableAt_coord
  have h3 (p : ℍ[ℝ]) : differential (fun z : Over A => Λ (k z.coord) p) y w =
      imAction (fderiv ℝ k y.coord (differential Over.coord y w)) p := by
    have h4 : HasFDerivAt (fun x => (p.re : ℍ[ℝ]) + imAction (k x) p)
        ((imAction.flip p).toContinuousLinearMap.comp (fderiv ℝ k y.coord)) y.coord :=
      ((imAction.flip p).toContinuousLinearMap.hasFDerivAt.comp y.coord hk.hasFDerivAt).const_add _
    have h5 : (fun z : Over A => Λ (k z.coord) p) =ᶠ[𝓝 y]
        (fun x => (p.re : ℍ[ℝ]) + imAction (k x) p) ∘ Over.coord := h1.mono fun z hz => (hz p).1
    have h6 := differential_comp_coord h4.differentiableAt
    rw [h4.fderiv, differential, ← h5.mfderiv_eq] at h6
    exact congrArg (fun L : Coord n →L[ℝ] ℍ[ℝ] => L w) h6
  let e : Unit → (z : Over A) → TangentSpace 𝓘(ℝ, Coord n) z := fun _ _ => w
  have h4 : φ ∘ move m =ᶠ[𝓝 y] fun z => Λ (k z.coord) (f z) :=
    h1.mono fun z hz => (he z).symm.trans (hz _).2.symm
  have h5 : differential φ (move m y) (push m y w) =
      imAction (fderiv ℝ k y.coord (differential Over.coord y w)) (f y) +
        quaternionTurn (rotation P m y) (differential f y w) := by
    have h6 := differential_comp_move hy hφ
    rw [differential, h4.mfderiv_eq] at h6
    rw [← h3, ← (h1.self_of_nhds _).2]
    exact (congrArg (fun L : Coord n →L[ℝ] ℍ[ℝ] => L w) h6).symm.trans
      ((InstantonKnot.frameDeriv_fun_apply e () h2 hf).trans
        (congrArg (· + _) (InstantonKnot.frameDeriv_fun_apply_const e () h2 (f y)).symm))
  have h6 : differential Over.coord (move m y) (push m y w) =
      fderiv ℝ ψ y.coord (differential Over.coord y w) :=
    congrArg (fun L : Coord n →L[ℝ] Coord n => L w) h.differential_push
  show differential φ (move m y) (push m y w) + imAction (value B (move m y)
    (differential Over.coord (move m y) (push m y w))) (φ (move m y)) =
      quaternionTurn _ (differential f y w +
        imAction (value B y (differential Over.coord y w)) (f y))
  have h7 (c : End3) (p : ℍ[ℝ]) :
      quaternionTurn (rotation P m y) (imAction c p) = imAction (rotation P m y * c) p := by
    rw [quaternionTurn_eq hr, imAction_mul_apply]
    exact add_eq_right.2 Quaternion.coe_zero
  rw [h5, h6, ← he, map_add, h7, quaternionTurn_eq hr (f y), map_add (imAction _), imAction_coe,
    zero_add, ← imAction_mul_apply, h.rotation_eq, h.value_mul hB, map_sub, LinearMap.sub_apply]
  abel

end Derivative

variable {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B)

/-- The gauges of the bundle are the charts. -/
theorem turn_overQuaternions (k : (overFrame g hA).Index) (y : Over A) :
    (overQuaternions g hA hB).turn k y = .refl ℝ ℍ[ℝ] := by
  show InstantonKnot.BundleCover.turn _ k y = _
  unfold InstantonKnot.BundleCover.turn
  split_ifs
  · refine LinearIsometryEquiv.ext fun p => (quaternionTurn_eq FlatModel.isRotation_one p).trans ?_
    exact re_add_imQuaternion_vecPart p
  · rfl

private theorem read_overQuaternions (k : (overFrame g hA).Index) (f : Over A → ℍ[ℝ]) :
    (overQuaternions g hA hB).read k f = f :=
  funext fun y => congrArg (fun e : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => e (f y)) (turn_overQuaternions g hA hB k y)

private theorem index_eq {i : charts A} {y : Over A}
    (h : y ∈ (overAtlas A).chart i '' (overAtlas A).domain i) : y.index = i := by
  obtain ⟨x, -, rfl⟩ := h
  exact Over.index_mk i x

private theorem inv_eq {i : charts A} {y : Over A}
    (h : y ∈ (overAtlas A).chart i '' (overAtlas A).domain i) : inv (overAtlas A) i y = y.coord :=
  (Over.coord_mk (inv_spec h).1).symm.trans (congrArg Over.coord (inv_spec h).2)

private theorem deriv_overQuaternions (f : Over A → ℍ[ℝ]) (a : Fin n) (y : Over A) :
    (overQuaternions g hA hB).deriv a f y = covariant B f y ((overFrame g hA).frame a y) := by
  have h1 := (overFrame g hA).mem_source_index y
  have h2 : coordinates (overAtlas A) ((overFrame g hA).index y).1 y =
      differential Over.coord y := by
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [((overFrame g hA).isOpen_source _).mem_nhds h1] with z hz using inv_eq hz
  rw [InstantonKnot.MetricBundle.deriv, turn_overQuaternions, read_overQuaternions]
  refine congrArg (fun c : End3 => differential f y ((overFrame g hA).frame a y) +
    imAction c (f y)) ((formValue_apply _ _ _ _).trans (Eq.trans ?_ (value_apply B y _).symm))
  rw [h2, inv_eq h1, index_eq h1]
  rfl

private theorem isCovered (m : Move 𝓘(ℝ, Coord n) (Bifold A)) :
    (overQuaternions g hA hB).IsCovered (overQuaternions g hA hB).toMetricBundle (move m)
      fun y => quaternionTurn (rotation P m y) := by
  intro a b y hy _ _
  obtain ⟨U, ψ, k, h⟩ := exists_isLifted P hy
  obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
  refine ((hΛ.contDiffAt.comp _ (h.isFrameChange.contDiffOn.contDiffAt
    (h.isFrameChange.isLift.1.mem_nhds h.mem))).contMDiffAt.comp y
      Over.contMDiff_coord.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [h.eventually] with z hz
  refine ContinuousLinearMap.ext fun p => ?_
  show (overQuaternions g hA hB).turn a (move m z) (quaternionTurn (rotation P m z)
    (((overQuaternions g hA hB).turn b z).symm p)) = Λ (k z.coord) p
  rw [turn_overQuaternions, turn_overQuaternions, ← hz.1.rotation_eq,
    hΛ' _ (isRotation_rotation P hz.2.1)]
  rfl

theorem isInvariant_overQuaternions : IsInvariant (isIsometry_move g ho hA)
    (overQuaternions g hA hB).toMetricBundle fun m y => quaternionTurn (rotation P m y) where
  isCovered := isCovered g hA hB
  deriv_comp {m y φ} a hy hφ := by
    have h1 := (((isCovered g hA hB m).symm (contMDiffOn_move_symm m)).isSmoothAt
      (contMDiffOn_move m) hy hφ).congr_of_eventuallyEq
        (g := fun z => (quaternionTurn (rotation P m z)).symm (φ (move m z))) <| by
          filter_upwards [(move m).open_source.mem_nhds hy] with z hz
          exact congrArg (fun w => (quaternionTurn (rotation P m w)).symm (φ (move m z)))
            ((move m).left_inv hz).symm
    have h2 := hφ.isDiffAt
    have h3 := h1.isDiffAt
    rw [InstantonKnot.MetricBundle.IsDiffAt, read_overQuaternions] at h2 h3
    rw [LinearIsometryEquiv.eq_symm_apply, deriv_overQuaternions]
    refine (covariant_push hB hy h2 h3 (fun z => LinearIsometryEquiv.apply_symm_apply _ _)
      _).symm.trans ((congrArg (covariant B φ (move m y)) (InvariantMetric.mfderiv_move_frame
        (isIsometry_move g ho hA) hy a)).trans ((map_sum (covariant B φ (move m y)) _ _).trans
          (Finset.sum_congr rfl fun l _ => ?_)))
    rw [deriv_overQuaternions]
    exact map_smul (covariant B φ (move m y)) _ _
  apply_base {m y} v h := by
    rw [← quaternionTurn_mul_apply (isRotation_rotation P h.1)
      (isRotation_rotation P (lift_mem_source y)), rotation_mul P h]

/-- **The Riemannian orbifold** of a bifold metric. -/
def metricFrame : MetricFrame 𝓘(ℝ, Coord n) (Bifold A) n :=
  InvariantMetric.metricFrame (isIsometry_move g ho hA)

/-- **The bundle of quaternion algebras** of a bifold bundle with a connection. -/
def quaternionBundle : QuaternionBundle (metricFrame g ho hA) :=
  (isInvariant_overQuaternions g ho hA hB).quaternionBundle fun _ _ => quaternionTurn_mul _

end FurtherProofs.Orbifold.Official

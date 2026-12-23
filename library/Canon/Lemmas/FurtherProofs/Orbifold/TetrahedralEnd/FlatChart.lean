/-
Flat charts at tetrahedral points are isometries from the flat cone.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FlatApex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.RotatedFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ChangedMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Official.LocalIso
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Vertices
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.FlatFrame
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.FlatQuotient
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.SignCoordinates

/-!
# The flat cone at a tetrahedral point of a foam

Near a tetrahedral point a foam is isometric to the quotient of the quaternions by the even sign
changes.  All bundles over the foam are isomorphic to the flat one there, because the stabiliser of
the point acts in the same way on all fibres.

## Main result

* `FurtherProofs.Orbifold.TetrahedralEnd.exists_isBundleMap_flat`
-/

open scoped Manifold ContDiff Quaternion Matrix Topology
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (isRotation_star)
open FurtherProofs.InstantonKnot (sum_mul_smul transpose_mul_of_mem transpose_mem)
open FurtherProofs.InstantonKnot.Official (column exists_contDiff_quaternionTurn
  exists_frame_eq_sum exists_root quaternionTurn quaternionTurn_mul quaternionTurn_mul_apply
  quaternionTurn_star root rotation_of_roots)
open FurtherProofs.Orbifold.Official FurtherProofs.Orbifold.OrbifoldSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.Orbifold.TetrahedralEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}

/-- Flat coordinates carry the coordinate frame to a rotated orthonormal frame. -/
private theorem exists_fderiv_single {A : BifoldAtlas 4 I M (∅ : Set M)} (g : BifoldMetric A)
    {i : A.Index} {φ : Coord 4 → Coord 4} {x : Coord 4} (hx : φ x ∈ A.domain i)
    (hd : 0 < (jacobian φ x).det) (hg : (jacobian φ x)ᵀ * g.gram i (φ x) * jacobian φ x = 1) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ a,
      fderiv ℝ φ x (EuclideanSpace.single a 1) = ∑ b, R a b • column g i b (φ x) := by
  have hQ : (root g i (φ x)).PosDef ∧ _ := (exists_root g i).choose_spec.2 _ hx
  refine ⟨_, rotation_of_roots .one (by simp) .one hQ.1 hQ.2 (g.posDef_gram i _ hx) hg hd,
    fun a => ?_⟩
  have h : fderiv ℝ φ x (EuclideanSpace.single a 1) = WithLp.toLp 2 fun μ =>
      (root g i (φ x) * ((root g i (φ x))⁻¹ * jacobian φ x *
        (1 : Matrix (Fin 4) (Fin 4) ℝ))) μ a := by
    rw [mul_one, Matrix.mul_nonsing_inv_cancel_left _ _
      ((Matrix.isUnit_iff_isUnit_det _).1 hQ.1.isUnit)]
    rfl
  rw [h]
  ext μ
  simp [column, Matrix.mul_apply, mul_comm]

variable [LindelofSpace M] [T2Space M] {A : BifoldAtlas 4 I M S} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))

/-- Flat coordinates are isometries. -/
private theorem exists_mfderiv_flat {i : charts A} {φ : Coord 4 → Coord 4} {q : ℍ[ℝ]}
    (hq : φ (axisCoord q) ∈ A.domain i) (hφ : DifferentiableAt ℝ φ (axisCoord q))
    (hd : 0 < (jacobian φ (axisCoord q)).det)
    (hg : (jacobian φ (axisCoord q))ᵀ * g.gram i (φ (axisCoord q)) * jacobian φ (axisCoord q) = 1) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ a,
      mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, Coord 4) (fun q => (Over.mk i (φ (axisCoord q)) : Over A)) q
        (flatFrame.frame a q) =
          ∑ b, R a b • (overFrame g hA).frame b (Over.mk i (φ (axisCoord q))) := by
  obtain ⟨P, hP, h1⟩ := exists_fderiv_single (overMetric g) (i := i) hq hd hg
  obtain ⟨R, hR, h2⟩ := exists_frame_eq_sum (I := 𝓘(ℝ, Coord 4)) (overMetric g)
    (isOriented_overAtlas A) (fun i => hA i.1) (i := i) hq
  let D : Coord 4 →L[ℝ] Coord 4 :=
    mfderiv 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 4) (Over.mk i : Coord 4 → Over A) (φ (axisCoord q))
  have h3 (a : Fin 4) : (mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, Coord 4)
      (fun q => (Over.mk i (φ (axisCoord q)) : Over A)) q (flatFrame.frame a q) : Coord 4) =
        D (fderiv ℝ φ (axisCoord q) (EuclideanSpace.single a 1)) := by
    have h4 : MDifferentiableAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 4) (Over.mk i : Coord 4 → Over A)
        (φ (axisCoord q)) :=
      ((Over.contMDiffOn_mk i).contMDiffAt ((A.isOpen_domain i).mem_nhds hq)).mdifferentiableAt
        (by simp)
    have h5 := mfderiv_comp q (f := fun q => φ (axisCoord q)) h4
      (hφ.comp q axisCoord.differentiableAt).mdifferentiableAt
    refine (congrArg (fun L : ℍ[ℝ] →L[ℝ] Coord 4 => L (axis a)) h5).trans (congrArg D ?_)
    rw [mfderiv_eq_fderiv]
    refine (congrArg (fun L : ℍ[ℝ] →L[ℝ] Coord 4 => L (axis a))
      (fderiv_comp q hφ axisCoord.differentiableAt)).trans ?_
    rw [axisCoord.fderiv]
    exact congrArg _ (axisCoord_axis a)
  refine ⟨P * Rᵀ, mul_mem hP (transpose_mem hR), fun a => (h3 a).trans ?_⟩
  have h4 (b : Fin 4) : ((overFrame g hA).frame b (Over.mk i (φ (axisCoord q))) : Coord 4) =
      ∑ c, R b c • D (column (overMetric g) i c (φ (axisCoord q))) := h2 b
  rw [h1, map_sum]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun b _ => congrArg (_ • ·) (h4 b).symm)
  refine Eq.trans ?_ (sum_mul_smul (P * Rᵀ) R
    (fun c => D (column (overMetric g) i c (φ (axisCoord q)))) a)
  rw [Matrix.mul_assoc, transpose_mul_of_mem hR, mul_one]
  exact Finset.sum_congr rfl fun c _ => map_smul _ _ _

open IsFiniteQuotient

attribute [local instance] linearAction

/-- The map `φ` from the quaternions to the chart `i` commutes with the even sign changes. -/
private structure IsFlatChart (i : charts A) (φ : OpenPartialHomeomorph ℍ[ℝ] (Over A)) : Prop where
  axes_eq : A.axes i = Finset.univ
  index_eq (q : ℍ[ℝ]) : (φ q).index = i
  smul_mem (l : ℤˣ × ℤˣ × ℤˣ) {q : ℍ[ℝ]} : q ∈ φ.source → l • q ∈ φ.source
  coord_smul (l : ℤˣ × ℤˣ × ℤˣ) {q : ℍ[ℝ]} : q ∈ φ.source →
    (φ (l • q)).coord = signAct (axisSigns l) (φ q).coord

/-- **Flat charts** at a tetrahedral point. -/
private theorem exists_isFlatChart {x₀ : Bifold A} (hx₀ : FoamBifolds.IsFlatConeAt g (x₀ : M))
    {V : Set (Coord 4)} (hV : V ∈ 𝓝 0) :
    ∃ φ : OpenPartialHomeomorph ℍ[ℝ] (Over A), IsFlatChart (Over.index (lift x₀)) φ ∧
      flatFrame.IsIsometry (overFrame g hA) φ ∧ 0 ∈ φ.source ∧ φ 0 = lift x₀ ∧
        ∀ q ∈ φ.source, (φ q).coord ∈ V := by
  set i := Over.index (lift x₀ : Over A)
  have hc : A.chart i (Over.coord (lift x₀ : Over A)) = (x₀ : M) :=
    OrbifoldSpace.proj_lift (I := 𝓘(ℝ, Coord 4)) (X := Bifold A) x₀
  obtain ⟨h0, hu, φ, r, hr, hφr, hφA, hφ0, hφ, hφ', hg, hs⟩ :=
    hx₀.exists_flatChart (Over.coord_mem (lift x₀)) hc
  let φ₁ : OpenPartialHomeomorph ℍ[ℝ] (Over A) :=
    (axisCoord.toHomeomorph.toOpenPartialHomeomorph ≫ₕ φ) ≫ₕ
      (Over.diffeomorph A i).toOpenPartialHomeomorph
  have h1 (q : ℍ[ℝ]) : q ∈ φ₁.source ↔ axisCoord q ∈ φ.source :=
    ⟨fun h => h.1.2, fun h => ⟨⟨mem_univ q, h⟩, hφA (φ.map_source h)⟩⟩
  have h2 {q : ℍ[ℝ]} (hq : q ∈ φ₁.source) : (φ₁ q).coord = φ (axisCoord q) :=
    Over.coord_mk (hφA (φ.map_source ((h1 q).1 hq)))
  have h3 : (0 : ℍ[ℝ]) ∈ φ₁.source := by
    rw [h1, map_zero, hφr]
    exact Metric.mem_ball_self hr
  have h4 : φ₁ 0 = lift x₀ := by
    have h4 : φ₁ 0 = Over.mk i (φ (axisCoord 0)) := rfl
    rw [h4, map_zero, hφ0, ← h0]
    exact Over.mk_coord _
  -- a ball on which the map commutes with the sign changes
  obtain ⟨s, hs0, hsV⟩ := Metric.nhds_basis_ball.mem_iff.1 (inter_mem (φ₁.open_source.mem_nhds h3)
    ((Over.contMDiff_coord.continuous.continuousAt.comp (φ₁.continuousAt h3)).preimage_mem_nhds
      (show V ∈ 𝓝 (φ₁ 0).coord by rwa [h4, h0])))
  have h5 : (φ₁.restrOpen (Metric.ball 0 s) Metric.isOpen_ball).source = Metric.ball 0 s :=
    inter_eq_right.2 fun q hq => (hsV hq).1
  have h6 (l : ℤˣ × ℤˣ × ℤˣ) {q : ℍ[ℝ]} (hq : q ∈ Metric.ball 0 s) : l • q ∈ Metric.ball 0 s := by
    rw [mem_ball_zero_iff] at hq ⊢
    exact ((signs l).norm_map q).trans_lt hq
  refine ⟨φ₁.restrOpen (Metric.ball 0 s) Metric.isOpen_ball, ⟨hu, fun q => Over.index_mk i _,
    fun l q hq => ?_, fun l q hq => ?_⟩, ⟨?_, ?_, fun q hq => ?_⟩, ⟨h3, Metric.mem_ball_self hs0⟩,
      h4, fun q hq => (hsV hq.2).2⟩
  · rw [h5] at hq ⊢
    exact h6 l hq
  · refine (h2 (hsV (h6 l hq.2)).1).trans ?_
    rw [smul_eq_signs, axisCoord_signs, hs _ (axisSigns_mem l) _ ((h1 q).1 hq.1)]
    exact congrArg _ (h2 hq.1).symm
  · exact (Over.contMDiffOn_mk i).comp (hφ.comp axisCoord.contDiff.contDiffOn
      fun q hq => (h1 q).1 hq.1).contMDiffOn fun q hq => hφA (φ.map_source ((h1 q).1 hq.1))
  · refine axisCoord.symm.contDiff.contMDiff.comp_contMDiffOn (hφ'.contMDiffOn.comp
      Over.contMDiff_coord.contMDiffOn fun y hy => ?_)
    have h7 := φ₁.map_target hy.1
    have h8 := φ.map_source ((h1 _).1 h7)
    rw [← h2 h7, φ₁.right_inv hy.1] at h8
    exact h8
  · have h7 := (h1 q).1 hq.1
    exact exists_mfderiv_flat g hA (hφA (φ.map_source h7)) ((hφ.contDiffAt
      (φ.open_source.mem_nhds h7)).differentiableAt (by simp)) (hg _ h7).1 (hg _ h7).2

namespace IsFlatChart

variable {i : charts A} {φ : OpenPartialHomeomorph ℍ[ℝ] (Over A)} (h : IsFlatChart i φ)
  {q q' : ℍ[ℝ]}
include h

private theorem coord_mem : (φ q).coord ∈ A.domain i := by
  have h1 := (φ q).coord_mem
  rwa [h.index_eq] at h1

private theorem chart_eq : A.chart i (φ q).coord = (proj (φ q) : Bifold A) := by
  have h1 := chart_coord (φ q)
  rwa [h.index_eq] at h1

/-- Points with the same coordinates. -/
private theorem eq_of_coord_eq (hq : q ∈ φ.source) (hq' : q' ∈ φ.source)
    (e : (φ q).coord = (φ q').coord) : q = q' := by
  refine φ.injOn hq hq' ?_
  rw [← Over.mk_coord (φ q), ← Over.mk_coord (φ q'), h.index_eq, h.index_eq, e]

/-- The fibres are the orbits of the even sign changes. -/
private theorem proj_eq_iff (hq : q ∈ φ.source) (hq' : q' ∈ φ.source) :
    (proj (φ q) : Bifold A) = proj (φ q') ↔ ∃ l : ℤˣ × ℤˣ × ℤˣ, l • q = q' := by
  refine (iff_of_eq (congrArg₂ (· = ·) h.chart_eq.symm h.chart_eq.symm)).trans
    ((A.chart_eq_iff i _ h.coord_mem _ h.coord_mem).trans ?_)
  rw [h.axes_eq]
  constructor
  · rintro ⟨s, hs, e⟩
    obtain ⟨l, rfl⟩ := exists_axisSigns hs
    exact ⟨l, h.eq_of_coord_eq (h.smul_mem l hq) hq' ((h.coord_smul l hq).trans e.symm)⟩
  · rintro ⟨l, rfl⟩
    exact ⟨axisSigns l, axisSigns_mem l, h.coord_smul l hq⟩

/-- Points which no sign change keeps are regular. -/
private theorem isRegularPoint (hq : q ∈ φ.source) (hr : ∀ l : ℤˣ × ℤˣ × ℤˣ, l • q = q → l = 1) :
    A.IsRegularPoint i (φ q).coord := by
  refine ⟨h.coord_mem, fun s hs e => ?_⟩
  rw [h.axes_eq] at hs
  obtain ⟨l, rfl⟩ := exists_axisSigns hs
  rw [hr l (h.eq_of_coord_eq (h.smul_mem l hq) hq ((h.coord_smul l hq).trans e))]
  decide

end IsFlatChart

variable {Y : Type*} [TopologicalSpace Y] {π : ℍ[ℝ] → Y}
  (h₀ : IsFiniteQuotient 𝓘(ℝ, ℍ[ℝ]) (ℤˣ × ℤˣ × ℤˣ) π)

/-- The isomorphism of the fibres over the cone and the bifold which is `θ` in the frames. -/
private def flatTurn [MeasurableSpace ℍ[ℝ]] [BorelSpace ℍ[ℝ]] (P : BifoldBundle A)
    (θ : Coord 4 → End3) (φ : ℍ[ℝ] → Over A) (q : ℍ[ℝ]) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  (signTurn (h₀.base q).2.1 (h₀.base q).2.2).trans ((quaternionTurn (θ (φ q).coord)).trans
    (quaternionTurn (rotation P (base (φ q)) (lift (proj (φ q))))).symm)

variable [MeasurableSpace ℍ[ℝ]] [BorelSpace ℍ[ℝ]]

/-- These isomorphisms depend only on the points of the cone. -/
private theorem flatTurn_smul {P : BifoldBundle A} {i : charts A}
    {φ : OpenPartialHomeomorph ℍ[ℝ] (Over A)} (h : IsFlatChart i φ)
    {k : (Fin 4 → ℤˣ) → Coord 4 → End3}
    (hk : ∀ s ∈ signGroup (A.axes i), IsFrameChange P i i (A.domain i) (signAct s) (k s))
    {θ : Coord 4 → End3} {q : ℍ[ℝ]} (hq : q ∈ φ.source)
    (hr : ∀ l : ℤˣ × ℤˣ × ℤˣ, l • q = q → l = 1) (hθ : ∀ q ∈ φ.source, IsRotation (θ (φ q).coord))
    (hθk : ∀ s ∈ signGroup (Finset.univ : Finset (Fin 4)),
      θ (signAct s (φ q).coord) * flatAction s = k s (φ q).coord * θ (φ q).coord)
    (l : ℤˣ × ℤˣ × ℤˣ) : flatTurn h₀ P θ φ (l • q) = flatTurn h₀ P θ φ q := by
  have hlq := h.smul_mem l hq
  have h1 := h.isRegularPoint hq hr
  have h2 := h.isRegularPoint hlq fun m hm => hr m (smul_left_cancel l (by
    rw [← mul_smul, mul_comm, mul_smul, hm]))
  have h3 : (proj (φ (l • q)) : Bifold A) = proj (φ q) := ((h.proj_eq_iff hq hlq).2 ⟨l, rfl⟩).symm
  -- the changes of frames from the chosen point
  have h4 {q : ℍ[ℝ]} (hq : A.IsRegularPoint i (φ q).coord) : φ q ∈ (regular : Set (Over A)) :=
    mem_regular_iff.2 (by rw [h.index_eq]; exact hq.2)
  have h5 := rotation_base P (h4 h1)
  have h6 := rotation_base P (h4 h2)
  rw [h.index_eq] at h5 h6
  rw [h3] at h6
  set a : Over A := lift (proj (φ q))
  have ha : A.IsRegularPoint a.index a.coord :=
    ⟨a.coord_mem, mem_regular_iff.1 (lift_mem_regular_iff.2 (h4 h1))⟩
  have hpa : (proj a : Bifold A) = proj (φ q) := OrbifoldSpace.proj_lift _
  have h7 : A.chart a.index a.coord = A.chart i (φ q).coord := hpa.trans h.chart_eq.symm
  have h8 : A.chart i (φ q).coord = A.chart i (φ (l • q)).coord :=
    h.chart_eq.trans (h3.symm.trans h.chart_eq.symm)
  have h9 := P.transition_comp _ _ _ _ _ _ ha h1 h2 h7 h8
  have h10 := (hk _ (h.axes_eq ▸ axisSigns_mem l)).apply_eq h.coord_mem h1.2
  have h11 := hθk _ (axisSigns_mem l)
  rw [← h.coord_smul l hq] at h10 h11
  rw [h10] at h11
  have h12 := P.isRotation _ _ _ _ h1 h2 h8
  ext1 v
  have h13 : signTurn (h₀.base (l • q)).2.1 (h₀.base (l • q)).2.2 v =
      quaternionTurn (flatAction (axisSigns l)) (signTurn (h₀.base q).2.1 (h₀.base q).2.2 v) := by
    rw [quaternionTurn_flatAction, turnSigns_axisSigns, base_smul (.inl hr)]
    exact (signTurn_signTurn _ _ _ _ v).symm
  refine (LinearIsometryEquiv.symm_apply_eq _).2 ?_
  show quaternionTurn (θ (φ (l • q)).coord)
    (signTurn (h₀.base (l • q)).2.1 (h₀.base (l • q)).2.2 v) =
      quaternionTurn (rotation P (base (φ (l • q))) (lift (proj (φ (l • q)))))
        ((quaternionTurn (rotation P (base (φ q)) a)).symm (quaternionTurn (θ (φ q).coord)
          (signTurn (h₀.base q).2.1 (h₀.base q).2.2 v)))
  rw [h3, h6, h5, ← h9, quaternionTurn_mul_apply h12 (P.isRotation _ _ _ _ ha h1 h7),
    LinearIsometryEquiv.apply_symm_apply, h13, ← quaternionTurn_mul_apply h12 (hθ q hq), ← h11,
    quaternionTurn_mul_apply (hθ _ hlq) (isSignAction_flatAction.isRotation (axisSigns_mem l))]

/-- **These isomorphisms are smooth.** -/
private theorem isCovered_flatTurn {P : BifoldBundle A} {B : FrameOneForm A}
    (hB : P.IsConnection B) {φ : OpenPartialHomeomorph ℍ[ℝ] (Over A)}
    (hφ : ContMDiffOn 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, Coord 4) ∞ φ φ.source) {θ : Coord 4 → End3}
    (hθ : ∀ q ∈ φ.source, IsRotation (θ (φ q).coord))
    (hθs : ∀ q ∈ φ.source, ContDiffAt ℝ ∞ θ (φ q).coord) :
    letI := h₀.orbifoldSpace
    (flatBundle h₀).cover.IsCovered (Official.quaternionBundle g ho hA hB).cover φ
      (flatTurn h₀ P θ φ) := by
  let _ := h₀.orbifoldSpace
  refine InstantonKnot.MetricBundle.isCovered_of_forall fun f (q : ℍ[ℝ]) hq hf => ?_
  have hF : (flatBundle h₀).IsFlatFrame fun q => signTurn (h₀.base q).2.1 (h₀.base q).2.2 :=
    isFlatFrame (isAction_flat h₀) fun g => signTurn_map_mul g.2.1 g.2.2
  have hφq := hφ.contMDiffAt (φ.open_source.mem_nhds hq)
  have h1 : ContMDiffAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y : Over A =>
      quaternionTurn (rotation P (base y) (lift (proj y))) (f y)) (φ q) := by
    have h2 := (isInvariant_overQuaternions g ho hA hB).isSmoothAt_cover (y := φ q)
      (φ := fun y => quaternionTurn (rotation P (base y) (lift (proj y))) (f y))
    simp only [LinearIsometryEquiv.symm_apply_apply] at h2
    exact ContMDiffAt.congr_of_eventuallyEq (h2.1 hf) (.of_forall fun y =>
      (congrArg (fun e : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => e _) (turn_overQuaternions g hA hB _ y)).symm)
  obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
  have h2 : ContMDiffAt 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
      (fun q => Λ (star (θ (φ q).coord))) q := by
    have h3 : ContDiffAt ℝ ∞ (fun x => Λ (star (θ x))) (φ q).coord :=
      hΛ.contDiffAt.comp _ (contDiff_star.contDiffAt.comp _ (hθs q hq))
    exact ContMDiffAt.comp q (g := fun x => Λ (star (θ x))) h3.contMDiffAt
      (Over.contMDiff_coord.contMDiffAt.comp q hφq)
  refine hF.isSmoothAt_iff.2 ((h2.clm_apply (h1.comp q hφq)).congr_of_eventuallyEq ?_)
  filter_upwards [φ.open_source.mem_nhds hq] with z hz
  rw [hΛ' _ (isRotation_star (hθ z hz)), quaternionTurn_star (hθ z hz)]
  exact (signTurn _ _).apply_symm_apply _

/-- An isometry between the frames on the manifolds is one between those of the orbifolds. -/
private theorem derivMatrix_mem {φ : OpenPartialHomeomorph ℍ[ℝ] (Over A)}
    (hφ : flatFrame.IsIsometry (overFrame g hA) φ) {q : ℍ[ℝ]} (hq : q ∈ φ.source) :
    (coverFrame (isIsometry_signs h₀)).derivMatrix (Official.metricFrame g ho hA).cover φ q ∈
      Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  obtain ⟨R, hR, h1⟩ := hφ.exists_turn q hq
  have h2 : flatFrame.derivMatrix (overFrame g hA) φ q = R :=
    (overFrame g hA).eq_of_sum_smul_frame_eq (x := φ q) fun i =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ _ _ q i).symm.trans (h1 i)
  set Q := InvariantMetric.spin (Official.isIsometry_move g ho hA) (base (φ q)) (φ q)
  have hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := InvariantMetric.spin_mem _ _ _
  have h3 := congrArg (· * Qᵀ) (InstantonKnot.MetricFrame.derivMatrix_mul_of_frame_eq
    (T := flatFrame) (T' := overFrame g hA) (T₁ := coverFrame (isIsometry_signs h₀))
    (T₁' := (Official.metricFrame g ho hA).cover) (f := φ) (x := q)
    (R := spin (isIsometry_signs h₀) (h₀.base q) q) (R' := Q) (fun _ => rfl) fun _ => rfl)
  beta_reduce at h3
  rw [mul_assoc, mul_eq_one_comm.1 (transpose_mul_of_mem hQ), mul_one, h2] at h3
  exact h3 ▸ mul_mem (mul_mem (spin_mem _ _ _) hR) (transpose_mem hQ)

/-- **Near a tetrahedral point a foam is the flat cone**, with each bundle over it. -/
theorem exists_isBundleMap_flat {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B)
    {x₀ : Bifold A} (hx₀ : FoamBifolds.IsFlatConeAt g (x₀ : M)) :
    letI := h₀.orbifoldSpace
    ∃ (j : OpenPartialHomeomorph Y (Bifold A)) (U : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (C : Y → Matrix (Fin 4) (Fin 4) ℝ) (b : Y → PropertyP.FormSpace), π 0 ∈ j.source ∧
        j (π 0) = x₀ ∧ (IsFiniteQuotient.metricFrame (isIsometry_signs h₀)).IsIsometry
          (Official.metricFrame g ho hA) j ∧
            (flatBundle h₀).IsBundleMap (Official.quaternionBundle g ho hA hB) j U C b := by
  let _ := h₀.orbifoldSpace
  set i := Over.index (lift x₀ : Over A) with hi
  obtain ⟨h0, hu, -⟩ := hx₀.exists_flatChart (Over.coord_mem (lift x₀ : Over A))
    (OrbifoldSpace.proj_lift (I := 𝓘(ℝ, Coord 4)) (X := Bifold A) x₀)
  -- the isomorphism of the bundles in the frames of the chart
  obtain ⟨k, hk⟩ := exists_signFrames P i
  have h0d : (0 : Coord 4) ∈ A.domain i := h0 ▸ Over.coord_mem (lift x₀ : Over A)
  have hz : zeroAxes A i 0 = Finset.univ := by simp [zeroAxes, hu, hi]
  obtain ⟨u, hu1, hu2⟩ := isSignAction_flatAction.exists_mul_eq (by simp)
    (hz ▸ isSignAction hk h0d)
  have hf : IsSignCocycle Finset.univ (A.domain i) fun s _ => flatAction s :=
    ⟨fun _ => contDiffOn_const, fun hs _ => isSignAction_flatAction.isRotation hs,
      fun hs ht _ => isSignAction_flatAction.map_mul hs ht⟩
  obtain ⟨V, θ, hV, h0V, -, hθ, hθr, -, hθs⟩ :=
    hf.exists_eq (A.isOpen_domain i) (hu ▸ isSignCocycle hk) h0d hu1 hu2
  obtain ⟨φ, hφ, hφg, hφ0, hφx, hφV⟩ := exists_isFlatChart g hA hx₀ (hV.mem_nhds h0V)
  have hl : h₀.lift (π 0) = 0 := by
    obtain ⟨l, hl⟩ := h₀.eq_iff.1 (h₀.proj_lift (π 0))
    exact (signs l).map_eq_zero_iff.1 hl
  let ψ : OpenPartialHomeomorph (Cover 𝓘(ℝ, ℍ[ℝ]) Y) (Over A) := φ
  obtain ⟨j, U, C, b, hj, hjp, -, hb, hC⟩ := (flatBundle h₀).exists_isBundleMap_of_cover
    (Official.quaternionBundle g ho hA hB) h₀.isSharp (Official.isSharp A) (φ := ψ) (x := π 0)
    (W := flatTurn h₀ P θ φ) hφg.contMDiffOn hφg.contMDiffOn_symm
    (fun q hq q' hq' => (hφ.proj_eq_iff hq hq').trans h₀.eq_iff.symm)
    (show h₀.lift (π 0) ∈ φ.source by rwa [hl])
    (show φ (h₀.lift (π 0)) = lift (proj (φ (h₀.lift (π 0)))) by
      rw [hl, hφx, OrbifoldSpace.proj_lift])
    (fun q hq => (Matrix.mem_specialOrthogonalGroup_iff.1
      (derivMatrix_mem g ho hA h₀ hφg hq)).2 ▸ one_pos)
    (isCovered_flatTurn g ho hA h₀ hB hφg.contMDiffOn (fun q hq => hθr _ (hφV q hq))
      fun q hq => hθ.contDiffAt (hV.mem_nhds (hφV q hq)))
    (fun q v w => by
      have h1 (h : End3) (p q : ℍ[ℝ]) : (quaternionTurn h).symm (p * q) =
          (quaternionTurn h).symm p * (quaternionTurn h).symm q :=
        (quaternionTurn h).injective (by simp [quaternionTurn_mul])
      simp only [flatTurn, LinearIsometryEquiv.trans_apply, signTurn_map_mul, quaternionTurn_mul,
        h1])
    fun q hq q' hq' hr e => by
      obtain ⟨l, rfl⟩ := h₀.eq_iff.1 e
      exact (flatTurn_smul h₀ hφ hk hq hr (fun q hq => hθr _ (hφV q hq))
        (fun s hs => hθs s hs _ (hφV q hq)) l).symm
  refine ⟨j, U, C, b, hj ▸ ⟨(0 : ℍ[ℝ]), hφ0, rfl⟩, (hjp (0 : ℍ[ℝ]) hφ0).trans
    ((congrArg proj hφx).trans (OrbifoldSpace.proj_lift _)), hb.isIsometry fun x hx => ?_, hb⟩
  obtain ⟨q, hq, -, -, h1⟩ := hC x hx
  exact h1 ▸ derivMatrix_mem g ho hA h₀ hφg hq

end FurtherProofs.Orbifold.TetrahedralEnd

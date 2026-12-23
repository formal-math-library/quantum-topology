/-
Forms on the product pieces of a bifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Critical
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceBundle

/-!
# Forms on product pieces

One-forms over a product piece are paths of pairs of a section and a one-form on the slice.

## Main definitions

* `FurtherProofs.Orbifold.Official.timePart k b t`: the section at the time `t`.
* `FurtherProofs.Orbifold.Official.slicePart k b t`: the one-form at the time `t`.

## Main results

* `FurtherProofs.Orbifold.Official.IsPiece.isLift`: products of changes of charts.
* `FurtherProofs.Orbifold.Official.IsPiece.isZeroForm_slice`: slices of sections.
* `FurtherProofs.Orbifold.Official.IsPiece.formMap_toForm`: one-forms.
* `FurtherProofs.Orbifold.Official.IsPiece.shift_eq`: connections.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision.ParallelFrame (spinCLM spin_bracket vecPart)
open FurtherProofs.InstantonKnot (consForm formMap formMap_apply_eq)
open FurtherProofs.InstantonKnot.Official (coordinates formValue quaternionTurn
  quaternionTurn_spinValue_of_mul re_add_imQuaternion_vecPart)
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold

/-- At a regular point the matrices of a map of bundles are the derivative of each lift. -/
private theorem QuaternionBundle.IsBundleMap.mfderiv_frame {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*} [TopologicalSpace X']
    [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n}
    {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X' X}
    {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X' → Matrix (Fin n) (Fin n) ℝ}
    {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {x : X'}
    {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} (h : F'.IsBundleMap F j U B b)
    (he : OrbifoldSpace.IsLift j x e) (hr : (lift x : Cover I' X') ∈ regular) (i : Fin n) :
    (mfderiv I' I e (lift x) (T'.cover.frame i (lift x)) : E) =
      ∑ l, B x i l • (T.cover.frame l (lift (j x)) : E) := by
  obtain ⟨e₁, W, C, c, he₁⟩ := h.exists_lift he.mem_source
  have h1 := he₁.toIsLift.derivMatrix_eq T' T he₁.lift_mem_source hr
    ((proj_lift (I := I') x).symm ▸ he)
  rw [proj_lift, he₁.derivMatrix_eq] at h1
  have h2 := InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e (lift x) i
  rw [← h1] at h2
  exact h2.trans (congrArg (fun y => ∑ l, B x i l • (T.cover.frame l y : E)) he.apply_lift)

namespace Official

section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- The law of a one-form, for its values on a vector. -/
private theorem IsFrameChange.quaternionTurn_sum {P : BifoldBundle A} {i j : A.Index}
    {U : Set (Coord n)} {ψ : Coord n → Coord n} {h : Coord n → End3} {r : Coord n}
    (H : IsFrameChange P i j U ψ h) {b : FrameOneForm A} (hb : P.IsOneForm b) (hr : r ∈ U)
    (w : Coord n) : quaternionTurn (h r) (spinValue (∑ μ, w μ • b i r μ)) =
      spinValue (∑ ν, fderiv ℝ ψ r w ν • b j (ψ r) ν) := by
  have h1 (ν : Fin n) : fderiv ℝ ψ r w ν = ∑ μ, w μ * jacobian ψ r ν μ := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
    simp [map_sum, jacobian]
  have h2 : ∑ ν, fderiv ℝ ψ r w ν • b j (ψ r) ν =
      ∑ μ, w μ • ∑ ν, jacobian ψ r ν μ • b j (ψ r) ν := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ => by rw [← Finset.sum_smul, h1]
  refine quaternionTurn_spinValue_of_mul (H.isRotation hr) ?_ ?_
  · rw [star_sum_end3, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun μ _ => by rw [star_smul_end3, hb.2.2.1, smul_neg]
  · rw [h2, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [smul_mul_end3, H.mul_oneForm hb hr, mul_smul_end3]

variable [LindelofSpace M] [T2Space M]

/-- The chart around the chosen point over a point of the bifold. -/
abbrev liftIndex (p : Bifold A) : charts A := Over.index (lift p : Over A)

/-- The coordinates of the chosen point over a point of the bifold. -/
abbrev liftCoord (p : Bifold A) : Coord n := Over.coord (lift p : Over A)

variable (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  {P : BifoldBundle A} {B : FrameOneForm A}

/-- The value of a one-form on a vector of the frame. -/
theorem toForm_apply (b : FrameOneForm A) (p : Bifold A) (l : Fin n) :
    toForm g hA b p l = spinValue (∑ ν, coordinates (overAtlas A) (liftIndex p) (lift p : Over A)
      ((metricFrame g ho hA).cover.frame l (lift p)) ν • b (liftIndex p) (liftCoord p) ν) := by
  have h1 := InvariantMetric.frame_carried (isIsometry_move g ho hA) l (lift p)
  have h2 : move (base (lift p : Over A)) =ᶠ[𝓝 (lift p)] id := base_lift p
  rw [proj_lift, h2.mfderiv_eq, mfderiv_id] at h1
  exact ((toForm_over g hA (overForm b) (lift p) l).trans (congrArg (fun v : Coord n =>
    spinValue (formValue (overForm b) (liftIndex p) (lift p : Over A) v)) h1.symm)).trans
      (congrArg spinValue (formValue_over (overForm b) (lift p) _))

/-- The value of a one-form on a tangent vector. -/
private theorem sum_smul_toForm (b : FrameOneForm A) (p : Bifold A) (a : Fin n → ℝ) :
    ∑ l, a l • toForm g hA b p l = spinValue (∑ ν, coordinates (overAtlas A) (liftIndex p)
      (lift p : Over A) (∑ l, a l • (metricFrame g ho hA).cover.frame l (lift p)) ν •
        b (liftIndex p) (liftCoord p) ν) := by
  let Λ : Coord n →ₗ[ℝ] ℍ[ℝ] :=
    spinCLM.toLinearMap ∘ₗ formValue (overForm b) (liftIndex p) (lift p : Over A)
  have h1 (v : Coord n) : Λ v = spinValue (∑ ν, coordinates (overAtlas A) (liftIndex p)
      (lift p : Over A) v ν • b (liftIndex p) (liftCoord p) ν) :=
    congrArg spinValue (formValue_over (overForm b) (lift p) v)
  refine Eq.trans ?_ (h1 _)
  exact (Finset.sum_congr rfl fun l _ => (congrArg (_ • ·) ((toForm_apply g ho hA b p l).trans
    (h1 _).symm)).trans (map_smul Λ _ _).symm).trans (map_sum Λ _ _).symm

/-- The covariant derivatives of a section. -/
private theorem deriv_toSection (hB : P.IsConnection B) {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ)
    (i : Fin n) (p : Bifold A) :
    (quaternionBundle g ho hA hB).deriv i (toSection γ) p = toForm g hA (covDeriv B γ) p i := by
  rw [← covForm_toSection g ho hA hB hB hγ, toForm_sub, sub_self, QuaternionBundle.covForm_apply]
  simp [Ring.lie_def]

include ho in
/-- The commutator of a one-form and a section. -/
private theorem toForm_eq_lie {b c : FrameOneForm A} {a : End3} {p : Bifold A}
    (hb : ∀ μ, star (b (liftIndex p) (liftCoord p) μ) = -b (liftIndex p) (liftCoord p) μ)
    (ha : star a = -a) (h : ∀ μ, c (liftIndex p) (liftCoord p) μ =
      b (liftIndex p) (liftCoord p) μ * a - a * b (liftIndex p) (liftCoord p) μ) (l : Fin n) :
    toForm g hA c p l = ⁅toForm g hA b p l, spinValue a⁆ := by
  rw [toForm_apply g ho, toForm_apply g ho, Ring.lie_def, ← spin_bracket _ ha, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  · refine congrArg spinValue (Finset.sum_congr rfl fun μ _ => ?_)
    rw [h, smul_mul_end3, mul_smul_end3, smul_sub_end3]
  · rw [star_sum_end3, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun μ _ => by rw [star_smul_end3, hb, smul_neg]

end

/-- Derivatives in the directions of space. -/
private theorem pderiv_timeCons {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Coord 4 → V} {t : ℝ} {x : Coord 3} (hf : DifferentiableAt ℝ f (timeCons t x)) (μ : Fin 3) :
    pderiv μ (fun x => f (timeCons t x)) x = pderiv μ.succ f (timeCons t x) := by
  have h1 := timeEquiv.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have h2 : timeEquiv (0, EuclideanSpace.single μ 1) = EuclideanSpace.single μ.succ 1 := by
    ext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [timeCons]
  exact (congrArg (fun L : Coord 3 →L[ℝ] V => L (EuclideanSpace.single μ 1))
    (hf.hasFDerivAt.comp x h1).fderiv).trans (congrArg (fderiv ℝ f (timeCons t x)) h2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] {S : Set M} {A' : BifoldAtlas 3 J M S}

/-- The component of a one-form in the direction of time. -/
def timePart (k : A'.Index → A.Index) (b : FrameOneForm A) (t : ℝ) : FrameZeroForm A' :=
  fun i x => b (k i) (timeCons t x) 0

/-- The components of a one-form in the directions of space. -/
def slicePart (k : A'.Index → A.Index) (b : FrameOneForm A) (t : ℝ) : FrameOneForm A' :=
  fun i x μ => b (k i) (timeCons t x) μ.succ

section

variable {g : BifoldMetric A} {g' : BifoldMetric A'} {T : Set ℝ} {c : ℝ × M → W}
  {k : A'.Index → A.Index} (h : IsPiece g g' T c k)
include h

/-- **Changes of charts** of the slice are changes of charts of the piece. -/
theorem IsPiece.isLift {i j : A'.Index} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hψ : A'.IsLift i j U ψ) : A.IsLift (k i) (k j) {z | z 0 ∈ T ∧ spacePart z ∈ U}
      fun z => timeCons (z 0) (ψ (spacePart z)) := by
  have h1 : ContDiff ℝ ∞ fun z : Coord 4 => (z 0, spacePart z) := timeEquiv.symm.contDiff
  refine ⟨(h.isOpen.prod hψ.1).preimage h1.continuous, fun z hz => ?_,
    fun z hz => h.timeCons_mem hz.1 (hψ.2.2.1 hz.2), ?_, fun z hz => ?_⟩
  · rw [h.domain_eq]
    exact ⟨hz.1, hψ.2.1 hz.2⟩
  · exact timeEquiv.contDiff.comp_contDiffOn ((contDiff_fst.comp h1).contDiffOn.prodMk
      (hψ.2.2.2.1.comp (contDiff_snd.comp h1).contDiffOn fun z hz => hz.2))
  · rw [h.chart_timeCons _ hz.1 (hψ.2.2.1 hz.2), hψ.2.2.2.2 _ hz.2,
      ← h.chart_timeCons _ hz.1 (hψ.2.1 hz.2)]
    exact congrArg (A.chart (k i)) (timeEquiv.apply_symm_apply z)

/-- **Slices of sections.** -/
theorem IsPiece.isZeroForm_slice {P : BifoldBundle A} {Q : BifoldBundle A'}
    (hPQ : IsPullBack P Q T k) {t : ℝ} (ht : t ∈ T) {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ) :
    Q.IsZeroForm fun i x => γ (k i) (timeCons t x) := by
  refine ⟨fun i => (hγ.1 (k i)).comp (timeEquiv.contDiff.comp
    (contDiff_const.prodMk contDiff_id)).contDiffOn fun x hx => h.timeCons_mem ht hx,
    fun i x hx => hγ.2.1 _ _ fun h1 => hx ?_, fun i x => hγ.2.2.1 _ _, fun i j U ψ hψ r hr hf => ?_⟩
  · rw [h.domain_eq] at h1
    exact h1.2
  · have h1 := hPQ i j r (ψ r) ⟨hψ.2.1 hr, hf⟩ (isRegularPoint_of_chart_eq ⟨hψ.2.1 hr, hf⟩
      (hψ.2.2.1 hr) (hψ.2.2.2.2 r hr).symm) (hψ.2.2.2.2 r hr).symm t ht
    rw [← h1]
    exact hγ.2.2.2 _ _ _ _ (h.isLift hψ) (timeCons t r) ⟨ht, hr⟩
      (h.axes_eq i ▸ WebProductCylinder.isFree_map.2 hf)

end

variable [LindelofSpace W] [T2Space W] [LindelofSpace M] [T2Space M] [Nonempty M]
  {g : BifoldMetric A} {g' : BifoldMetric A'} {T : Set ℝ} {c : ℝ × M → W}
  {k : A'.Index → A.Index} {P : BifoldBundle A} {Q : BifoldBundle A'} {q : ℝ × Bifold A'}
  (h : IsPiece g g' T c k)

include h in
/-- The derivative of a lift of a piece, in the coordinates. -/
private theorem IsPiece.exists_mfderiv (hq : q.1 ∈ T) :
    ∃ e : OpenPartialHomeomorph (ℝ × Over A') (Over A),
      OrbifoldSpace.IsLift (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) (I := 𝓘(ℝ, Coord 4)) h.map q e ∧
      ∀ v : ℝ × Coord 3, coordinates (overAtlas A) (Over.index (e (q.1, lift q.2)))
        (e (q.1, lift q.2)) (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, Coord 4) e
          (q.1, lift q.2) v) =
            fderiv ℝ (toChosen (k (liftIndex q.2)) (timeCons q.1 (liftCoord q.2)))
              (timeCons q.1 (liftCoord q.2)) (timeCons v.1
                (coordinates (overAtlas A') (liftIndex q.2) (lift q.2) v.2)) := by
  obtain ⟨i, p, e, hi, hp, he, U, hU, hqe⟩ := h.exists_isLift hq q.2
  rw [liftIndex, liftCoord, ← hi, ← hp]
  refine ⟨e, he, fun v => (coordinates_over _ _).trans ?_⟩
  set y : ℝ × Over A' := (q.1, lift q.2)
  have hye : y ∈ e.source := he.lift_mem_source
  let θ : ℝ × Over A' → Coord 4 := fun u => timeEquiv (u.1, Over.coord u.2)
  have h1 : Over.coord ∘ e =ᶠ[𝓝 y] toChosen (k i) p ∘ θ := by
    filter_upwards [e.open_source.mem_nhds hye] with u hu
    obtain ⟨-, h2, h3⟩ := hqe u hu
    rw [Function.comp_apply, h3, Over.coord_mk (hU.2.2.1 h2)]
    rfl
  have h2 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, Coord 4) θ y
      ((timeEquiv : ℝ × Coord 3 →L[ℝ] Coord 4).comp ((ContinuousLinearMap.fst ℝ ℝ (Coord 3)).prod
        ((mfderiv 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) Over.coord y.2).comp
          (ContinuousLinearMap.snd ℝ ℝ (Coord 3))))) := by
    have h3 := hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord 3)) y
    have h4 := (Over.contMDiff_coord.mdifferentiable (by simp) y.2).hasMFDerivAt.comp y
      (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord 3)) y)
    exact timeEquiv.hasMFDerivAt.comp y ⟨h3.1.prodMk h4.1, h3.2.prodMk h4.2⟩
  have h3 : HasMFDerivAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 4) (toChosen (k i) p) (θ y)
      (fderiv ℝ (toChosen (k i) p) p) := by
    rw [show θ y = p from hp.symm]
    exact ((hU.2.2.2.1.contDiffAt (hU.1.mem_nhds (hp ▸ (hqe y hye).2.1))).differentiableAt
      (by simp)).hasFDerivAt.hasMFDerivAt
  have h4 := mfderiv_comp y (Over.contMDiff_coord.mdifferentiable (by simp) (e y))
    ((he.contMDiffAt hye).mdifferentiableAt (by simp))
  rw [h1.mfderiv_eq, (h3.comp y h2).mfderiv] at h4
  refine (congrArg (fun L : ℝ × Coord 3 →L[ℝ] Coord 4 => L v) h4.symm).trans ?_
  exact congrArg (fun u : Coord 3 => fderiv ℝ (toChosen (k i) p) p (timeCons v.1 u))
    (hi ▸ (coordinates_over (lift q.2 : Over A') v.2).symm)

variable (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  (ho' : A'.IsOriented) (hA' : ∀ i, Convex ℝ (A'.domain i)) {B : FrameOneForm A}
  (hB : P.IsConnection B) {B' : FrameOneForm A'} (hB' : Q.IsConnection B')
  {C : ℝ × Bifold A' → Matrix (Fin 4) (Fin 4) ℝ}
  {s : ℝ × Bifold A' → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
  (hC : (quaternionBundle g' ho' hA' hB').cylinder.IsBundleMap (quaternionBundle g ho hA hB) h.map
    (pieceTurn P k) C s)
include hC

/-- The coordinates on the piece of the vectors of the frame of the cylinder. -/
theorem IsPiece.coordinates_sum (hq : q.1 ∈ T) (hS : q.2 ∉ S) (i : Fin 4) {v : ℝ × Coord 3}
    (hv : (metricFrame g' ho' hA').cylinder.cover.frame i (q.1, lift q.2) = v) :
    coordinates (overAtlas A) (liftIndex (h.map q)) (lift (h.map q) : Over A)
      (∑ l, C q i l • (metricFrame g ho hA).cover.frame l (lift (h.map q))) =
        fderiv ℝ (toChosen (k (liftIndex q.2)) (timeCons q.1 (liftCoord q.2)))
          (timeCons q.1 (liftCoord q.2))
            (timeCons v.1 (coordinates (overAtlas A') (liftIndex q.2) (lift q.2) v.2)) := by
  subst hv
  obtain ⟨e, he, hd⟩ := h.exists_mfderiv hq
  have h1 := hC.mfderiv_frame he ⟨mem_univ _, (lift_mem_regular_iff_notMem q.2).2 hS⟩ i
  refine (congrArg (coordinates (overAtlas A) (liftIndex (h.map q)) (lift (h.map q) : Over A))
    h1.symm).trans (Eq.trans ?_ (hd _))
  exact congrArg (fun u : Over A => (coordinates (overAtlas A) u.index u (mfderiv
    (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, Coord 4) e (q.1, lift q.2)
      ((metricFrame g' ho' hA').cylinder.cover.frame i (q.1, lift q.2)) : Coord 4) : Coord 4))
        he.apply_lift.symm

omit hC in
/-- The chosen point over a point of the piece. -/
theorem IsPiece.lift_map (hq : q.1 ∈ T) : (lift (h.map q) : Over A) =
    chosen (k (liftIndex q.2)) (timeCons q.1 (liftCoord q.2)) := by
  rw [chosen, h.chart_timeCons _ hq (Over.coord_mem _), chart_coord, proj_lift]
  rfl

/-- The value of a one-form on a vector of the frame of the cylinder. -/
private theorem IsPiece.symm_sum_smul_toForm {b : FrameOneForm A} (hb : P.IsOneForm b)
    (hq : q.1 ∈ T) (hS : q.2 ∉ S) (i : Fin 4) {v : ℝ × Coord 3}
    (hv : (metricFrame g' ho' hA').cylinder.cover.frame i (q.1, lift q.2) = v) :
    (pieceTurn P k q).symm (∑ l, C q i l • toForm g hA b (h.map q) l) = spinValue (∑ ν,
      timeCons v.1 (coordinates (overAtlas A') (liftIndex q.2) (lift q.2) v.2) ν •
        b (k (liftIndex q.2)) (timeCons q.1 (liftCoord q.2)) ν) := by
  obtain ⟨U, t, ht, hU, htx, htr⟩ := exists_isFrameChange_toChosen P
    (h.timeCons_mem (i := liftIndex q.2) hq (Over.coord_mem _))
  have h3 := ht.quaternionTurn_sum hb hU
    (timeCons v.1 (coordinates (overAtlas A') (liftIndex q.2) (lift q.2) v.2))
  rw [htr] at h3
  rw [LinearIsometryEquiv.symm_apply_eq]
  refine (sum_smul_toForm g ho hA b (h.map q) fun l => C q i l).trans (Eq.trans ?_ h3.symm)
  rw [h.coordinates_sum ho hA ho' hA' hB hB' hC hq hS i hv, htx, ← h.lift_map hq]

/-- **One-forms** on a piece are a section and a one-form on the slice for each time. -/
theorem IsPiece.formMap_toForm {b : FrameOneForm A} (hb : P.IsOneForm b) (hq : q.1 ∈ T)
    (hS : q.2 ∉ S) : formMap (C q) (pieceTurn P k q).symm (toForm g hA b (h.map q)) =
      consForm 3 ℍ[ℝ] (WithLp.toLp 2 (toSection (timePart k b q.1) q.2,
        toForm g' hA' (slicePart k b q.1) q.2)) := by
  refine PiLp.ext fun i => ((formMap_apply_eq _ _ _ _).trans
    (h.symm_sum_smul_toForm ho hA ho' hA' hB hB' hC hb hq hS i rfl)).trans ?_
  have h1 (t : ℝ) (v : Coord 3) : spinValue (∑ ν, timeCons t v ν • b (k (liftIndex q.2))
      (timeCons q.1 (liftCoord q.2)) ν) = spinValue (t • b (k (liftIndex q.2))
        (timeCons q.1 (liftCoord q.2)) 0 + ∑ ν : Fin 3, v ν •
          slicePart k b q.1 (liftIndex q.2) (liftCoord q.2) ν) :=
    congrArg spinValue (Fin.sum_univ_succ _)
  refine Fin.cases ?_ (fun i => ?_) i
  · have h2 : coordinates (overAtlas A') (liftIndex q.2) (lift q.2 : Over A') 0 = 0 := map_zero _
    refine (h1 1 (coordinates (overAtlas A') (liftIndex q.2) (lift q.2 : Over A') 0)).trans ?_
    rw [h2]
    refine congrArg spinValue ((congrArg₂ (· + ·) (one_smul ℝ _) ?_).trans (add_zero _))
    exact Finset.sum_eq_zero fun ν _ => zero_smul_end3 _
  · refine (h1 0 (coordinates (overAtlas A') (liftIndex q.2) (lift q.2 : Over A')
      ((metricFrame g' ho' hA').cover.frame i (lift q.2)))).trans ?_
    rw [zero_smul_end3, zero_add]
    exact (toForm_apply g' ho' hA' (slicePart k b q.1) q.2 i).symm

variable {γ : FrameZeroForm A}

/-- The covariant derivatives of a section on a piece. -/
private theorem IsPiece.deriv_eq (hq : q.1 ∈ T) (hS : q.2 ∉ S) (hγ : P.IsZeroForm γ)
    {b : FrameOneForm A} (hb : P.IsOneForm b) (he : toForm g hA (covDeriv B γ) = toForm g hA b)
    (i : Fin 4) : (quaternionBundle g' ho' hA' hB').cylinder.deriv i
      (fun y => toSection (fun i x => γ (k i) (timeCons y.1 x)) y.2) q =
        consForm 3 ℍ[ℝ] (WithLp.toLp 2 (toSection (timePart k b q.1) q.2,
          toForm g' hA' (slicePart k b q.1) q.2)) i -
            ⁅s q i, toSection (fun i x => γ (k i) (timeCons q.1 x)) q.2⁆ := by
  have hx : q ∈ h.map.source := h.source_map ▸ ⟨hq, mem_univ _⟩
  have h1 := hC.deriv_comp i hx ((isSmooth_toSection g ho hA hB hγ).isDiffAt (h.map q))
  have h2 : (fun y => toSection (fun i x => γ (k i) (timeCons y.1 x)) y.2) =ᶠ[𝓝 q]
      fun y => (pieceTurn P k y).symm (toSection γ (h.map y)) := by
    filter_upwards [h.map.open_source.mem_nhds hx] with y hy
    rw [h.toSection_eq hγ hy.1, LinearIsometryEquiv.symm_apply_apply]
  refine (MetricBundle.deriv_congr_of_eventuallyEq h2 i).trans (h1.trans ?_)
  refine congrArg₂ (· - ·) (Eq.trans ?_ ((formMap_apply_eq _ _ _ _).symm.trans
    (congrArg (fun a : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => a i)
      (h.formMap_toForm ho hA ho' hA' hB hB' hC hb hq hS)))) (congrArg _ h2.self_of_nhds.symm)
  refine congrArg (pieceTurn P k q).symm (Finset.sum_congr rfl fun l _ => congrArg (_ • ·) ?_)
  rw [deriv_toSection g ho hA hB hγ, he]

/-- The slices of a section form a differentiable section. -/
private theorem IsPiece.isDiffAt_slices (hq : q.1 ∈ T) (hγ : P.IsZeroForm γ) :
    (quaternionBundle g' ho' hA' hB').cylinder.IsDiffAt
      (fun y => toSection (fun i x => γ (k i) (timeCons y.1 x)) y.2) q := by
  have hx : q ∈ h.map.source := h.source_map ▸ ⟨hq, mem_univ _⟩
  have h1 := hC.isSmoothAt_comp hx ((isSmooth_toSection g ho hA hB hγ).isSmoothAt (h.map q))
  refine MetricBundle.IsDiffAt.congr_of_eventuallyEq h1.isDiffAt ?_
  filter_upwards [h.map.open_source.mem_nhds hx] with y hy
  rw [h.toSection_eq hγ hy.1, LinearIsometryEquiv.symm_apply_apply]

/-- The derivative of a section in time. -/
private theorem IsPiece.deriv_zero (hq : q.1 ∈ T) (hγ : P.IsZeroForm γ) :
    (quaternionBundle g' ho' hA' hB').cylinder.deriv 0
      (fun y => toSection (fun i x => γ (k i) (timeCons y.1 x)) y.2) q =
        spinValue (pderiv 0 (γ (k (liftIndex q.2))) (timeCons q.1 (liftCoord q.2))) := by
  refine (MetricBundle.cylinder_deriv_zero (F := (quaternionBundle g' ho' hA' hB').toMetricBundle)
    (h.isDiffAt_slices ho hA ho' hA' hB hB' hC hq hγ)).trans (HasDerivAt.deriv ?_)
  have h1 : HasDerivAt (fun t => timeCons t (liftCoord q.2)) (timeEquiv (1, 0)) q.1 :=
    timeEquiv.hasFDerivAt.comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 (liftCoord q.2)))
  have h2 : timeEquiv (1, 0) = EuclideanSpace.single 0 1 := by
    ext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [timeCons]
  rw [h2] at h1
  have h3 : HasDerivAt (fun t => γ (k (liftIndex q.2)) (timeCons t (liftCoord q.2))) _ q.1 :=
    (((hγ.1 _).contDiffAt ((A.isOpen_domain _).mem_nhds (h.timeCons_mem hq
      (Over.coord_mem _)))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.1 h1
  exact spinCLM.hasFDerivAt.comp_hasDerivAt q.1 h3

/-- The derivatives of a section in space. -/
private theorem IsPiece.deriv_succ (hPQ : IsPullBack P Q T k) (hq : q.1 ∈ T)
    (hγ : P.IsZeroForm γ) (i : Fin 3) : (quaternionBundle g' ho' hA' hB').cylinder.deriv i.succ
      (fun y => toSection (fun i x => γ (k i) (timeCons y.1 x)) y.2) q =
        toForm g' hA' (covDeriv B' fun i x => γ (k i) (timeCons q.1 x)) q.2 i :=
  (MetricBundle.cylinder_deriv_succ (F := (quaternionBundle g' ho' hA' hB').toMetricBundle)
    (h.isDiffAt_slices ho hA ho' hA' hB hB' hC hq hγ) i).trans
      (deriv_toSection g' ho' hA' hB' (h.isZeroForm_slice hPQ hq hγ) i q.2)

/-- Commutators with the difference of the connections on a piece. -/
private theorem IsPiece.lie_shift (hPQ : IsPullBack P Q T k) (hq : q.1 ∈ T) (hS : q.2 ∉ S)
    (hγ : P.IsZeroForm γ) (i : Fin 4) :
    ⁅s q i, toSection (fun i x => γ (k i) (timeCons q.1 x)) q.2⁆ =
      ⁅consForm 3 ℍ[ℝ] (WithLp.toLp 2 (toSection (timePart k B q.1) q.2,
        toForm g' hA' (slicePart k B q.1 - B') q.2)) i,
          toSection (fun i x => γ (k i) (timeCons q.1 x)) q.2⁆ := by
  have h1 := h.deriv_eq ho hA ho' hA' hB hB' hC hq hS hγ (isOneForm_covDeriv hB hγ)
    (toForm_indicator g hA _).symm
  have hz := h.timeCons_mem (i := liftIndex q.2) hq (Over.coord_mem _)
  refine Fin.cases ?_ (fun i => ?_) i
  · have h2 := h1 0
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', h.deriv_zero ho hA ho' hA' hB hB' hC hq hγ] at h2
    refine h2.trans ?_
    show spinValue ((A.domain _).indicator (covDeriv B γ _) _ 0) - spinValue _ =
      ⁅spinValue (B _ _ 0), spinValue (γ _ _)⁆
    rw [indicator_of_mem hz, Ring.lie_def, ← spin_bracket (hB.2.2.1 _ _ _) (hγ.2.2.1 _ _), covDeriv]
    exact sub_eq_of_eq_add' (map_add spinCLM _ _)
  · have h2 := h1 i.succ
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq',
      h.deriv_succ ho hA ho' hA' hB hB' hC hPQ hq hγ] at h2
    refine h2.trans ((congrArg (fun a : Bifold A' → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a q.2 i)
      (toForm_sub g' hA' _ _)).symm.trans (toForm_eq_lie g' ho' hA' (fun μ => ?_) (hγ.2.2.1 _ _)
        (fun μ => ?_) i))
    · show star (B _ _ _ - B' _ _ _) = -(B _ _ _ - B' _ _ _)
      rw [star_sub_end3, hB.2.2.1, hB'.2.2.1]
      abel
    · show (A.domain _).indicator (covDeriv B γ _) _ _ - covDeriv B' _ _ _ _ =
        (B _ _ _ - B' _ _ _) * _ - _ * (B _ _ _ - B' _ _ _)
      rw [indicator_of_mem hz, covDeriv, covDeriv, pderiv_timeCons (((hγ.1 _).contDiffAt
        ((A.isOpen_domain _).mem_nhds hz)).differentiableAt (by simp)), add_sub_add_left_eq_sub,
        sub_mul, mul_sub]
      abel

/-- **The difference of the connections** on a piece. -/
theorem IsPiece.shift_eq (hPQ : IsPullBack P Q T k) (hq : q.1 ∈ T) (hS : q.2 ∉ S) : s q =
    consForm 3 ℍ[ℝ] (WithLp.toLp 2 (toSection (timePart k B q.1) q.2,
      toForm g' hA' (slicePart k B q.1 - B') q.2)) := by
  refine PiLp.ext fun i => sub_eq_zero.1
    (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie ?_ fun v => ?_)
  · rw [Quaternion.re_sub, hC.re_eq_zero, zero_sub, neg_eq_zero]
    exact Fin.cases (FlatModel.spin_re _) (fun _ => FlatModel.spin_re _) i
  · obtain ⟨γ, hγ, hv⟩ := exists_isZeroForm_apply_eq g ho hA hB
      (h.timeCons_mem (i := liftIndex q.2) hq (Over.coord_mem _))
      (h.axes_eq (liftIndex q.2) ▸ WebProductCylinder.isFree_map.2
        (mem_regular_iff.1 ((lift_mem_regular_iff_notMem q.2).2 hS))) v
    have h1 := h.lie_shift ho hA ho' hA' hB hB' hC hPQ hq hS hγ i
    have h2 : toSection (fun i x => γ (k i) (timeCons q.1 x)) q.2 = imQuaternion (vecPart v) :=
      (congrArg spinValue hv).trans (spinValue_skewOf v)
    rw [h2, Ring.lie_def, Ring.lie_def, ← sub_eq_zero] at h1
    rw [Ring.lie_def, ← re_add_imQuaternion_vecPart v, mul_add, add_mul, Quaternion.coe_commutes,
      add_sub_add_left_eq_sub, ← h1, sub_mul, mul_sub]
    abel

end Official

end FurtherProofs.Orbifold

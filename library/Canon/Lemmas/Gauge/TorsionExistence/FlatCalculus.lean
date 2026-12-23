/-
The covariant derivative of forms in a parallel frame.
-/
import Canon.Lemmas.Gauge.TorsionExistence.LocalFrames
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CechFamilies
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Forms in a parallel frame

On an open set with a parallel frame `e` of the adjoint bundle of a connection a form with values
in the Lie algebra is `∑ᵢ eᵢ ωᵢ` for forms `ωᵢ` with real values, and its covariant exterior
derivative is `∑ᵢ eᵢ dωᵢ`.  So on such a set the covariant derivative complex is that of the real
forms: it squares to zero, keeps smoothness and values, and parallel sections have locally
constant coordinates.

## Main definitions and results

* `Gauge.frameMul a σ`: the form `a σ` for a function `a` and a real form `σ`.
* `Gauge.frameCoord B a η`: the real form `B (a, η)`.
* `Gauge.IsParallelFrameOn.covariantExtDeriv_eq`: `d_A η = ∑ᵢ eᵢ d ωᵢ`.
* `Gauge.HasLocalFrames A B r`: every point has a neighbourhood with a parallel frame.
-/

namespace Gauge

open scoped Manifold ContDiff Topology

open Set IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r p : ℕ}

/-- The product of a function with values in the algebra and a real form. -/
def frameMul (a : M → 𝔸) (σ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ) :
    (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸 := fun x =>
  ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] 𝔸 →L[ℝ] 𝔸).flip (a x)).compContinuousAlternatingMap
    (σ x)

omit [IsManifold I ∞ M] in
/-- The values of the product. -/
theorem frameMul_apply (a : M → 𝔸) (σ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ) (x : M)
    (v : Fin p → TangentSpace I x) : frameMul a σ x v = σ x v • a x :=
  rfl

variable [FiniteDimensional ℝ 𝔸]

/-- The real form `B (a, η)`. -/
def frameCoord (B : LinearMap.BilinForm ℝ 𝔸) (a : M → 𝔸)
    (η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸) :
    (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ := fun x =>
  (B.toContinuousBilinearMap (a x)).compContinuousAlternatingMap (η x)

omit [IsManifold I ∞ M] in
/-- The values of the coordinate. -/
theorem frameCoord_apply (B : LinearMap.BilinForm ℝ 𝔸) (a : M → 𝔸)
    (η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸) (x : M) (v : Fin p → TangentSpace I x) :
    frameCoord B a η x v = B (a x) (η x v) :=
  rfl

section Pointwise

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {L : M → V →L[ℝ] W}
  {η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] V} {x : M}

omit [FiniteDimensional ℝ 𝔸] in
/-- A smooth field of linear maps applied to a form that is `C^k` at a point gives such a form. -/
theorem contDiffWithinAt_formInChart_clm_comp {k : WithTop ℕ∞} (hk : k ≤ ∞)
    (hL : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] W) ∞ L x)
    (hη : ContDiffWithinAt ℝ k (Manifold.formInChartB I x η) (range I) (extChartAt I x x)) :
    ContDiffWithinAt ℝ k (Manifold.formInChartB I x
      (fun y => (L y).compContinuousAlternatingMap (η y))) (range I) (extChartAt I x x) := by
  rw [Manifold.formInChart_clm_comp]
  have h1 : ContDiffWithinAt ℝ k (fun z => L ((extChartAt I x).symm z)) (range I)
      (extChartAt I x x) := by
    have h2 := (contMDiffAt_iff.1 hL).2
    simpa only [Function.comp_def, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
      using h2.of_le hk
  exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V W
    (Fin p)).isBoundedBilinearMap.contDiff.comp_contDiffWithinAt (h1.prodMk hη)

omit [FiniteDimensional ℝ 𝔸] in
/-- A field of linear maps differentiable at a point applied to a form differentiable there gives
such a form. -/
theorem differentiableWithinAt_formInChart_clm_comp
    (hL : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] W) ∞ L x)
    (hη : DifferentiableWithinAt ℝ (Manifold.formInChartB I x η) (range I) (extChartAt I x x)) :
    DifferentiableWithinAt ℝ (Manifold.formInChartB I x
      (fun y => (L y).compContinuousAlternatingMap (η y))) (range I) (extChartAt I x x) := by
  rw [Manifold.formInChart_clm_comp]
  exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V W
    (Fin p)).isBoundedBilinearMap.differentiable.differentiableAt.comp_differentiableWithinAt _
    ((hL.mdifferentiableAt (by simp)).differentiableWithinAt_writtenInExtChartAt.prodMk hη)

end Pointwise

variable {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸} {U : Set M}
  {e : Fin r → M → 𝔸}

namespace IsParallelFrameOn

variable (h : IsParallelFrameOn A B U e)
include h

/-- The coordinates of a form that is smooth at a point of the set are smooth there. -/
theorem contDiffWithinAt_frameCoord {x : M} (hx : x ∈ U) (i : Fin r)
    {η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    (hη : ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x η) (range I) (extChartAt I x x)) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x (frameCoord B (e i) η)) (range I)
      (extChartAt I x x) :=
  contDiffWithinAt_formInChart_clm_comp le_rfl
    ((B.toContinuousBilinearMap.contMDiff.contMDiffAt).comp x (h.contMDiffAt i x hx)) hη

/-- The coordinates of a form that is differentiable at a point of the set are differentiable
there. -/
theorem differentiableWithinAt_frameCoord {x : M} (hx : x ∈ U) (i : Fin r)
    {η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    (hη : DifferentiableWithinAt ℝ (Manifold.formInChartB I x η) (range I) (extChartAt I x x)) :
    DifferentiableWithinAt ℝ (Manifold.formInChartB I x (frameCoord B (e i) η)) (range I)
      (extChartAt I x x) :=
  differentiableWithinAt_formInChart_clm_comp
    ((B.toContinuousBilinearMap.contMDiff.contMDiffAt).comp x (h.contMDiffAt i x hx)) hη

omit [FiniteDimensional ℝ 𝔸] in
/-- A frame function times a smooth real form is a smooth form with values in the Lie algebra. -/
theorem isLieForm_frameMul (i : Fin r) {V : Set M} (hVU : V ⊆ U)
    {σ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    (hσ : ∀ x ∈ V, ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x σ) (range I)
      (extChartAt I x x)) :
    IsLieForm G V (frameMul (e i) σ) := fun x hx =>
  ⟨contDiffWithinAt_formInChart_clm_comp le_rfl
      (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] 𝔸 →L[ℝ] 𝔸).flip.contMDiff.contMDiffAt).comp x
        (h.contMDiffAt i x (hVU hx))) (hσ x hx),
    fun _ => Submodule.smul_mem _ _ (h.mem_span i x (hVU hx))⟩

omit [FiniteDimensional ℝ 𝔸] in
/-- The covariant derivative of a frame function times a real form is the frame function times
the derivative of the form. -/
theorem covariantExtDeriv_frameMul (i : Fin r) {x : M} (hx : x ∈ U)
    {σ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    (hσ : DifferentiableWithinAt ℝ (Manifold.formInChartB I x σ) (range I) (extChartAt I x x)) :
    A.covariantExtDeriv (frameMul (e i) σ) x = frameMul (e i) (Manifold.extDeriv I σ) x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h1 := Manifold.extDeriv_bilinear_comp_apply
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] 𝔸 →L[ℝ] 𝔸).flip
    ((h.contMDiffAt i x hx).mdifferentiableAt (by simp)) hσ v
  have h2 := Manifold.wedgeOne_apply (I := I) (commutator 𝔸) A.toFun (frameMul (e i) σ) x v
  show Manifold.extDeriv I (frameMul (e i) σ) x v +
    Manifold.wedgeOne I (commutator 𝔸) A.toFun (frameMul (e i) σ) x v = _
  rw [h2]
  refine (congrArg (· + _) h1).trans ?_
  rw [add_right_comm, ← Finset.sum_add_distrib, Finset.sum_eq_zero fun l _ => ?_, zero_add]
  · rfl
  rw [← smul_add]
  show (-1 : ℤ) ^ (l : ℕ) • (σ x (Fin.removeNth l v) •
      NormedSpace.fromTangentSpace (e i x) (mfderiv I 𝓘(ℝ, 𝔸) (e i) x (v l)) +
    (A x ![v l] * (σ x (Fin.removeNth l v) • e i x) -
      σ x (Fin.removeNth l v) • e i x * A x ![v l])) = 0
  rw [h.deriv_eq i x hx (v l), mul_smul_comm, smul_mul_assoc, smul_sub]
  abel_nf

/-- A form with values in the Lie algebra is the sum of its coordinates times the frame. -/
theorem sum_frameMul_frameCoord {η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸} {x : M}
    (hx : x ∈ U) (hη : ∀ v, η x v ∈ Submodule.span ℝ (lieAlgebra G)) :
    (∑ i, frameMul (e i) (frameCoord B (e i) η)) x = η x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
  exact h.sum_smul_eq x hx _ (hη v)

/-- **The covariant derivative in a parallel frame** is the derivative of the coordinates. -/
theorem covariantExtDeriv_eq (hU : IsOpen U)
    {η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸} {x : M} (hx : x ∈ U)
    (hval : ∀ y ∈ U, ∀ v, η y v ∈ Submodule.span ℝ (lieAlgebra G))
    (hd : DifferentiableWithinAt ℝ (Manifold.formInChartB I x η) (range I) (extChartAt I x x)) :
    A.covariantExtDeriv η x =
      (∑ i, frameMul (e i) (Manifold.extDeriv I (frameCoord B (e i) η))) x := by
  classical
  have hc : A.covariantExtDeriv η x =
      A.covariantExtDeriv (∑ i, frameMul (e i) (frameCoord B (e i) η)) x := by
    show Manifold.extDeriv I η x + _ = Manifold.extDeriv I _ x + _
    rw [Manifold.extDeriv_congr_of_eqOn hU
      (fun y hy => (h.sum_frameMul_frameCoord hy (hval y hy)).symm) hx]
    congr 1
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [Manifold.wedgeOne_apply, Manifold.wedgeOne_apply,
      h.sum_frameMul_frameCoord hx (hval x hx)]
  rw [hc, Finset.sum_apply]
  have hdiff : ∀ i, DifferentiableWithinAt ℝ
      (Manifold.formInChartB I x (frameMul (e i) (frameCoord B (e i) η))) (range I)
      (extChartAt I x x) := fun i =>
    differentiableWithinAt_formInChart_clm_comp
      (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] 𝔸 →L[ℝ] 𝔸).flip.contMDiff.contMDiffAt).comp x
        (h.contMDiffAt i x hx)) (h.differentiableWithinAt_frameCoord hx i hd)
  have hsum : ∀ s : Finset (Fin r), DifferentiableWithinAt ℝ
      (Manifold.formInChartB I x (∑ i ∈ s, frameMul (e i) (frameCoord B (e i) η))) (range I)
        (extChartAt I x x) ∧
      A.covariantExtDeriv (∑ i ∈ s, frameMul (e i) (frameCoord B (e i) η)) x =
        ∑ i ∈ s, frameMul (e i) (Manifold.extDeriv I (frameCoord B (e i) η)) x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simp only [Finset.sum_empty, Manifold.formInChart_zero]
                 exact differentiableWithinAt_const 0, ?_⟩
      simpa using A.covariantExtDeriv_smul_apply 0
        (0 : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸) x
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      refine ⟨by rw [Manifold.formInChart_add]; exact (hdiff i).add ih.1, ?_⟩
      rw [A.covariantExtDeriv_add_apply (hdiff i) ih.1, ih.2,
        h.covariantExtDeriv_frameMul i hx (h.differentiableWithinAt_frameCoord hx i hd)]
  exact (hsum Finset.univ).2

/-- The coordinates of a form annihilated by the covariant derivative are closed. -/
theorem extDeriv_frameCoord_eq_zero (hU : IsOpen U)
    {η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸} {x : M} (hx : x ∈ U)
    (hval : ∀ y ∈ U, ∀ v, η y v ∈ Submodule.span ℝ (lieAlgebra G))
    (hd : DifferentiableWithinAt ℝ (Manifold.formInChartB I x η) (range I) (extChartAt I x x))
    (h0 : A.covariantExtDeriv η x = 0) (i : Fin r) :
    Manifold.extDeriv I (frameCoord B (e i) η) x = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h1 := congrArg (fun F : TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] 𝔸 => B (e i x) (F v))
    (h.covariantExtDeriv_eq hU hx hval hd)
  rw [h0] at h1
  simp only [Finset.sum_apply, ContinuousAlternatingMap.sum_apply, frameMul_apply,
    bilin_sum_smul (h.orthonormal x hx)] at h1
  exact h1.symm.trans (map_zero _)

end IsParallelFrameOn

/-- Every point has an open neighbourhood with a parallel frame. -/
def HasLocalFrames (A : Connection I M G) (B : LinearMap.BilinForm ℝ 𝔸) (r : ℕ) : Prop :=
  ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ e : Fin r → M → 𝔸, IsParallelFrameOn A B U e

/-- With local frames the covariant derivative of a smooth form on an open set with values in
the Lie algebra is one. -/
theorem HasLocalFrames.isLieForm_covariantExtDeriv (hA : HasLocalFrames A B r) {V : Set M}
    (hV : IsOpen V) {θ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸} (hθ : IsLieForm G V θ) :
    IsLieForm G V (A.covariantExtDeriv θ) := by
  intro x hx
  obtain ⟨U, hU, hxU, e, he⟩ := hA x
  have he' := he.mono (inter_subset_left (t := V))
  have hW : IsOpen (U ∩ V) := hU.inter hV
  have hF : IsLieForm G (U ∩ V)
      (∑ i, frameMul (e i) (Manifold.extDeriv I (frameCoord B (e i) θ))) :=
    isLieForm_sum _ fun i _ => he'.isLieForm_frameMul i Subset.rfl fun y hy =>
      Manifold.contDiffWithinAt_formInChart_extDeriv hW
        (fun z hz => he'.contDiffWithinAt_frameCoord hz i (hθ z hz.2).1) hy
  have heq : ∀ y ∈ U ∩ V, A.covariantExtDeriv θ y =
      (∑ i, frameMul (e i) (Manifold.extDeriv I (frameCoord B (e i) θ))) y := fun y hy =>
    he'.covariantExtDeriv_eq hW hy (fun z hz => (hθ z hz.2).2)
      ((hθ y hy.2).1.differentiableWithinAt (by simp))
  obtain ⟨h1, h2⟩ := hF x ⟨hxU, hx⟩
  refine ⟨?_, fun v => by rw [heq x ⟨hxU, hx⟩]; exact h2 v⟩
  have h3 := Manifold.formInChart_eventuallyEq_of_eventuallyEq (I := I) x (mem_extChartAt_target x)
    (by rw [extChartAt_to_inv]; filter_upwards [hW.mem_nhds ⟨hxU, hx⟩] with y hy using heq y hy)
  exact h1.congr_of_eventuallyEq h3 (h3.self_of_nhdsWithin (mem_range_self _))

/-- With local frames the covariant derivative squares to zero. -/
theorem HasLocalFrames.covariantExtDeriv_covariantExtDeriv (hA : HasLocalFrames A B r) {V : Set M}
    (hV : IsOpen V) {θ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸} (hθ : IsLieForm G V θ)
    {x : M} (hx : x ∈ V) : A.covariantExtDeriv (A.covariantExtDeriv θ) x = 0 := by
  obtain ⟨U, hU, hxU, e, he⟩ := hA x
  have he' := he.mono (inter_subset_left (t := V))
  have hW : IsOpen (U ∩ V) := hU.inter hV
  have hdθ := hA.isLieForm_covariantExtDeriv hV hθ
  rw [he'.covariantExtDeriv_eq hW ⟨hxU, hx⟩ (fun z hz => (hdθ z hz.2).2)
    ((hdθ x hx).1.differentiableWithinAt (by simp))]
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [Finset.sum_apply, ContinuousAlternatingMap.sum_apply, frameMul_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have heq : ∀ y ∈ U ∩ V, frameCoord B (e i) (A.covariantExtDeriv θ) y =
      Manifold.extDeriv I (frameCoord B (e i) θ) y := by
    intro y hy
    refine ContinuousAlternatingMap.ext fun w => ?_
    rw [frameCoord_apply, he'.covariantExtDeriv_eq hW hy (fun z hz => (hθ z hz.2).2)
      ((hθ y hy.2).1.differentiableWithinAt (by simp))]
    simp only [Finset.sum_apply, ContinuousAlternatingMap.sum_apply, frameMul_apply,
      bilin_sum_smul (he'.orthonormal y hy)]
  rw [Manifold.extDeriv_congr_of_eqOn hW heq ⟨hxU, hx⟩, Manifold.extDeriv_extDeriv_apply hW
    (fun y hy => he'.contDiffWithinAt_frameCoord hy i (hθ y hy.2).1) ⟨hxU, hx⟩]
  exact zero_smul ℝ _

end

end Gauge

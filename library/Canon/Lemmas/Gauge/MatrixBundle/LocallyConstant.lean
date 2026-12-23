/-
Flat connections given by locally constant transition functions, and forms of degree zero with
values in the adjoint bundle.
-/
import Canon.Lemmas.Gauge.MatrixBundle.CovariantComplex
import Canon.Lemmas.Manifold.DifferentialForm.Constant

/-!
# Bundles with locally constant transition functions

If the transition functions of a bundle are locally constant, the local forms zero are a flat
connection, and `d_A` is the exterior derivative on each member of the cover.  The forms of degree
zero with values in the adjoint bundle are the families of functions `f i` on the members of the
cover with `f j = g j i * f i * g i j`.

## Main definitions

* `Gauge.MatrixBundle.Connection.ofLocallyConstant P h`: the connection with local forms zero.
* `Gauge.MatrixBundle.zeroForm P f`: the family of forms of degree zero given by functions.

## Main results

* `Gauge.MatrixBundle.Connection.isFlat_ofLocallyConstant`: the connection is flat.
* `Gauge.MatrixBundle.Connection.covariantExtDeriv_ofLocallyConstant`: its covariant exterior
  derivative.
* `Gauge.MatrixBundle.zeroForm_mem_adjointForms`: the functions that make a form with values in the
  adjoint bundle.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The form of degree zero given by a function is smooth at a point exactly when the function
is. -/
theorem contDiffWithinAt_formInChart_constOfIsEmpty_iff (f : M → V) (x : M) :
    ContDiffWithinAt ℝ ∞ (formInChartB I x fun y =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y)) (range I)
        (extChartAt I x x) ↔ ContMDiffAt I 𝓘(ℝ, V) ∞ f x := by
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt, formInChart_constOfIsEmpty]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E V (Fin 0)).symm.contDiff
      (n := ∞)).comp_contDiffWithinAt h
  · exact ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E V (Fin 0)).contDiff
      (n := ∞)).comp_contDiffWithinAt h

end Manifold

namespace Gauge.MatrixBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The connection with local forms zero on a bundle whose transition functions are locally
constant. -/
def Connection.ofLocallyConstant (P : MatrixBundle I M G)
    (h : ∀ i j, ∀ x ∈ P.baseSet i ∩ P.baseSet j,
      P.transition i j =ᶠ[𝓝 x] fun _ => P.transition i j x) : P.Connection where
  form _ := 0
  smoothOn _ x₀ := ((Manifold.isSmoothForm_zero (k := 1)) x₀).mono inter_subset_left
  mem_lieAlgebra _ _ _ _ t := by simp
  form_eq_zero _ _ _ := rfl
  compatible i j x hx v := by
    rw [(h i j x hx).mfderiv_eq, mfderiv_const]
    simp

variable {P : MatrixBundle I M G} {h : ∀ i j, ∀ x ∈ P.baseSet i ∩ P.baseSet j,
  P.transition i j =ᶠ[𝓝 x] fun _ => P.transition i j x}

/-- For this connection `d_A` is the exterior derivative on each member of the cover. -/
theorem Connection.covariantExtDeriv_ofLocallyConstant {k : ℕ}
    (η : P.ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) {i : P.ι} {x : M}
    (hx : x ∈ P.baseSet i) :
    (ofLocallyConstant P h).covariantExtDeriv η i x = Manifold.extDeriv I (η i) x := by
  rw [Connection.covariantExtDeriv_apply _ η hx]
  refine (congrArg (Manifold.extDeriv I (η i) x + ·) ?_).trans (add_zero _)
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (Manifold.wedgeOne_apply _ _ _ _ _).trans (Finset.sum_eq_zero fun l _ => ?_)
  simp [ofLocallyConstant]

/-- This connection is flat. -/
theorem Connection.isFlat_ofLocallyConstant : (ofLocallyConstant P h).IsFlat := by
  intro i x hx
  have h1 : Manifold.extDeriv I (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸) x = 0 := by
    have h := Manifold.extDeriv_smul (I := I) (0 : ℝ)
      (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸)
    rw [zero_smul, zero_smul] at h
    exact congrFun h x
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (congrArg₂ (· + ·) (congrArg (fun F => F v) h1)
    (Manifold.wedgeOne_apply (ContinuousLinearMap.mul ℝ 𝔸)
      (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸) 0 x v)).trans ?_
  simp

open scoped Classical in
/-- The family of forms of degree zero given by functions `f i` on the members of the cover. -/
def zeroForm (P : MatrixBundle I M G) (f : P.ι → M → 𝔸) :
    P.ι → (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸 := fun i x =>
  if x ∈ P.baseSet i then
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f i x)
  else 0

/-- The form of degree zero given by functions depends additively on them. -/
theorem zeroForm_add (P : MatrixBundle I M G) (f g : P.ι → M → 𝔸) :
    P.zeroForm (f + g) = P.zeroForm f + P.zeroForm g := by
  funext i x
  simp only [zeroForm, Pi.add_apply]
  split_ifs
  · rfl
  · exact (add_zero _).symm

/-- The form of degree zero given by functions depends linearly on them. -/
theorem zeroForm_smul (P : MatrixBundle I M G) (c : ℝ) (f : P.ι → M → 𝔸) :
    P.zeroForm (c • f) = c • P.zeroForm f := by
  funext i x
  simp only [zeroForm, Pi.smul_apply]
  split_ifs
  · rfl
  · exact (smul_zero _).symm

/-- Near a point of a member of the cover the form is the function `f i`. -/
theorem zeroForm_eventuallyEq (P : MatrixBundle I M G) (f : P.ι → M → 𝔸) {i : P.ι} {x : M}
    (hx : x ∈ P.baseSet i) : ∀ᶠ y in 𝓝 x, P.zeroForm f i y =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f i y) := by
  filter_upwards [(P.isOpen_baseSet i).mem_nhds hx] with y hy
  exact if_pos hy

/-- Smooth functions `f i` with values in the span of the Lie algebra and
`f j = g j i * f i * g i j` make a form of degree zero with values in the adjoint bundle. -/
theorem zeroForm_mem_adjointForms {P : MatrixBundle I M G} {f : P.ι → M → 𝔸}
    (hf : ∀ i, ∀ x ∈ P.baseSet i, ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (f i) x)
    (hm : ∀ i, ∀ x ∈ P.baseSet i, f i x ∈ Submodule.span ℝ (lieAlgebra G))
    (hc : ∀ i j, ∀ x ∈ P.baseSet i ∩ P.baseSet j,
      f j x = P.transition j i x * f i x * P.transition i j x) :
    P.zeroForm f ∈ P.adjointForms 0 := by
  refine ⟨fun i => contDiffOn_chartDomain_iff.2 fun x hx => ?_, fun i x v => ?_,
    fun i x hx => if_neg hx, fun i j x hx v => ?_⟩
  · have h1 := Manifold.formInChart_eventuallyEq_of_eventuallyEq (I := I) x
      (mem_extChartAt_target x) (by rw [extChartAt_to_inv]; exact P.zeroForm_eventuallyEq f hx)
    exact ((Manifold.contDiffWithinAt_formInChart_constOfIsEmpty_iff (f i) x).2
      (hf i x hx)).congr_of_eventuallyEq h1 (h1.self_of_nhdsWithin (mem_range_self _))
  · unfold zeroForm
    split_ifs with hx
    · exact hm i x hx
    · exact Submodule.zero_mem _
  · unfold zeroForm
    rw [if_pos hx.1, if_pos hx.2]
    exact hc i j x hx

/-- The exterior derivative of a form of degree zero given by functions. -/
theorem extDeriv_zeroForm_apply {P : MatrixBundle I M G} {f : P.ι → M → 𝔸} {i : P.ι} {x : M}
    (hx : x ∈ P.baseSet i) (hf : MDifferentiableAt I 𝓘(ℝ, 𝔸) (f i) x) (v : TangentSpace I x) :
    Manifold.extDeriv I (P.zeroForm f i) x ![v] = mfderiv I 𝓘(ℝ, 𝔸) (f i) x v := by
  rw [Manifold.extDeriv_congr_of_eventuallyEq (P.zeroForm_eventuallyEq f hx)]
  exact Manifold.extDeriv_constOfIsEmpty_apply (f i) x hf v

end Gauge.MatrixBundle

end

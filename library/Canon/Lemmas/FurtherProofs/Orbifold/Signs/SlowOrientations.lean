/-
Orientations of the operators of a critical connection with two complex linear ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TwoSwitches
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SplitOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SwitchedHessians
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Constant

/-!
# Orientations for another complex linear end

The operator which orients a critical connection over a closed three-orbifold is complex linear at
early times, where it is the complex linear part of the linearised equation.  With another complex
linear operator in the place of this part the orientations correspond to each other.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.UnitForm.IsSmooth.splitTerm`: the terms, which change from
  one complex linear operator to the other and then to the linearised equation.

## Main result

* `FurtherProofs.Orbifold.SlowOperators.existsUnique_equiv_ray`: **the orientations.**
-/

open Filter MeasureTheory Module Set
open Supplements.DeterminantLine (IsInducedBy Line)
open SingularInstanton (Border TransportSign)
open scoped Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

open InstantonKnot (IsBoundedTerm IsPathOperator IsSlidingTerm IsWeakEigenvector diagonal_apply
  exists_isSlidingTerm_twoSwitches hessianMap_hessianMap inner_pairSymbol isSwitch_switchTime
  pairSymbol switchTime)

/-- The limits of terms which slide and are their own adjoints are bounded and symmetric. -/
private theorem isBoundedTerm_limit {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} {hT : SpectralFlow.SolvableOperator T} {k : EReal → EReal → End ℝ S}
    {K : C(EReal × EReal, UniformSpace.Completion S →L[ℝ] UniformSpace.Completion S)}
    (hK : IsSlidingTerm hT k K) (h : ∀ p q (u : S), (K (p, q)).adjoint u = k p q u) {p : EReal}
    (hp : ∀ t : ℝ, (t : EReal) + p = p) :
    IsBoundedTerm hT (k p p) ∧ ∀ u w, ⟪k p p u, w⟫ = ⟪u, k p p w⟫ := by
  have h1 := hK.isOrderZero p p
  simp only [hp] at h1
  refine ⟨h1.isBoundedTerm, fun u w => ?_⟩
  have h2 := (K (p, p)).adjoint_inner_right (u : UniformSpace.Completion S) w
  have h3 : K (p, p) u = k p p u := by
    simpa [diagonal_apply] using (hK.isOrderZero p p).apply_coe 0 u
  rw [h, h3, UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe] at h2
  exact h2.symm

/-- The terms between two complex linear operators are complex linear. -/
private theorem sub_apply_comm {S : Type*} [AddCommGroup S] [Module ℝ S] {J D H C : End ℝ S}
    (hJ : ∀ u, J (J u) = -u) (hC : ∀ u, C (J u) = J (C u)) (r : ℝ) (u : S) :
    (-H) (J u) - ((1 - r) • (complexHomotopy J D 1 - H) + r • (C - H)) (J u) =
      J ((-H) u - ((1 - r) • (complexHomotopy J D 1 - H) + r • (C - H)) u) := by
  simp only [complexHomotopy, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, map_sub, map_add, map_smul, map_neg, hJ, hC]
  module

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm}

/-- The terms of a critical connection `A`: early those of the operator `C`, then those of the
complex linear part of the linearised equation, and then those of the linearised equation. -/
def SliceDatum.UnitForm.IsSmooth.splitTerm (hv : v.IsSmooth) (A : {B // N.term.IsCritical B})
    (C : End ℝ (SmoothSection N.bundle.imaginaryPairs)) (p q : EReal) :
    End ℝ (SmoothSection N.bundle.imaginaryPairs) :=
  switchTime q • ((1 - switchTime p) • hv.trajectoryTerm A.2.isTrajectory ⊥ ⊥ +
      switchTime p • (C - N.bundle.hessian N.bundle.isConnection_zero.1)) +
    (1 - switchTime q) • hv.trajectoryTerm A.2.isTrajectory ⊤ ⊤

private theorem splitTerm_bot {hv : v.IsSmooth} {A : {B // N.term.IsCritical B}}
    {C : End ℝ (SmoothSection N.bundle.imaginaryPairs)} (p : EReal) : hv.splitTerm A C p ⊥ =
      (1 - switchTime p) • hv.trajectoryTerm A.2.isTrajectory ⊥ ⊥ +
        switchTime p • (C - N.bundle.hessian N.bundle.isConnection_zero.1) := by
  have h {M : Type _} [AddCommGroup M] [Module ℝ M] (x y : M) :
      switchTime ⊥ • x + (1 - switchTime ⊥) • y = x := by
    simp [show switchTime ⊥ = 1 from rfl]
  exact h _ _

/-- Between two complex linear operators the terms are complex linear. -/
theorem splitTerm_comm {hv : v.IsSmooth} {A : {B // N.term.IsCritical B}}
    {C : End ℝ (SmoothSection N.bundle.imaginaryPairs)}
    (hC : ∀ u, C (hv.isComplexField.sections u) = hv.isComplexField.sections (C u)) (t : ℝ)
    (u : SmoothSection N.bundle.imaginaryPairs) :
    (-N.bundle.hessian N.bundle.isConnection_zero.1) (hv.isComplexField.sections.toLinearMap u) -
        hv.splitTerm A C (t + 0) (t + ⊥) (hv.isComplexField.sections.toLinearMap u) =
      hv.isComplexField.sections.toLinearMap
        ((-N.bundle.hessian N.bundle.isConnection_zero.1) u -
          hv.splitTerm A C (t + 0) (t + ⊥) u) := by
  rw [EReal.add_bot, splitTerm_bot]
  exact sub_apply_comm hv.sections_sections hC _ u

namespace SlowOperators

variable {hv : v.IsSmooth} {X : Type*} [AddCommGroup X] [Module ℝ X]

section Product

variable (𝒮 : SlowOperators hv X)

private theorem isBoundedTerm_sections (hv : v.IsSmooth) :
    IsBoundedTerm N.solvableOperator hv.isComplexField.sections.toLinearMap := by
  obtain ⟨_, _, h⟩ := QuaternionBundle.exists_isDirac_hessian N.bundle.isConnection_zero.1
  exact (hv.isBoundedTerm (InstantonKnot.isDirac_neg h)).1

/-- The complex structure keeps the slow paths. -/
private theorem product_mem {u : X} (hu : u ∈ 𝒮.space) :
    𝒮.product u ∈ 𝒮.space ∧ 𝒮.product (𝒮.product u) = -u := by
  obtain ⟨w, hw⟩ := (𝒮.isSlowSpace N.solvableOperator).exists_apply (isBoundedTerm_sections hv)
    ⟨u, hu⟩
  have h1 : (w : X) = 𝒮.product u := 𝒮.eq_product hw
  refine ⟨h1 ▸ w.2, h1 ▸ (𝒮.eq_product (u := -⟨u, hu⟩) fun t => ?_).symm⟩
  rw [map_neg, Pi.neg_apply]
  exact (hv.sections_sections _).symm.trans (congrArg hv.isComplexField.sections (hw t).symm)

end Product

variable [Nonempty N.Slice] (𝒮 : SlowOperators hv X) (hN : N.term.IsRegular)
  (A : {B // N.term.IsCritical B}) {C R : End ℝ (SmoothSection N.bundle.imaginaryPairs)}
  (hC : IsBoundedTerm N.solvableOperator (C - N.bundle.hessian N.bundle.isConnection_zero.1))
  (hR : ∀ u w : SmoothSection N.bundle.imaginaryPairs,
    ⟪(C - N.bundle.hessian N.bundle.isConnection_zero.1) u, w⟫ = ⟪u, R w⟫)
  (hCJ : ∀ u, C (hv.isComplexField.sections u) = hv.isComplexField.sections (C u))
  {D : EReal → EReal → X → X} (hD : ∀ p q, IsPathOperator (-N.bundle.hessian
    N.bundle.isConnection_zero.1) (fun t => hv.splitTerm A C (t + p) (t + q)) 𝒮.path (D p q))

include hC

omit [Nonempty N.Slice] 𝒮 in
/-- The terms slide. -/
private theorem exists_isSlidingTerm_splitTerm :
    ∃ B, IsSlidingTerm N.solvableOperator (hv.splitTerm A C) B := by
  obtain ⟨K, hK⟩ := hv.exists_isTrajectoryTerm A.2.isTrajectory
  exact exists_isSlidingTerm_twoSwitches
    (isBoundedTerm_limit hK.isSlidingTerm hK.adjoint_coe fun t => EReal.add_bot (t : EReal)).1 hC
    (isBoundedTerm_limit hK.isSlidingTerm hK.adjoint_coe EReal.coe_add_top).1 isSwitch_switchTime

include hD

omit [Nonempty N.Slice] in
/-- The operators are linear on the slow paths. -/
theorem isLinearMap_of_splitTerm (p q : EReal) : IsLinearMap ℝ fun u : 𝒮.space => D p q u := by
  obtain ⟨B, hB⟩ := exists_isSlidingTerm_splitTerm A hC
  exact (𝒮.isSlowSpace N.solvableOperator).isLinearMap N.hasSmoothCore (hB.isOrderZero p q) (hD p q)

include hR

omit [Nonempty N.Slice] in
/-- The terms of the operators slide and have adjoints. -/
theorem exists_isFamily_splitTerm : ∃ k K, 𝒮.IsFamily (hv.splitTerm A C) k K D ∧
    k ⊤ ⊤ = hv.trajectoryTerm A.2.isTrajectory ⊤ ⊤ := by
  obtain ⟨K, hK⟩ := hv.exists_isTrajectoryTerm A.2.isTrajectory
  have h₀ := isBoundedTerm_limit hK.isSlidingTerm hK.adjoint_coe fun t => EReal.add_bot (t : EReal)
  have h₂ := isBoundedTerm_limit hK.isSlidingTerm hK.adjoint_coe EReal.coe_add_top
  obtain ⟨B, hB⟩ := exists_isSlidingTerm_splitTerm (hv := hv) A hC
  refine ⟨fun p q => switchTime q • ((1 - switchTime p) • hv.trajectoryTerm A.2.isTrajectory ⊥ ⊥ +
    switchTime p • R) + (1 - switchTime q) • hv.trajectoryTerm A.2.isTrajectory ⊤ ⊤, B,
    ⟨hB, hB.adjoint_apply fun p q u w => ?_, hD⟩, by simp [switchTime]⟩
  simp only [SliceDatum.UnitForm.IsSmooth.splitTerm, LinearMap.add_apply, LinearMap.smul_apply,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hR, h₀.2, h₂.2]
  rfl

include hN hCJ

/-- **Orientations for another complex linear end.**  If the operator `C` is complex linear, then
complex framings relate the orientations of the determinant lines by exactly one bijection. -/
theorem existsUnique_equiv_ray {p : ℝ} (L₁ : IsLinearMap ℝ fun u : 𝒮.space => D ⊤ 0 u)
    (L₂ : IsLinearMap ℝ fun u : 𝒮.space => D p 0 u) (h0 : (fun _ => 0) ∈ 𝒮.forms)
    (hJ : IsLinearMap ℝ 𝒮.product) :
    ∃! e : Ray ℝ (Line L₁ 𝒮.space) ≃ Ray ℝ (Line L₂ 𝒮.space), ∀ {b f o},
      b.IsFraming (D ⊤ 0) 𝒮.space 𝒮.space 𝒮.forms → f.IsFraming (D p 0) 𝒮.space 𝒮.space 𝒮.forms →
        IsInducedBy b o → (IsInducedBy f (e o) ↔ ∃ c,
          c.IsComplexFraming (D 0 ⊥) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms ∧
            SplitsWithSign D 𝒮.shift 𝒮.space 𝒮.forms p f c b 1) := by
  obtain ⟨K, hK⟩ := hv.exists_isTrajectoryTerm A.2.isTrajectory
  obtain ⟨k, B, hB, hk⟩ := 𝒮.exists_isFamily_splitTerm A hC hR hD
  obtain ⟨m, hm⟩ := 𝒮.exists_areLocalForms N.solvableOperator
  have h2 := 𝒮.isSlowSpace N.solvableOperator
  exact IsSlidingTerm.existsUnique_equiv_ray hB.isSlidingTerm hB.adjoint_coe
    N.bundle.isParallelSymbol_imaginaryPairs inner_pairSymbol
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
    (congrArg _ (QuaternionBundle.hessian_eq_operator _).symm) N.hasSmoothCore h2 hD
    (hk ▸ hK.eq_zero_of_isWeakEigenvector hN A.2) hm
    (fun c u w => 𝒮.eq_shift) 𝒮.isTimeShift.zero (fun q hq c => 𝒮.comp_shift_mem c hq)
    (fun q hq => ((𝒮.isLinearMap hq).mk' _ ∘ₗ Submodule.subtype _).isLinear)
    (fun u hu => 𝒮.eq_zero hu) L₁ L₂ (fun q hq => by simpa using! 𝒮.smul_mem (-1) hq) h0
    (J := hJ.mk' _) (fun u hu => (𝒮.product_mem hu).1) (fun u hu => (𝒮.product_mem hu).2)
    (fun u hu => h2.apply_comm N.hasSmoothCore (hB.isSlidingTerm.isOrderZero 0 ⊥) (hD 0 ⊥)
      (isBoundedTerm_sections hv) (splitTerm_comm hCJ)
      (fun u w hw => (𝒮.eq_product (congrFun hw)).symm) ⟨u, hu⟩)
    fun q => 𝒮.neg_comp_product_mem

end SlowOperators

end FurtherProofs.Orbifold

/-
The wedge product of closed and exact forms.
-/
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz
import Canon.Manifold.DeRham

/-!
# The wedge product on closed forms

The wedge product of two closed real forms is closed, and it is exact if one of the factors is.  So
the class of the product depends only on the classes of the factors.

## Main results

* `FurtherTheorems.StolzTeichner.extDeriv_wedgeForms_eq_zero`: products of closed forms are closed.
* `FurtherTheorems.StolzTeichner.wedgeForms_mem_exactForms_left`,
  `FurtherTheorems.StolzTeichner.wedgeForms_mem_exactForms_right`: products with an exact factor are
  exact.
-/

open Manifold
open scoped ContDiff

set_option maxSynthPendingDepth 3

namespace FurtherTheorems.StolzTeichner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {p q r : ℕ}

/-- The wedge product is additive in the first form. -/
theorem wedgeForms_sub_left (α α' : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (β : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeForms (α - α') β = wedgeForms α β - wedgeForms α' β := by
  have h : wedgeForms (α - α' + α') β = wedgeForms (α - α') β + wedgeForms α' β :=
    funext fun _ => WedgeAlgebra.wedgeAt_add_left (E := E) _ _ _
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- The wedge product is additive in the second form. -/
theorem wedgeForms_sub_right (α : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (β β' : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeForms α (β - β') = wedgeForms α β - wedgeForms α β' := by
  have h : wedgeForms α (β - β' + β') = wedgeForms α (β - β') + wedgeForms α β' :=
    funext fun _ => WedgeAlgebra.wedgeAt_add_right (E := E) _ _ _
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- The wedge product with the zero form on the left vanishes. -/
theorem wedgeForms_zero_left (β : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeForms (0 : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ) β = 0 := by
  have h := wedgeForms_sub_left (0 : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ) 0 β
  rwa [sub_zero, sub_self] at h

/-- The wedge product with the zero form on the right vanishes. -/
theorem wedgeForms_zero_right (α : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ) :
    wedgeForms α (0 : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) = 0 := by
  have h := wedgeForms_sub_right α (0 : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) 0
  rwa [sub_zero, sub_self] at h

variable [IsManifold I ∞ M] {α : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
  {β : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}

/-- **The wedge product of closed forms is closed.** -/
theorem extDeriv_wedgeForms_eq_zero (hα : IsSmoothForm I α) (hβ : IsSmoothForm I β)
    (dα : extDeriv I α = 0) (dβ : extDeriv I β = 0) : extDeriv I (wedgeForms α β) = 0 := by
  funext x
  refine ContinuousAlternatingMap.ext fun v =>
    (WedgeAlgebra.extDeriv_wedgeForms_apply hα hβ x v).trans ?_
  rw [dα, dβ, wedgeForms_zero_left, wedgeForms_zero_right]
  exact (congrArg ((0 : ℝ) + ·) (smul_zero _)).trans (add_zero _)

/-- A form whose degree is written in two ways is exact in one if it is in the other. -/
theorem mem_exactForms_of_cast {m n : ℕ} (h : m = n)
    {η : (x : M) → TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ}
    {θ : (x : M) → TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ} (hθ : θ ∈ exactForms I M n)
    (e : ∀ x (v : Fin n → TangentSpace I x), θ x v = η x (v ∘ ⇑(finCongr h))) :
    η ∈ exactForms I M m := by
  subst h
  rwa [show η = θ from funext fun x => ContinuousAlternatingMap.ext fun v => (e x v).symm]

/-- **An exact form times a closed form is exact.** -/
theorem wedgeForms_mem_exactForms_left (hα : α ∈ exactForms I M p) (hβ : IsSmoothForm I β)
    (dβ : extDeriv I β = 0) : wedgeForms α β ∈ exactForms I M (p + q) := by
  cases p with
  | zero =>
    rw [(Submodule.mem_bot ℝ).1 hα, wedgeForms_zero_left]
    exact zero_mem _
  | succ p =>
    obtain ⟨ζ, rfl⟩ := hα
    refine mem_exactForms_of_cast (Nat.add_right_comm p 1 q) (θ := extDeriv I (wedgeForms ζ.1 β))
      ⟨⟨_, WedgeAlgebra.isSmoothForm_wedgeForms ζ.2 hβ⟩, rfl⟩ fun x v => ?_
    refine (WedgeAlgebra.extDeriv_wedgeForms_apply ζ.2 hβ x v).trans ?_
    rw [dβ, wedgeForms_zero_right]
    exact (congrArg (_ + ·) (smul_zero _)).trans (add_zero _)

/-- **A closed form times an exact form is exact.** -/
theorem wedgeForms_mem_exactForms_right (hα : IsSmoothForm I α) (dα : extDeriv I α = 0)
    (hβ : β ∈ exactForms I M q) : wedgeForms α β ∈ exactForms I M (p + q) := by
  cases q with
  | zero =>
    rw [(Submodule.mem_bot ℝ).1 hβ, wedgeForms_zero_right]
    exact zero_mem _
  | succ q =>
    obtain ⟨ζ, rfl⟩ := hβ
    have h : wedgeForms α (extDeriv I ζ.1) =
        ((-1 : ℝ) ^ p) • extDeriv I (wedgeForms α ζ.1) := by
      funext x
      refine ContinuousAlternatingMap.ext fun v => ?_
      have e := WedgeAlgebra.extDeriv_wedgeForms_apply hα ζ.2 x v
      rw [dα, wedgeForms_zero_left] at e
      refine Eq.trans ?_ (congrArg (((-1 : ℝ) ^ p) • ·)
        (e.trans ((congrArg (· + _) rfl).trans (zero_add _)))).symm
      show _ = ((-1 : ℝ) ^ p) • ((-1 : ℝ) ^ p) • _
      rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    show wedgeForms α (extDeriv I ζ.1) ∈ _
    rw [h]
    exact Submodule.smul_mem _ _ ⟨⟨_, WedgeAlgebra.isSmoothForm_wedgeForms hα ζ.2⟩, rfl⟩

end FurtherTheorems.StolzTeichner

/-
Equations that carry the orientation of a capping operator exist.
-/
import Canon.KnotContact.CauchyRiemann
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Positive equations of capping operators

On a finite-dimensional space of maps that vanish off the half plane every linear form is a
combination of evaluations, so a basis of the solutions of a capping operator has coordinates of
this kind.

## Main results

* `KnotContact.exists_mem_discForms`: evaluations give all linear forms.
* `KnotContact.CappingOperator.exists_isPositive`: equations that carry the orientation exist.
-/

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {c : ReebChord K}

/-- On a finite-dimensional space of maps that vanish off the half plane every linear form is a
combination of evaluations. -/
theorem exists_mem_discForms {S : Submodule ℝ (ℂ → Vec)} [FiniteDimensional ℝ S]
    (hS : ∀ ξ ∈ S, ∀ z ∉ puncturedHalf (Fin.elim0 : Fin 0 → ℝ), ξ z = 0) (φ : Module.Dual ℝ S) :
    ∃ q ∈ discForms (Fin.elim0 : Fin 0 → ℝ), ∀ ξ : S, q ξ = φ ξ := by
  let W : Submodule ℝ (Module.Dual ℝ S) :=
    { carrier := {φ | ∃ q ∈ discForms (Fin.elim0 : Fin 0 → ℝ), ∀ ξ : S, q ξ = φ ξ}
      add_mem' := by
        rintro φ ψ ⟨q, hq, h⟩ ⟨q', hq', h'⟩
        exact ⟨q + q', Submodule.add_mem _ hq hq', fun ξ => congrArg₂ (· + ·) (h ξ) (h' ξ)⟩
      zero_mem' := ⟨0, Submodule.zero_mem _, fun _ => rfl⟩
      smul_mem' := by
        rintro a φ ⟨q, hq, h⟩
        exact ⟨a • q, Submodule.smul_mem _ a hq, fun ξ => congrArg (a * ·) (h ξ)⟩ }
  suffices hW : W = ⊤ from show φ ∈ W from hW ▸ Submodule.mem_top
  have h0 : W.dualCoannihilator = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun ξ hξ => Subtype.ext (funext fun z => ?_)
    rw [Submodule.mem_dualCoannihilator] at hξ
    by_cases hz : z ∈ puncturedHalf (Fin.elim0 : Fin 0 → ℝ)
    · have key (ℓ : Vec →L[ℝ] ℝ) : ℓ ((ξ : ℂ → Vec) z) = 0 :=
        hξ (ℓ.toLinearMap ∘ₗ LinearMap.proj z ∘ₗ S.subtype)
          ⟨_, Submodule.subset_span ⟨z, hz, ℓ, rfl⟩, fun _ => rfl⟩
      funext i
      exact Complex.ext (key (Complex.reCLM.comp (.proj i))) (key (Complex.imCLM.comp (.proj i)))
    · exact hS ξ ξ.2 z hz
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), h0, Submodule.dualAnnihilator_bot]

/-- The solutions of the equation on the half plane vanish off it. -/
theorem eq_zero_of_mem_halfPlaneSolutions {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec}
    {r : Vec} {ξ : ℂ → Vec} (hξ : ξ ∈ halfPlaneSolutions F B r) {z : ℂ}
    (hz : z ∉ puncturedHalf (Fin.elim0 : Fin 0 → ℝ)) : ξ z = 0 := by
  refine Submodule.span_induction (p := fun ξ _ => ξ z = 0) (fun ξ hξ => hξ.1.1 z hz) rfl
    (fun ξ η _ _ h h' => ?_) (fun a ξ _ h => ?_) hξ
  · rw [Pi.add_apply, h, h', add_zero]
  · rw [Pi.smul_apply, h, smul_zero]

namespace CappingOperator

variable (C : CappingOperator J c)

/-- The solutions have finite dimension. -/
theorem finiteDimensional :
    FiniteDimensional ℝ (halfPlaneSolutions C.frame C.potential (radialVector J c)) :=
  .of_finrank_pos (by rw [C.finrank_eq]; exact Nat.succ_pos _)

/-- A basis of the solutions with the orientation of the operator. -/
theorem exists_basis : ∃ b : Module.Basis (Fin (c.degree + 2)) ℝ
    (halfPlaneSolutions C.frame C.potential (radialVector J c)), b.orientation = C.orientation :=
  have := C.finiteDimensional
  ⟨(Module.finBasisOfFinrankEq ℝ _ C.finrank_eq).adjustToOrientation C.orientation,
    Module.Basis.orientation_adjustToOrientation _ _⟩

/-- **Equations that carry the orientation exist**. -/
theorem exists_isPositive : ∃ Q, C.IsPositive Q := by
  have := C.finiteDimensional
  obtain ⟨b, hb⟩ := C.exists_basis
  choose Q hQ hQb using fun i => exists_mem_discForms
    (fun ξ hξ z => eq_zero_of_mem_halfPlaneSolutions hξ) (b.coord i)
  refine ⟨Q, hQ, fun b' hb' => ?_⟩
  have e : (Matrix.of fun i j => Q i (b' j)) = b.toMatrix b' := by
    ext i j
    exact hQb i (b' j)
  rw [e]
  exact (b.orientation_eq_iff_det_pos b').1 (hb.trans hb'.symm)

end CappingOperator

end KnotContact

end

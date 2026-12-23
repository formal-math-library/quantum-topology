import Canon.AlgebraicTopology.KTheory.Global.Connective.Configuration
import Canon.Lemmas.GlobalKTheory.Configuration
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Configurations of lines

Configurations made of the lines through finitely many orthogonal nonzero elements of the
symmetric algebra, in particular through the powers of a variable.
-/

open MvPolynomial
open scoped InnerProductSpace OnePoint

noncomputable section

namespace GlobalKTheory

variable {n r : ℕ}

/-- The power `X i ^ j` in the symmetric algebra. -/
def varPow (i : Fin n) (j : ℕ) : Fock n := Fock.poly.symm (X i ^ j)

/-- Different powers of a variable are orthogonal, and `X i ^ j` has squared norm `j!`. -/
theorem inner_varPow (i : Fin n) (a b : ℕ) :
    ⟪varPow i a, varPow i b⟫_ℂ = if a = b then (a.factorial : ℂ) else 0 := by
  classical
  show Fock.pairing (X i ^ a) (X i ^ b) = _
  rw [X_pow_eq_monomial, X_pow_eq_monomial, Fock.pairing_eq_sum _ support_monomial_subset,
    Finset.sum_singleton]
  simp only [coeff_monomial, if_true, map_one, one_mul]
  by_cases h : a = b
  · subst h
    rw [if_pos rfl, if_pos rfl, mul_one, Fock.weight,
      Finset.prod_eq_single i (fun l _ hl => by simp [Finsupp.single_eq_of_ne hl])
        (fun hi => absurd (Finset.mem_univ i) hi)]
    simp
  · rw [if_neg h, if_neg fun he => h (Finsupp.single_injective i he).symm, mul_zero]

/-- A power of a variable is not zero. -/
theorem varPow_ne_zero (i : Fin n) (a : ℕ) : varPow i a ≠ 0 := fun h => by
  have := inner_varPow i a a
  rw [h, inner_zero_left, if_pos rfl] at this
  exact (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero a)) this.symm

/-- The lines through pairwise orthogonal elements, as a configuration indexed by `Fin r`. -/
def lineFamily (v : Fin r → Fock n) (hv : ∀ a b, a ≠ b → ⟪v a, v b⟫_ℂ = 0) :
    OrthogonalConfiguration (Fock n) (Option (Fin r)) none where
  space o := o.elim ⊥ fun a => ℂ ∙ v a
  space_basepoint := rfl
  pairwise_isOrtho a b hab := by
    rcases a with _ | a
    · exact Submodule.isOrtho_bot_left
    rcases b with _ | b
    · exact Submodule.isOrtho_bot_right
    show (ℂ ∙ v a) ⟂ (ℂ ∙ v b)
    rw [Submodule.isOrtho_span]
    rintro _ rfl _ rfl
    exact hv a b fun h => hab (congrArg Option.some h)
  finiteDimensional_iSup :=
    haveI := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
    Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range v))
      (iSup_le fun (o : Option (Fin r)) => by
        cases o with
        | none => exact bot_le
        | some a => exact Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self a)))

/-- The labelled lines `[ℂ v₁, …, ℂ v_r; k₁, …, k_r]`. -/
def labelledLines (v : Fin r → Fock n) (hv : ∀ a b, a ≠ b → ⟪v a, v b⟫_ℂ = 0)
    (k : Fin r → (Fin n → ℝ)) :
    LabelledConfiguration (Fock n) (OnePoint (Fin n → ℝ)) ∞ :=
  LabelledConfiguration.mk' ∞ (fun a => (k a : OnePoint (Fin n → ℝ))) (lineFamily v hv)

/-- The value of labelled lines at a finite label. -/
theorem space_labelledLines (v : Fin r → Fock n) (hv : ∀ a b, a ≠ b → ⟪v a, v b⟫_ℂ = 0)
    (k : Fin r → (Fin n → ℝ)) (w : Fin n → ℝ) :
    (labelledLines v hv k).space (w : OnePoint (Fin n → ℝ)) = ⨆ a, ⨆ (_ : k a = w), ℂ ∙ v a := by
  rw [labelledLines, Config.space_mk' _ _ (OnePoint.coe_ne_infty w)]
  simp only [OnePoint.coe_eq_coe]
  rfl

/-- The members of labelled lines span the span of the elements. -/
theorem iSup_labelledLines (v : Fin r → Fock n) (hv : ∀ a b, a ≠ b → ⟪v a, v b⟫_ℂ = 0)
    (k : Fin r → (Fin n → ℝ)) :
    (⨆ a, (labelledLines v hv k).space a) = Submodule.span ℂ (Set.range v) := by
  refine le_antisymm (iSup_le fun b => ?_) (Submodule.span_le.2 ?_)
  · induction b using OnePoint.rec with
    | infty => rw [(labelledLines v hv k).space_basepoint]; exact bot_le
    | coe w =>
      rw [space_labelledLines]
      exact iSup₂_le fun a _ => Submodule.span_mono (by simp)
  · rintro _ ⟨a, rfl⟩
    refine Submodule.mem_iSup_of_mem (k a : OnePoint (Fin n → ℝ)) ?_
    rw [space_labelledLines]
    exact le_iSup₂ (f := fun b (_ : k b = k a) => ℂ ∙ v b) a rfl (Submodule.mem_span_singleton_self _)

/-- The total dimension of `r` orthogonal nonzero lines is `r`. -/
theorem finrank_labelledLines (v : Fin r → Fock n) (hv : ∀ a b, a ≠ b → ⟪v a, v b⟫_ℂ = 0)
    (h0 : ∀ a, v a ≠ 0) (k : Fin r → (Fin n → ℝ)) :
    Module.finrank ℂ ↥(⨆ a, (labelledLines v hv k).space a) = r := by
  rw [iSup_labelledLines, finrank_span_eq_card
    (linearIndependent_of_ne_zero_of_inner_eq_zero h0 fun a b hab => hv a b hab), Fintype.card_fin]

end GlobalKTheory

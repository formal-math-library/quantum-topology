/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.CompactThom.SymmetricIrreducible
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Coherent states of the unitary groups

The powers of a variable in the symmetric powers are coherent states of the unitary group, whose
overlap is an entry on the diagonal.

## Main definitions

* `KTheory.CompactThom.unitaryStates`: the coherent states.
-/

noncomputable section

open MvPolynomial
open scoped Matrix ComplexConjugate

namespace KTheory.CompactThom

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- The unitary group is compact. -/
theorem compactSpace_unitaryGroup : CompactSpace (Matrix.unitaryGroup ι ℂ) := by
  have hB : IsCompact
      {A : Matrix ι ι ℂ | ∀ i, A i ∈ {v : ι → ℂ | ∀ j, v j ∈ Metric.closedBall 0 1}} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall 0 1
  refine isCompact_iff_compactSpace.1 (hB.of_isClosed_subset ?_ fun A hA i j => ?_)
  · have h : (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) = {A | star A * A = 1} :=
      Set.ext fun A => Matrix.mem_unitaryGroup_iff'
    rw [h]
    exact isClosed_eq (continuous_star.mul continuous_id) continuous_const
  · rw [mem_closedBall_zero_iff]
    exact entry_norm_bound_of_unitary hA i j

/-- **The number of monomials** of degree `N` is at most `2 ^ n` times that of half the degree. -/
theorem card_exponent_le (i₀ : ι) (N : ℕ) : Fintype.card (Exponent ι N) ≤
    2 ^ Fintype.card ι * Fintype.card (Exponent ι (N / 2)) := by
  let h : Exponent ι N → ι →₀ ℕ := fun a => a.1.mapRange (· / 2) (Nat.zero_div 2)
  have hdeg : ∀ a : Exponent ι N, 2 * (h a).degree + ∑ i, a.1 i % 2 = N := fun a => by
    refine Eq.trans ?_ (mem_exponent_iff.1 a.2)
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.div_add_mod _ _
  let f : Exponent ι N → (ι → Fin 2) × Exponent ι (N / 2) := fun a =>
    (fun i => ⟨a.1 i % 2, Nat.mod_lt _ two_pos⟩,
      ⟨h a + Finsupp.single i₀ (N / 2 - (h a).degree), mem_exponent_iff.2 (by
        have := hdeg a
        rw [map_add, Finsupp.degree_single]
        omega)⟩)
  refine (Fintype.card_le_of_injective f fun a b hab => ?_).trans (by simp)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
  have h1' : ∀ i, a.1 i % 2 = b.1 i % 2 := fun i => congrArg Fin.val (congrFun h1 i)
  have h3 : (h a).degree = (h b).degree := by
    have ha := hdeg a
    rw [Finset.sum_congr rfl fun i _ => h1' i] at ha
    have hb := hdeg b
    omega
  have h4 : h a = h b := by
    have := congrArg Subtype.val h2
    simp only [f, h3] at this
    exact add_right_cancel this
  refine Subtype.ext (Finsupp.ext fun i => ?_)
  have h5 : a.1 i / 2 = b.1 i / 2 := DFunLike.congr_fun h4 i
  have := h1' i
  omega

/-- The numbering of the monomials of degree `N`. -/
def exponentEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) :
    Exponent ι N ≃ Fin (Fintype.card (Exponent ι N)) :=
  Fintype.equivFin _

/-- The symmetric powers of the unitary group in numbered bases. -/
def symRep (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) : Matrix.unitaryGroup ι ℂ →*
    Matrix (Fin (Fintype.card (Exponent ι N))) (Fin (Fintype.card (Exponent ι N))) ℂ :=
  ((Matrix.reindexAlgEquiv ℂ ℂ (exponentEquiv ι N)).toAlgHom.toMonoidHom.comp (symPow N)).comp
    (Matrix.unitaryGroup ι ℂ).subtype

/-- The entries of a symmetric power in a numbered basis. -/
theorem symRep_apply (N : ℕ) (g : Matrix.unitaryGroup ι ℂ) :
    symRep ι N g = (symPow N (g : Matrix ι ι ℂ)).submatrix (exponentEquiv ι N).symm
      (exponentEquiv ι N).symm := rfl

/-- The symmetric powers in numbered bases are irreducible. -/
theorem matrixIrrep_symRep (i₀ : ι) (N : ℕ) : WittenVolume.MatrixIrrep (symRep ι N) where
  pos := Fintype.card_pos_iff.2 ⟨pureExponent i₀ N⟩
  continuous := ((continuous_symPow N).comp continuous_subtype_val).matrix_submatrix _ _
  irreducible W hW := by
    let e := exponentEquiv ι N
    let L : (Exponent ι N → ℂ) ≃ₗ[ℂ] (Fin (Fintype.card (Exponent ι N)) → ℂ) :=
      LinearEquiv.funCongrLeft ℂ ℂ e.symm
    have hL : ∀ (g : Matrix.unitaryGroup ι ℂ) w, L (symPow N (g : Matrix ι ι ℂ) *ᵥ w) =
        symRep ι N g *ᵥ L w := fun g w => by
      rw [symRep_apply, Matrix.submatrix_mulVec_equiv]
      refine funext fun k => congrFun (congrArg (symPow N (g : Matrix ι ι ℂ)).mulVec ?_) _
      exact funext fun a => congrArg w (e.symm_apply_apply a).symm
    rcases eq_bot_or_eq_top_of_symPow i₀ (W := W.comap (L : (Exponent ι N → ℂ) →ₗ[ℂ] _))
      fun g hg w hw => by
        rw [Submodule.mem_comap, LinearEquiv.coe_coe, hL ⟨g, hg⟩]
        exact hW _ _ hw with h | h
    · refine Or.inl ((Submodule.eq_bot_iff _).2 fun w hw => ?_)
      have h1 : L.symm w ∈ W.comap (L : (Exponent ι N → ℂ) →ₗ[ℂ] _) := by
        rw [Submodule.mem_comap, LinearEquiv.coe_coe, L.apply_symm_apply]
        exact hw
      rw [h, Submodule.mem_bot] at h1
      exact L.symm.injective (h1.trans (map_zero _).symm)
    · refine Or.inr (Submodule.eq_top_iff'.2 fun w => ?_)
      have h1 : L.symm w ∈ W.comap (L : (Exponent ι N → ℂ) →ₗ[ℂ] _) := h ▸ Submodule.mem_top
      rwa [Submodule.mem_comap, LinearEquiv.coe_coe, L.apply_symm_apply] at h1

/-- **Coherent states of the unitary group**: the powers of a variable. -/
def unitaryStates (i₀ : ι) : CoherentStates (Matrix.unitaryGroup ι ℂ) where
  dim N := Fintype.card (Exponent ι N)
  rep N := symRep ι N
  irreducible N := matrixIrrep_symRep i₀ N
  state N := Pi.single (exponentEquiv ι N (pureExponent i₀ N)) 1
  costate N := Pi.single (exponentEquiv ι N (pureExponent i₀ N)) 1
  overlap g := (g : Matrix ι ι ℂ) i₀ i₀
  overlap_one := Matrix.one_apply_eq i₀
  overlap_inv g := by
    rw [← Unitary.star_eq_inv]
    rfl
  norm_overlap_le g := entry_norm_bound_of_unitary g.2 i₀ i₀
  costate_dotProduct N g := by
    rw [single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply, symRep_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, symPow_pureExponent,
      Finset.prod_eq_single i₀]
    · simp [pureExponent]
    · intro i _ hi
      simp [pureExponent, Ne.symm hi]
    · simp
  growth := 2 ^ Fintype.card ι
  dim_le N := by exact_mod_cast card_exponent_le i₀ N

end KTheory.CompactThom

end

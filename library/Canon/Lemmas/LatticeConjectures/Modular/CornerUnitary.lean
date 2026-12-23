import Canon.Lemmas.LatticeConjectures.Modular.CornerFlip
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The coupling of a corner is unitary

The rows of the coupling of a corner are orthonormal, so there are no more junctions in the bottom
sheet than in the top one; the weighted counts of both are the product of the dimensions, so there
are as many, and the columns are orthonormal too.

## Main results

* `LatticeConjectures.Modular.card_step_dual`: as many junctions in both sheets.
* `LatticeConjectures.Modular.sum_junctionCoupling_mul_star_left`: orthonormal columns.
* `LatticeConjectures.Modular.junctionCoupling_eq_zero`: only dual gaps couple.
-/

open CategoryTheory MonoidalCategory FusionTheory
open scoped Matrix

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

/-- The couplings at a fold as a matrix. -/
noncomputable def foldMatrix (p q : M × Bool) (g k : M) :
    Matrix (Step T p (T.dual g) (T.dual k)) (Step T q g k) ℂ :=
  fun φb φt => junctionCoupling B ⟨p, T.dual g, T.dual k, φb⟩ ⟨q, g, k, φt⟩

/-- The rows of the matrix of a fold are orthonormal. -/
theorem foldMatrix_mul_conjTranspose {p q : M × Bool} (e : q = opposite p) (g k : M) :
    foldMatrix B p q g k * (foldMatrix B p q g k)ᴴ = 1 := by
  ext φb φb'
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact sum_junctionCoupling_mul_star B e g k φb φb'

include B in
/-- There are as many junctions with dual gaps in the bottom sheet as in the top one. -/
theorem card_step_dual {p q : M × Bool} (e : q = opposite p) (g k : M) :
    Fintype.card (Step T p (T.dual g) (T.dual k)) = Fintype.card (Step T q g k) := by
  have hle : ∀ g', Fintype.card (Step T p (T.dual g') (T.dual k)) ≤
      Fintype.card (Step T q g' k) := fun g' => by
    have h := Matrix.rank_mul_le_left (foldMatrix B p q g' k) (foldMatrix B p q g' k)ᴴ
    rw [foldMatrix_mul_conjTranspose B e, Matrix.rank_one] at h
    exact h.trans (Matrix.rank_le_card_width _)
  have h₁ := sum_card_step_mul_qdim (T := T) p (T.dual k)
  have h₂ := sum_card_step_mul_qdim (T := T) q k
  rw [← Equiv.sum_comp (Function.Involutive.toPerm T.dual T.dual_dual)] at h₁
  have h₁' : ∑ g', (Fintype.card (Step T p (T.dual g') (T.dual k)) : ℝ) * T.qdim g' =
      T.qdim p.1 * T.qdim k := by
    apply Complex.ofReal_injective
    push_cast
    rw [qdim_dual] at h₁
    refine Eq.trans (Finset.sum_congr rfl fun g' _ => ?_) h₁
    change _ = (Fintype.card (Step T p (T.dual g') (T.dual k)) : ℂ) * T.qdim (T.dual g')
    rw [qdim_dual]
  have h₂' : ∑ g', (Fintype.card (Step T q g' k) : ℝ) * T.qdim g' =
      T.qdim p.1 * T.qdim k := by
    apply Complex.ofReal_injective
    push_cast
    rw [h₂, e]
  have hzero : ∑ g', ((Fintype.card (Step T q g' k) : ℝ) -
      Fintype.card (Step T p (T.dual g') (T.dual k))) * T.qdim g' = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, h₁', h₂', sub_self]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun g' _ => mul_nonneg
    (sub_nonneg.2 (Nat.cast_le.2 (hle g'))) (T.qdim_pos g').le).1 hzero g (Finset.mem_univ _)
  have := sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right (T.qdim_pos g).ne')
  exact_mod_cast this.symm

/-- **The folds of a junction of the top sheet form orthonormal columns.** -/
theorem sum_junctionCoupling_mul_star_left {p q : M × Bool} (e : q = opposite p) (g k : M)
    (φt φt' : Step T q g k) :
    ∑ φb : Step T p (T.dual g) (T.dual k),
      junctionCoupling B ⟨p, T.dual g, T.dual k, φb⟩ ⟨q, g, k, φt⟩ *
        star (junctionCoupling B ⟨p, T.dual g, T.dual k, φb⟩ ⟨q, g, k, φt'⟩) =
      if φt = φt' then 1 else 0 := by
  have h : (foldMatrix B p q g k)ᴴ * foldMatrix B p q g k = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (card_step_dual B e g k))).1
      (foldMatrix_mul_conjTranspose B e g k)
  have h' := congrFun (congrFun h φt') φt
  rw [Matrix.mul_apply, Matrix.one_apply] at h'
  refine Eq.trans (Finset.sum_congr rfl fun φb _ => mul_comm _ _) (h'.trans ?_)
  exact if_congr eq_comm rfl rfl

/-- A coupling vanishes unless the gaps on both sides are dual. -/
theorem junctionCoupling_eq_zero : ∀ Jb Jt : Junction T,
    ¬(Jb.2.1 = T.dual Jt.2.1 ∧ Jb.2.2.1 = T.dual Jt.2.2.1) → junctionCoupling B Jb Jt = 0
  | ⟨p, g', k', φb⟩, ⟨q, g, k, φt⟩, h => by
    by_cases e : q = opposite p
    · rw [junctionCoupling_mk B e]
      rcases not_and_or.1 h with h | h
      · rw [cornerCoupling_of_ne B e h, mul_zero]
      · rw [cornerCoupling_of_ne_right B e h, mul_zero]
    · exact dif_neg e

end LatticeConjectures.Modular

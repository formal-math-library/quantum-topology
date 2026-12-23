import Canon.MatrixFactorization.Equivariant.Linear

/-!
# The total differential of an equivariant factorization

The Chevalley–Eilenberg differential written with generators and contractions, and the parity of the
total differential.
-/

noncomputable section

open MatrixFactorization BorelSpace

namespace FurtherNotions.DerivedInvariants

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

/-- The Chevalley–Eilenberg differential: each root acts on the coefficients, and the bracket of
`E_{ij}` and `E_{jl}` is `E_{il}`. -/
theorem ce_eq_sum {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G n ℓ) W) (m : Finset (Root n ℓ) → S.Point → W) :
    S.ce ρ m = ∑ a : Root n ℓ, (Forms.ext a (S.lieForm ρ a m) +
      ∑ j : {j : Fin n // a.row < j ∧ j < a.col}, Forms.ext ⟨a.copy, j, a.col, j.2.2⟩
        (Forms.ext ⟨a.copy, a.row, j, j.2.1⟩ (Forms.int a m))) := by
  rw [ce, ceOn, Finset.filter_true_of_mem fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sub_eq_add_neg, bracketForm, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => (Forms.ext_ext _ _ _).symm)

/-- The total differential is odd. -/
theorem totalSign_total {F : S.Point → ℂ} {graded : Bool} (Q : MixedFactorization S F graded)
    {m : Finset (Root n ℓ) → S.Point → Q.carrier} (hm : m ∈ S.cochains Q.carrier) :
    Forms.totalSign Q.sign (Q.total m) = -Q.total (Forms.totalSign Q.sign m) := by
  rw [EquivariantFactorization.total, totalOp, totalOp, Forms.totalSign_add, ce,
    totalSign_ceOn Q.rational Q.sign_rep hm,
    totalSign_act Q.sign_sign Q.isTorusHomogeneous.2.1]
  simp [ce, neg_add_rev, add_comm]

end FurtherNotions.DerivedInvariants

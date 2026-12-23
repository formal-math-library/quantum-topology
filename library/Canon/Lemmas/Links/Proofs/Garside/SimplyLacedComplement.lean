import Canon.Lemmas.Garside.ArtinCube
import Canon.Published3.Braid.WordComplement

/-!
# The complement of a simply laced Artin presentation

A Coxeter matrix is simply laced when its entries are at most `3`. Then two different letters either
commute or satisfy the braid relation `a b a = b a b`, and Artin's presentation is given by a
symmetric relation `adj`, the pairs with entry `3`. The function `Garside.slCompl` takes this
relation, `Published3.artinComplement` a Coxeter matrix. Among the matrices with finite entries, the
first is the second for the simply laced ones, and for no others.

## Main definitions

* `Published.Links.SimplyLacedComplement.matrix`: the Coxeter matrix of a symmetric relation.

## Main results

* `Published.Links.SimplyLacedComplement.slCompl_eq`: the complement of a symmetric relation is that
  of its Coxeter matrix.
* `Published.Links.SimplyLacedComplement.exists_slCompl_eq_iff`: the matrices for which the two
  functions agree are the simply laced ones.
-/

namespace Published.Links.SimplyLacedComplement

variable {S : Type*} [DecidableEq S]

/-- The simply laced Coxeter matrix of a symmetric relation: its entries are `1` on the diagonal,
`3` for related letters and `2` for the others. -/
def matrix (adj : S → S → Prop) [DecidableRel adj] (hadj : ∀ a b, adj a b → adj b a) :
    CoxeterMatrix S where
  M := Matrix.of fun a b => if a = b then 1 else if adj a b then 3 else 2
  isSymm := Matrix.IsSymm.ext fun a b => by
    simp only [Matrix.of_apply, eq_comm (a := a), (⟨hadj a b, hadj b a⟩ : adj a b ↔ adj b a)]
  diagonal a := by simp
  off_diagonal a b h := by
    simp only [Matrix.of_apply, if_neg h]
    split_ifs <;> decide

/-- The entries of the Coxeter matrix of a symmetric relation. -/
theorem matrix_apply (adj : S → S → Prop) [DecidableRel adj] (hadj : ∀ a b, adj a b → adj b a)
    (a b : S) : matrix adj hadj a b = if a = b then 1 else if adj a b then 3 else 2 :=
  rfl

/-- **The two complements agree for simply laced presentations**: for every symmetric relation, the
word `Garside.slCompl` of two letters is the word that `Published3.artinComplement` gives for the
Coxeter matrix of the relation. -/
theorem slCompl_eq (adj : S → S → Prop) [DecidableRel adj] (hadj : ∀ a b, adj a b → adj b a)
    (a b : S) : Garside.slCompl adj a b =
      ((Published3.artinComplement (matrix adj hadj)).word a b).toList := by
  change _ = CoxeterMatrix.alternatingWordFrom b a (matrix adj hadj a b - 1)
  rw [matrix_apply, Garside.slCompl]
  split_ifs <;> rfl

omit [DecidableEq S] in
/-- The length of an alternating word. -/
theorem length_alternatingWordFrom (a b : S) (m : ℕ) :
    (CoxeterMatrix.alternatingWordFrom a b m).length = m := by
  induction m generalizing a b with
  | zero => rfl
  | succ m ih => exact congrArg (· + 1) (ih b a)

/-- **The complement of a Coxeter matrix is of the simply laced form exactly for simply laced
matrices**: if the entries of `M` are finite, the words of `Published3.artinComplement M` are the
words `Garside.slCompl` of some relation on the letters if and only if no entry of `M` is larger than
`3`. -/
theorem exists_slCompl_eq_iff (M : CoxeterMatrix S) (hM : ∀ a b, M a b ≠ 0) :
    (∃ (adj : S → S → Prop) (_ : DecidableRel adj), ∀ a b, Garside.slCompl adj a b =
      ((Published3.artinComplement M).word a b).toList) ↔ ∀ a b, M a b ≤ 3 := by
  have hw (a b : S) : ((Published3.artinComplement M).word a b).toList =
      CoxeterMatrix.alternatingWordFrom b a (M a b - 1) := rfl
  simp only [hw]
  constructor
  · rintro ⟨adj, _, h⟩ a b
    have h' := congrArg List.length (h a b)
    rw [length_alternatingWordFrom, Garside.slCompl] at h'
    split_ifs at h' <;> simp at h' <;> omega
  · intro h
    refine ⟨fun a b => M a b = 3, fun _ _ => inferInstance, fun a b => ?_⟩
    rw [Garside.slCompl]
    obtain rfl | hab := eq_or_ne a b
    · simp [CoxeterMatrix.alternatingWordFrom]
    have h₁ := M.off_diagonal a b hab
    obtain h₃ | h₂ : M a b = 3 ∨ M a b = 2 := by
      have := h a b
      have := hM a b
      omega
    · simp [hab, h₃, CoxeterMatrix.alternatingWordFrom]
    · simp [hab, h₂, CoxeterMatrix.alternatingWordFrom]

end Published.Links.SimplyLacedComplement

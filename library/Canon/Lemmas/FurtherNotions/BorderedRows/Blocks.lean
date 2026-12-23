/-
Maps between sums of two sets of generators in four blocks.
-/
import Canon.Lemmas.FurtherNotions.BorderedRows.Basic

/-!
# Maps in blocks

A linear map between the spans of two sums of sets of generators consists of four maps.  Products
are computed as for matrices in blocks.

## Main definitions and results

* `FurtherNotions.rowBlocks a b c d`: the map with four given blocks.
* `FurtherNotions.rowBlocks_rowMul`: the product of maps in blocks.
* `FurtherNotions.exists_eq_rowBlocks`: every map consists of four blocks.
-/

namespace FurtherNotions

variable {R : Type*} [CommSemiring R] {G₁ G₂ G₁' G₂' G₁'' G₂'' : Type*}

/-- The map with four given blocks. -/
noncomputable def rowBlocks (a : G₁ → G₁' →₀ R) (b : G₁ → G₂' →₀ R) (c : G₂ → G₁' →₀ R)
    (d : G₂ → G₂' →₀ R) : G₁ ⊕ G₂ → G₁' ⊕ G₂' →₀ R :=
  Sum.elim (fun x => (a x).sumElim (b x)) fun x => (c x).sumElim (d x)

/-- Every map between sums consists of four blocks. -/
theorem exists_eq_rowBlocks (f : G₁ ⊕ G₂ → G₁' ⊕ G₂' →₀ R) :
    ∃ a b c d, f = rowBlocks a b c d := by
  refine ⟨fun x => (f (.inl x)).comapDomain Sum.inl Sum.inl_injective.injOn,
    fun x => (f (.inl x)).comapDomain Sum.inr Sum.inr_injective.injOn,
    fun x => (f (.inr x)).comapDomain Sum.inl Sum.inl_injective.injOn,
    fun x => (f (.inr x)).comapDomain Sum.inr Sum.inr_injective.injOn, funext fun x => ?_⟩
  cases x <;> exact (Finsupp.comapDomain_sumElim_comapDomain _).symm

/-- The blocks are determined by the map. -/
theorem rowBlocks_inj {a a' : G₁ → G₁' →₀ R} {b b' : G₁ → G₂' →₀ R} {c c' : G₂ → G₁' →₀ R}
    {d d' : G₂ → G₂' →₀ R} :
    rowBlocks a b c d = rowBlocks a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  refine ⟨fun h => ⟨?_, ?_, ?_, ?_⟩, by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩ <;> ext x y
  exacts [DFunLike.congr_fun (congrFun h (.inl x)) (.inl y),
    DFunLike.congr_fun (congrFun h (.inl x)) (.inr y),
    DFunLike.congr_fun (congrFun h (.inr x)) (.inl y),
    DFunLike.congr_fun (congrFun h (.inr x)) (.inr y)]

/-- Zero in blocks. -/
theorem rowBlocks_zero :
    rowBlocks 0 0 0 0 = (0 : G₁ ⊕ G₂ → G₁' ⊕ G₂' →₀ R) := by
  ext (x | x) (y | y) <;> rfl

/-- The identity in blocks. -/
theorem rowBlocks_one : rowBlocks rowOne 0 0 rowOne = (rowOne : G₁ ⊕ G₂ → G₁ ⊕ G₂ →₀ R) := by
  classical
  ext (x | x) (y | y) <;> simp [rowBlocks, rowOne_apply, Finsupp.sumElim_apply]

/-- The sum in blocks. -/
theorem rowBlocks_add (a a' : G₁ → G₁' →₀ R) (b b' : G₁ → G₂' →₀ R) (c c' : G₂ → G₁' →₀ R)
    (d d' : G₂ → G₂' →₀ R) :
    rowBlocks a b c d + rowBlocks a' b' c' d' =
      rowBlocks (a + a') (b + b') (c + c') (d + d') := by
  ext (x | x) (y | y) <;> rfl

/-- The product of maps in blocks. -/
theorem rowBlocks_rowMul (a : G₁ → G₁' →₀ R) (b : G₁ → G₂' →₀ R) (c : G₂ → G₁' →₀ R)
    (d : G₂ → G₂' →₀ R) (a' : G₁' → G₁'' →₀ R) (b' : G₁' → G₂'' →₀ R) (c' : G₂' → G₁'' →₀ R)
    (d' : G₂' → G₂'' →₀ R) :
    rowMul (rowBlocks a b c d) (rowBlocks a' b' c' d') =
      rowBlocks (rowMul a a' + rowMul b c') (rowMul a b' + rowMul b d')
        (rowMul c a' + rowMul d c') (rowMul c b' + rowMul d d') := by
  ext (x | x) (z | z) <;>
    simp only [rowBlocks, Sum.elim_inl, Sum.elim_inr, rowMul_apply, Finsupp.sum_sumElim,
      Finsupp.sumElim_apply, Pi.add_apply, Finsupp.add_apply, Function.comp_def]

end FurtherNotions

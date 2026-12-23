import Canon.CategoryTheory.Monoidal.Fusion.SixJSymbol
import Canon.Other.Proofs.Lemmas.Category.FusionBases.Basic

/-!
# 6j-symbols of fusion bases and the recoupling maps

The morphisms from a simple object `w` to `(x ⊗ y) ⊗ z` are described in two ways, through the
summands of `x ⊗ y` and through those of `y ⊗ z`; officially these are the two recoupling maps
`recouplingLeft` and `recouplingRight`.  In a multiplicity-free category with chosen inclusions of
the summands, the proofs use the entries of the associator (`Canon.FusionBases.symbol`).

## Main results

* `recouplingLeft_leftVector`: the symbols are the coefficients that express the left recoupling
  vectors of the inclusions through the right ones.
* `eq_symbol_of_recoupling`: they are the only such coefficients.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Published2.Links.FusionSymbols

variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]
variable {L : Type*} {fusion : L → L → Finset L} {unit : L} (B : Canon.FusionBases k C fusion unit)
  (x y z w : L)

open scoped Classical in
/-- The pair of the inclusions of `w` in `p ⊗ z` and of `p` in `x ⊗ y`, as an element of the domain
of the left recoupling map. -/
noncomputable def leftVector (p : L) : DirectSum L fun n =>
    (B.obj w ⟶ B.obj n ⊗ B.obj z) ⊗[k] (B.obj n ⟶ B.obj x ⊗ B.obj y) :=
  DirectSum.lof k L (fun n => (B.obj w ⟶ B.obj n ⊗ B.obj z) ⊗[k] (B.obj n ⟶ B.obj x ⊗ B.obj y)) p
    (B.incl p z w ⊗ₜ B.incl x y p)

open scoped Classical in
/-- The pair of the inclusions of `w` in `x ⊗ q` and of `q` in `y ⊗ z`, as an element of the domain
of the right recoupling map. -/
noncomputable def rightVector (q : L) : DirectSum L fun n =>
    (B.obj w ⟶ B.obj x ⊗ B.obj n) ⊗[k] (B.obj n ⟶ B.obj y ⊗ B.obj z) :=
  DirectSum.lof k L (fun n => (B.obj w ⟶ B.obj x ⊗ B.obj n) ⊗[k] (B.obj n ⟶ B.obj y ⊗ B.obj z)) q
    (B.incl x q w ⊗ₜ B.incl y z q)

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The left recoupling map sends the pair of inclusions through `p` to the inclusion of `w` in
`(x ⊗ y) ⊗ z` through `p`. -/
theorem recouplingLeft_apply (p : L) :
    recouplingLeft k B.obj x y z w (leftVector B x y z w p) = B.inclLeft x y z w p := by
  classical
  rw [leftVector, recouplingLeft, DirectSum.toModule_lof]
  rfl

/-- The right recoupling map sends the pair of inclusions through `q` to the inclusion of `w` in
`x ⊗ (y ⊗ z)` through `q`, followed by the inverse of the associator. -/
theorem recouplingRight_apply (q : L) :
    recouplingRight k B.obj x y z w (rightVector B x y z w q) =
      B.inclRight x y z w q ≫ (α_ _ _ _).inv := by
  classical
  rw [rightVector, recouplingRight, DirectSum.toModule_lof]
  exact (Category.assoc _ _ _).symm

/-- The 6j-symbols of fusion bases are the coefficients that express the official left recoupling
vector of the inclusions through `p` by the right recoupling vectors of the inclusions. -/
theorem recouplingLeft_leftVector (p : L) :
    recouplingLeft k B.obj x y z w (leftVector B x y z w p) =
      ∑ q ∈ fusion y z,
        B.symbol x y z w p q • recouplingRight k B.obj x y z w (rightVector B x y z w q) := by
  rw [recouplingLeft_apply, ← cancel_mono (α_ (B.obj x) (B.obj y) (B.obj z)).hom,
    B.inclLeft_associator, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [recouplingRight_apply, Linear.smul_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- No other scalars relate the two recoupling maps on the inclusions, at the summands `q` of
`y ⊗ z` for which `w` is a summand of `x ⊗ q`. -/
theorem eq_symbol_of_recoupling (p : L) (s : L → k)
    (h : recouplingLeft k B.obj x y z w (leftVector B x y z w p) =
      ∑ q ∈ fusion y z, s q • recouplingRight k B.obj x y z w (rightVector B x y z w q))
    {q : L} (hq : q ∈ fusion y z) (hw : w ∈ fusion x q) : s q = B.symbol x y z w p q := by
  refine B.isSplittingFamily.eq_of_smul_id_eq (i := w) ?_
  rw [← B.inclLeft_projRight hq hw, ← recouplingLeft_apply, h, Preadditive.sum_comp,
    Finset.sum_eq_single q]
  · rw [recouplingRight_apply, Linear.smul_comp, Category.assoc, Iso.inv_hom_id_assoc,
      B.inclRight_projRight hq hw]
  · intro q' _ hne
    rw [recouplingRight_apply, Linear.smul_comp, Category.assoc, Iso.inv_hom_id_assoc,
      B.inclRight_projRight_of_ne x y z w hne, smul_zero]
  · exact fun hq' => absurd hq hq'

end Published2.Links.FusionSymbols

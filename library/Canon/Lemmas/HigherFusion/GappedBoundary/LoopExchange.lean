/-
The exchange of two rows of double loops.
-/
import Canon.HigherFusion.GappedBoundary.LoopCategory

/-!
# The exchange of two rows

If two rows of double loops can be composed in either order, with isomorphic composites, they are
exchanged at every edge along the object. A row whose first cell is a unit and one whose second cell
is a unit have an interchange: their exchange that at these cells is the exchange with a unit.

* `HigherFusion.unitExchange`: the exchange with a unit.
* `HigherFusion.EndComparisons.exchange`: the exchange of two rows.
* `HigherFusion.EndComparisons.IsInterchange`: the exchange of a row `(1, a)` and a row `(b, 1)`.
-/

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
open SimplexCategory (δ σ)

noncomputable section

namespace HigherFusion

variable {B : Type w} [Category.{v} B] [MonoidalCategory B]

section Units

variable {a : B}

/-- An object isomorphic to the unit is exchanged with any other by the unitors. -/
def unitExchange (u : a ≅ 𝟙_ B) (b : B) : a ⊗ b ≅ b ⊗ a :=
  whiskerRightIso u b ≪≫ λ_ b ≪≫ (ρ_ b).symm ≪≫ whiskerLeftIso b u.symm

variable [BraidedCategory B]

/-- The exchange with a unit is the braiding. -/
theorem unitExchange_eq_braiding (u : a ≅ 𝟙_ B) (b : B) : unitExchange u b = β_ a b := by
  ext
  simp only [unitExchange, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom,
    ← cancel_mono (b ◁ u.hom), ← cancel_mono (ρ_ b).hom, Category.assoc, ← whiskerLeft_comp,
    Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
  rw [← BraidedCategory.braiding_naturality_left_assoc, braiding_rightUnitor]

/-- The exchange with a unit is the braiding on the other side too. -/
theorem unitExchange_symm_eq_braiding (u : a ≅ 𝟙_ B) (b : B) : (unitExchange u b).symm = β_ b a := by
  ext
  simp only [unitExchange, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, whiskerRightIso_inv,
    whiskerLeftIso_inv, ← cancel_mono (u.hom ▷ b), ← cancel_mono (λ_ b).hom, Category.assoc,
    ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]
  rw [← BraidedCategory.braiding_naturality_right_assoc, braiding_leftUnitor]

end Units

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}

namespace EndComparisons

variable (c : EndComparisons (X.homSpace x x) (X.idHom x) B)

/-- The exchange of two rows that are composed in one order in the grid `T`, in the other order in
the grid `T'`, and have isomorphic composites. -/
def exchange (q : ⦋1⦌ ⟶ ⦋2⦌) {T T' : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌)}
    (ρ : (gridRow 0).obj T ≅ (gridRow 2).obj T') (σ : (gridRow 2).obj T ≅ (gridRow 0).obj T')
    (θ : (gridRow 1).obj T ≅ (gridRow 1).obj T') :
    (c.rowValue q).obj ((gridRow 0).obj T) ⊗ (c.rowValue q).obj ((gridRow 2).obj T) ≅
      (c.rowValue q).obj ((gridRow 2).obj T) ⊗ (c.rowValue q).obj ((gridRow 0).obj T) :=
  c.rowIso q T ≪≫ (c.rowValue q).mapIso θ ≪≫ (c.rowIso q T').symm ≪≫
    ((c.rowValue q).mapIso σ.symm ⊗ᵢ (c.rowValue q).mapIso ρ.symm)

/-- An isomorphism `s` is the interchange of `a` and `b`: these are the composites along `x` of two
rows `(1, a)` and `(b, 1)`, composing the rows in either order gives one row `(b, a)`, by the
unitors in each column, and along `x` this exchange of the rows is `s`. -/
def IsInterchange {a b : B} (s : a ⊗ b ≅ b ⊗ a) : Prop :=
  ∃ (T T' : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌)) (ρ : (gridRow 0).obj T ≅ (gridRow 2).obj T')
    (σ : (gridRow 2).obj T ≅ (gridRow 0).obj T') (θ : (gridRow 1).obj T ≅ (gridRow 1).obj T')
    (u : (c.rowValue (δ 2)).obj ((gridRow 0).obj T) ≅ 𝟙_ B)
    (v : (c.rowValue (δ 0)).obj ((gridRow 2).obj T) ≅ 𝟙_ B)
    (f : (c.rowValue (δ 1)).obj ((gridRow 0).obj T) ≅ a)
    (g : (c.rowValue (δ 1)).obj ((gridRow 2).obj T) ≅ b),
    c.exchange (δ 2) ρ σ θ = unitExchange u _ ∧
    c.exchange (δ 0) ρ σ θ = (unitExchange v _).symm ∧
    c.exchange (δ 1) ρ σ θ ≪≫ (g ⊗ᵢ f) = (f ⊗ᵢ g) ≪≫ s

end EndComparisons

end HigherFusion

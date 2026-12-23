import Canon.Lemmas.FoamCategories.Webster.Proofs.DrawnTangles

/-!
# Isotopy of diagrams, with the drawing written out

`FoamCat.Webster.Diagram.isotopic_iff_isotopic_ribbonTangle` compares the isotopy of diagrams with
the isotopy of the ribbon tangles that they draw. Here the tangles are given slice by slice in the
statement itself.

## Main results

* `FoamCat.Webster.Diagram.exists_isotopic_iff_isotopic`
-/

universe v u w

open CategoryTheory ComparisonTheorems.RibbonTangleFunctor TangleStacking

namespace FoamCat.Webster.Diagram

variable {P : Type w} {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {obj : P → V}

/-- **Two diagrams are isotopic exactly when they draw isotopic ribbon tangles in space**, for
colours that are different objects. The ribbon tangle `K T` of a diagram `T` has its ends over those
of `T`, seen from the side that the ribbons show. Without slices it consists of vertical ribbons.
Otherwise it begins at the bottom with the crossing, the cup or the cap of the first slice, between
vertical ribbons, and goes on as the ribbon tangle of the rest. -/
theorem exists_isotopic_iff_isotopic (hobj : Function.Injective obj) :
    ∃ K : ∀ {n m : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool}, Diagram r s → RibbonTangle P,
      (∀ {n m : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool} (T T' : Diagram r s),
        T.Isotopic obj T' ↔ (K T).Isotopic (K T')) ∧
      (∀ {n : ℕ} (r : Fin n → P × Bool), K (nil r) = verticalOn (rowList id r)) ∧
      ∀ {n m : ℕ} {s : Fin m → P × Bool},
        (∀ (r : Fin n → P × Bool) (i : Fin (n - 1)) (T : Diagram (r ∘ ⇑(crossingPerm i)⁻¹) s),
          ∃ E, IsCrossing E true (r (KLRAlgebra.hi i)) (r (KLRAlgebra.lo i)) ∧
            BeginsWith ((rowList id r).take (n - 2 - i)) ((rowList id r).drop (n - 2 - i + 2)) E
              (K T) (K (positive r i T))) ∧
        (∀ (r : Fin n → P × Bool) (i : Fin (n - 1)) (T : Diagram r s),
          ∃ E, IsCrossing E false (r (KLRAlgebra.lo i)) (r (KLRAlgebra.hi i)) ∧
            BeginsWith ((rowList id r).take (n - 2 - i)) ((rowList id r).drop (n - 2 - i + 2)) E
              (K T) (K (negative r i T))) ∧
        (∀ (r : Fin (n + 2) → P × Bool) (j : Fin (n + 1)) (h) (T : Diagram r s),
          ∃ E, IsCup E (r j.succ) ∧ BeginsWith ((rowList id r).take (n - j))
            ((rowList id r).drop (n - j + 2)) E (K T) (K (cup r j h T))) ∧
        ∀ (r : Fin (n + 2) → P × Bool) (j : Fin (n + 1)) (h) (T : Diagram (r ∘ gapSkip j) s),
          ∃ E, IsCap E (r j.castSucc) ∧ BeginsWith ((rowList id r).take (n - j))
            ((rowList id r).drop (n - j + 2)) E (K T) (K (cap r j h T)) :=
  ⟨fun T => T.ribbonTangle.1, fun T T' =>
    isotopic_iff_isotopic_ribbonTangle hobj T.ribbonTangle.2 T'.ribbonTangle.2, fun _ => rfl,
    fun _ _ T => (exists_beginsWith_positive T.ribbonTangle.2).choose_spec,
    fun _ _ T => (exists_beginsWith_negative T.ribbonTangle.2).choose_spec,
    fun _ _ h T => (exists_beginsWith_cup h T.ribbonTangle.2).choose_spec,
    fun _ _ _ T => (exists_beginsWith_cap T.ribbonTangle.2).choose_spec⟩

end FoamCat.Webster.Diagram

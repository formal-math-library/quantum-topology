import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Homotopic edges of a quasicategory

Two parallel edges of a quasicategory are homotopic when a 2-simplex exhibits the second as the
composite of the first with an identity.  They are homotopic exactly when they have the same class
in the homotopy category.  So composition is associative up to homotopy.

## Main results

* `InfinityCat.nonempty_compStruct_id_iff`: homotopic edges have the same class.
* `InfinityCat.compStruct_assoc`: composites of three edges.
-/

universe u

open CategoryTheory Simplicial SSet

namespace InfinityCat

variable {X : SSet.{u}} [Quasicategory X] {w x y z : X _⦋0⦌}

/-- Two edges of a quasicategory are homotopic exactly when they have the same class. -/
theorem nonempty_compStruct_id_iff (e e' : Edge x y) :
    Nonempty (Edge.CompStruct e (Edge.id y) e') ↔
      Truncated.HomotopyCategory.homMk e.toTruncated =
        Truncated.HomotopyCategory.homMk e'.toTruncated :=
  (TwoCells.nonempty_compStruct_iff _ _ _).trans (Eq.congr_left
    ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj X) _)).trans
      (Category.comp_id _)))

/-- Composites of three edges of a quasicategory do not depend on the brackets. -/
theorem compStruct_assoc {f : Edge w x} {g : Edge x y} {h : Edge y z} {fg : Edge w y}
    {gh : Edge x z} (hfg : Nonempty (Edge.CompStruct f g fg))
    (hgh : Nonempty (Edge.CompStruct g h gh)) (k : Edge w z) :
    Nonempty (Edge.CompStruct fg h k) ↔ Nonempty (Edge.CompStruct f gh k) := by
  rw [TwoCells.nonempty_compStruct_iff] at hfg hgh ⊢
  rw [TwoCells.nonempty_compStruct_iff, ← hfg, ← hgh, Category.assoc]

end InfinityCat

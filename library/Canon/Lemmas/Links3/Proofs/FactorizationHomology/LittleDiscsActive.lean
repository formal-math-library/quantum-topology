import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.DiscsOver
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ConeSlice
import Canon.Published3.InfinityCat.ActivePart

/-!
# The active part of little discs

In the proofs the active part of the ∞-operad of little discs consists of the simplices whose
rectilinear embeddings send no disc to the base point. It is the official active part, for the map
to the nerve of pointed finite sets that says into which disc each disc goes.

## Main result

* `Published3.Links.LittleDiscsActive.activePart_eq`
-/

open CategoryTheory Opposite Simplicial InfinityCat

namespace Published3.Links.LittleDiscsActive

/-- **The active part of little discs** is the official active part over pointed finite sets. -/
theorem activePart_eq (n : ℕ) :
    Canon.LittleDiscs.activePart n =
      activePart (Canon.LittleDiscs.toGamma n ≫ nerveMap FinPtd.ofSegal) := by
  ext m x
  constructor
  · intro hx i j h a
    let z : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1))) := ⟨⟨i⟩⟩
    let w : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1))) := ⟨⟨j⟩⟩
    let p : (CategoryTheory.nerve (z ⟶ w)).obj (op ⦋0⦌) :=
      ComposableArrows.mk₀ (Canon.CoherentProjection.twoPointPath z w h)
    exact hx z w _ p a
  · intro hx a b L p i
    have h := (Canon.LittleDiscs.projection n).map_app_eq_toNerve_map x (homOfLE
      (Canon.CoherentInclusion.down_le ((p : ComposableArrows _ L.unop.len).obj 0))) p
    exact fun h0 => hx _ _ _ i ((congrArg (fun φ => φ.toFun i) h).symm.trans h0)

end Published3.Links.LittleDiscsActive

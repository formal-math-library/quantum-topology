/-
Odd homology in the point model along chains of moves through planar codes.
-/
import Canon.Lemmas.Diagram.PlanarChain
import Canon.Lemmas.Khovanov.Odd.PointHomology

/-!
# Chaining the steps of the invariance proof

Two oriented codes with the same odd homology for all arrows at under darts and all signs with
the prescribed products compose to such a pair as soon as the middle code has arrows and signs
at all; so the relation passes from single steps to chains of moves through planar codes.
-/

namespace KhovanovOdd

open Diagram

universe u

variable {R : Type u} [CommRing R] {X Y Z : Σ D : PD, D.Orientation}

/-- Every code has arrows at under darts. -/
theorem exists_underArrows (D : PD) : ∃ k : D.Crossing → ZMod 4, ∀ c, D.isOver (c, k c) = false :=
  ⟨fun c => if D.isOver (c, 0) then 1 else 0, fun c => by
    have h : D.isOver (c, 1) = !D.isOver (c, 0) := by simpa using D.isOver_rot c 0
    cases h0 : D.isOver (c, 0) <;> simp [h, h0]⟩

/-- Having the same homology for all choices is transitive through a code that has some choice. -/
theorem SamePointHomology.trans
    (hsign : ∀ k : Y.1.Crossing → ZMod 4, (∀ c, Y.1.isOver (c, k c) = false) →
      ∃ ty ε, IsPointSign Y.1 k ty ε)
    (h : SamePointHomology R X Y) (h' : SamePointHomology R Y Z) : SamePointHomology R X Z := by
  intro kX tX εX hX kZ tZ εZ hZ uX uZ i j
  obtain ⟨k, hk⟩ := exists_underArrows Y.1
  obtain ⟨ty, ε, hε⟩ := hsign k hk
  obtain ⟨e⟩ := h kX tX εX hX k ty ε hε uX hk i j
  obtain ⟨e'⟩ := h' k ty ε hε kZ tZ εZ hZ hk uZ i j
  exact ⟨e.trans e'⟩

/-- **Invariance along a chain**, from independence of the choices and from single steps. -/
theorem samePointHomology_of_planarChain
    (hsign : ∀ (D : PD) (k : D.Crossing → ZMod 4), (∀ c, D.isOver (c, k c) = false) →
      ∃ ty ε, IsPointSign D k ty ε)
    (hrefl : ∀ X : Σ D : PD, D.Orientation, SamePointHomology R X X)
    (hstep : ∀ X Y : Σ D : PD, D.Orientation, PD.IsPlanarStep X Y → SamePointHomology R X Y)
    (h : PD.PlanarChain X Y) : SamePointHomology R X Y := by
  induction h with
  | refl => exact hrefl X
  | tail _ hs ih => exact ih.trans (hsign _) (hstep _ _ hs)

end KhovanovOdd

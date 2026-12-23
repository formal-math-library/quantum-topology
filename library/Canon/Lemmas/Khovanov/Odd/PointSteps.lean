/-
Odd homology along one relabelling or one oriented Reidemeister move.
-/
import Canon.Lemmas.Diagram.PlanarChain
import Canon.Lemmas.Khovanov.Odd.PointAssembly
import Canon.Lemmas.Khovanov.Odd.PointRelabel
import Canon.Lemmas.Khovanov.Odd.PointSignExists
import Canon.Lemmas.Khovanov.Odd.PointTriangle

/-!
# The steps of a chain of codes

Every step of a chain of relabellings and oriented moves relates the two codes in the sense of
`KhovanovOdd.IsPointRelated`, given that the choices of arrows and signs on one code do not
matter.
-/

namespace KhovanovOdd

open Diagram

universe u

variable {R : Type u} [CommRing R] {X Y : Σ D : PD, D.Orientation}

/-- An oriented move relates the two codes. -/
theorem isPointRelated_of_isOrientedMove
    (hrefl : ∀ A : Σ D : PD, D.Orientation, SamePointHomology R A A)
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} (h : PD.IsOrientedMove τ X Y) :
    IsPointRelated R Y X := by
  obtain ⟨k, hk⟩ := exists_underArrows Y.1
  obtain ⟨ε, hε⟩ := exists_isPointSign Y.1 k hk false
  rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩
  · exact isPointRelated_of_orientedCurl R h hε hk
  · exact isPointRelated_of_orientedBigon R h hε hk
  · exact (isPointRelated_triangle
      (fun D k hk => ⟨false, exists_isPointSign D k hk false⟩) hrefl h).symm

/-- **A step of a chain relates the two codes.** -/
theorem isPointRelated_of_isPlanarStep
    (hrefl : ∀ A : Σ D : PD, D.Orientation, SamePointHomology R A A)
    (h : PD.IsPlanarStep X Y) : IsPointRelated R X Y := by
  obtain ⟨-, -, hiso | ⟨τ, hm | hm⟩⟩ := h
  · obtain ⟨k, hk⟩ := exists_underArrows Y.1
    obtain ⟨ε, hε⟩ := exists_isPointSign Y.1 k hk false
    exact (isPointRelated_of_isoCarrying R hiso hε hk).symm
  · exact (isPointRelated_of_isOrientedMove hrefl hm).symm
  · exact isPointRelated_of_isOrientedMove hrefl hm

end KhovanovOdd

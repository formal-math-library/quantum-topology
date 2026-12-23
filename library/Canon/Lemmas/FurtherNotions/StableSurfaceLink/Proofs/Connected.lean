/-
Links which do not split: disconnected surfaces give nothing new.
-/
import Canon.Export.Knot.KuperbergIrreducible.Proofs
import Canon.Lemmas.FurtherNotions.StableSurfaceLink.Basic

/-!
# Links whose irreducible representative has a connected surface

A link comes down to an irreducible one by isotopies and destabilisations.  If the surface at the
end is connected, so are all surfaces on the way, and the irreducible link is unique up to an
oriented diffeomorphism by Kuperberg's theorem.  So for such links the relation which allows
disconnected surfaces is the one in which every surface is connected.

* `connectedStablyDiffeomorphic_of_descent`: a descent to a connected surface passes through
  connected surfaces.
* `connectedStablyDiffeomorphic_iff`: the two relations agree on these links.
-/

open scoped Manifold ContDiff
open Virtual

namespace FurtherNotions.StableSurfaceLink

variable {P Q R : SurfaceLink}

/-- A descent is a chain of moves. -/
theorem orientedStablyDiffeomorphic_of_descent
    (h : Relation.ReflTransGen (fun A B : SurfaceLink =>
      A.IsIsotopic B ∨ A.IsVerticalDestabilisation B) P Q) : P.OrientedStablyDiffeomorphic Q := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact .trans _ _ _ ih (.rel _ _ (hs.imp_right Or.inr))

/-- A descent to a connected surface passes through connected surfaces. -/
theorem connectedStablyDiffeomorphic_of_descent
    (h : Relation.ReflTransGen (fun A B : SurfaceLink =>
      A.IsIsotopic B ∨ A.IsVerticalDestabilisation B) P Q) [ConnectedSpace Q.S] :
    ConnectedSpace P.S ∧ ConnectedStablyDiffeomorphic P Q := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨inferInstance, .refl _⟩
  | @head A B hs _ ih =>
    obtain ⟨hB, ih⟩ := ih
    have hA : ConnectedSpace A.S := by
      rcases hs with ⟨L, h₁, h₂, -, rfl⟩ | hs
      · exact hB
      · exact connectedSpace_of_isVerticalDestabilisation hs
    exact ⟨hA, .trans _ _ _ (.rel _ _ ⟨hA, hB, hs.imp_right Or.inr⟩) ih⟩

/-- **Links which do not split.** If a link is stably diffeomorphic to an irreducible link in a
connected thickened surface, then every link stably diffeomorphic to it is so through connected
surfaces. -/
theorem connectedStablyDiffeomorphic_iff [ConnectedSpace R.S] (hR : R.IsIrreducible)
    (hPR : P.OrientedStablyDiffeomorphic R) :
    ConnectedStablyDiffeomorphic P Q ↔ P.OrientedStablyDiffeomorphic Q := by
  refine ⟨fun h => h.orientedStablyDiffeomorphic, fun h => ?_⟩
  have key : ∀ A : SurfaceLink, A.OrientedStablyDiffeomorphic R →
      ConnectedStablyDiffeomorphic A R := by
    intro A hA
    obtain ⟨A', hA', hd⟩ := Export.SurfacePair.exists_orientedDescent A
    have hΦ : A'.IsOrientedDiffeomorphic R :=
      Export.kuperberg_irreducible_representative_proved.2.2 A' R hA' hR
        (.trans _ _ _ (.symm _ _ (orientedStablyDiffeomorphic_of_descent hd)) hA)
    have : ConnectedSpace A'.S := connectedSpace_of_isOrientedDiffeomorphic hΦ
    exact .trans _ _ _ (connectedStablyDiffeomorphic_of_descent hd).2
      (.rel _ _ ⟨this, inferInstance, Or.inr (Or.inl hΦ)⟩)
  exact .trans _ _ _ (key P hPR) (.symm _ _ (key Q (.trans _ _ _ (.symm _ _ h) hPR)))

end FurtherNotions.StableSurfaceLink

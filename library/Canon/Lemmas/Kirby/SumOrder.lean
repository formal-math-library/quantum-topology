/-
Boundary connected sum of cobordisms is not commutative on morphisms.
-/
import Canon.Kirby.CobordismCategory
import Canon.Lemmas.Kirby.HandleColouringFunctor
import Canon.Lemmas.Kirby.LinkingColouring
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The order of summands in a boundary connected sum

The ribbon morphism of a punctured torus put to the right of an identity differs from the one put
to the left: linking colourings modulo two see which of the two pairs of ends carries the curl.

## Main results

* `Kirby.not_boundaryRel_whiskerLeft_whiskerRight`.
-/

namespace Kirby

open CategoryTheory MonoidalCategory KirbyDiagram KirbyTangleCat HandlebodyCat

/-- Front boundary equivalent morphisms relate the same pairs under linking colourings. -/
theorem pairColours_iff_of_boundaryRel {G : Type*} [Group G] {X Y : HandlebodyCat} {f g : X ⟶ Y}
    (h : boundaryRel f g) (p q : List (G × G)) :
    pairColours f p q ↔ pairColours g p q := by
  obtain ⟨F, hF⟩ := homMk_surjective (tangle f)
  obtain ⟨K, hK⟩ := homMk_surjective (tangle g)
  simp only [boundaryRel, ← hF, ← hK] at h
  have hc : ∀ A B, colours (G := G) F A B ↔ colours K A B := FrontBoundaryEquiv.colours_iff h
  refine exists_congr fun A => exists_congr fun B => ?_
  rw [← hF, ← hK]
  exact and_congr Iff.rfl (and_congr Iff.rfl (hc A B))

/-- A ribbon morphism on the right of an identity and one on the left are not front boundary
equivalent. -/
theorem not_boundaryRel_whiskerLeft_whiskerRight :
    ¬ boundaryRel (one ◁ ribbonHandle) (ribbonHandle ▷ one) := by
  intro hr
  let o : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hl : pairColours (one ◁ ribbonHandle) [(o, 1), (1, 1)] [(o, 1), (1, 1)] :=
    (pairColours_tensor (𝟙 one) ribbonHandle _ _).2 ⟨[(o, 1)], [(1, 1)], [(o, 1)], [(1, 1)], rfl,
      rfl, (pairColours_id 1 _ _).2 ⟨rfl, rfl⟩, (ribbonHandle_pairs _ _).2 ⟨rfl, by simp⟩⟩
  obtain ⟨p₁, p₂, q₁, q₂, e, e', hk, -⟩ :=
    (pairColours_tensor ribbonHandle (𝟙 one) _ _).1 ((pairColours_iff_of_boundaryRel hr _ _).1 hl)
  obtain ⟨l, l'⟩ := pairColours_length hk
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 l
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 l'
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at e e'
  obtain ⟨rfl, -⟩ := e
  obtain ⟨rfl, -⟩ := e'
  have := ((ribbonHandle_pairs _ _).1 hk).2
  simp at this
  exact absurd this (by decide)

end Kirby

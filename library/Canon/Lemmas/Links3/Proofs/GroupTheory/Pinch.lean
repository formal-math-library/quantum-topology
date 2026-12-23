import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Tower
import Canon.Published3.GroupTheory.Pinch

/-!
# Pinches in words with several stable letters

When the associated subgroups are given by homomorphisms into the group, a word has a pinch for the
homomorphisms exactly when it has one for their images.
-/

namespace Published3.Links.Pinch

/-- A word has a pinch for pairs of homomorphisms into the group exactly when it has a pinch for the
images of these homomorphisms. -/
theorem hasPinch_iff {G J : Type*} [Group G] {K : J → Type*} [∀ j, Group (K j)]
    (pos neg : ∀ j, K j →* G) (l : List (J × ℤˣ × G)) :
    NormalSurfaces.Knottedness.HasPinch pos neg l ↔
      HasPinch (fun j => (neg j).range) (fun j => (pos j).range) l := by
  constructor
  · rintro ⟨p, q, j, e, g, h, rfl, hg⟩
    exact ⟨j, e, g, h, ⟨p, q, by simp⟩, hg⟩
  · rintro ⟨j, e, g, h, ⟨p, q, rfl⟩, hg⟩
    exact ⟨p, q, j, e, g, h, by simp, hg⟩

end Published3.Links.Pinch

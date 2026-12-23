import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.CornerSystems
import Canon.Lemmas.Surface.IdealTriangulationCount
import Canon.Lemmas.Surface.PuncturedComplement

/-!
# The triangulations of the sphere with three punctures

An ideal triangulation without self-folded triangles of the sphere minus three points has two
faces, glued along their sides as mirror images, and the three corners of a face are at the three
punctures.

* `GarsideBaxter.DonaldsonThomas.Thrice.exists_mirror`: this shape.
-/

open Surface

namespace GarsideBaxter.DonaldsonThomas.Thrice

/-- An injective map of `Fin 3` to itself is a reflection or a rotation. -/
theorem reflection_or_rotation :
    ∀ l : Fin 3 → Fin 3, Function.Injective l →
      (∀ k, l k = l 0 - k) ∨ ∀ k, l k = l 0 + k := by
  decide

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] {P : Finset M}
  {F E : Type*}

/-- Every marked point is at a corner. -/
theorem cornerPoint_surjective (T : IdealTriangulation ↥((P : Set M)ᶜ) F E)
    (h : Dense ((P : Set M)ᶜ)) : Function.Surjective (cornerPoint T) := by
  have := T.finite_faces
  intro p
  obtain ⟨q, hq⟩ := IdealRealization.exists_cornerLimit_eq P.finite_toSet
    (isOpenEmbedding_toHomeomorph T) (range_toHomeomorph T)
    (by rw [range_toHomeomorph]; exact h) p.2
  exact ⟨q, Subtype.ext hq⟩

/-- **The mirror shape.** The two faces of a triangulation without self-folded triangles of the
sphere with three punctures. -/
theorem exists_mirror (hM : IsOfType M 0 0 0) (hP : P.card = 3)
    (T : IdealTriangulation ↥((P : Set M)ᶜ) F E) (hT : ∀ f, Function.Injective (T.side f))
    (hd : Dense ((P : Set M)ᶜ)) :
    ∃ (f g : F) (c : Fin 3), f ≠ g ∧ (∀ u, u = f ∨ u = g) ∧
      (∀ k, T.IsMate (f, k) (g, c - k)) ∧ Function.Bijective fun k => cornerPoint T (f, k) := by
  have hS : IsOfType ↥((P : Set M)ᶜ) 0 0 3 := by
    simpa [hP] using hM.compl_of_closed P.finite_toSet
  obtain ⟨-, hc, hs⟩ := T.card_data_of_isOfType hS
  have hF : Nat.card F = 2 := by omega
  obtain ⟨f, g, hfg, huniv⟩ := Nat.card_eq_two_iff.1 hF
  have hall : ∀ u, u = f ∨ u = g := fun u => by
    simpa using (Set.eq_univ_iff_forall.1 huniv u)
  have hmate : ∀ k, ∃ l, T.IsMate (f, k) (g, l) := fun k => by
    obtain ⟨h1, h2⟩ := IdealRealization.partner_spec (T.not_isBoundarySide_of_isOfType hS f k)
    generalize IdealRealization.partner T.side f k = q at h1 h2
    obtain ⟨u, l⟩ := q
    rcases hall u with rfl | rfl
    · exact absurd (congrArg (Prod.mk u) (hT u h2)) h1
    · exact ⟨l, h1.symm, h2.symm⟩
  choose l hl using hmate
  have hinj : Function.Injective l := fun a b hab => by
    have := (hl b).symm
    rw [← hab] at this
    exact congrArg Prod.snd ((hl a).symm.unique this)
  have hsurj := cornerPoint_surjective T hd
  have key : ∀ k, cornerPoint T (f, k) = cornerPoint T (g, l k + 1) ∧
      cornerPoint T (f, k + 1) = cornerPoint T (g, l k) := fun k =>
    cornerPoint_eq_of_isMate (hl k)
  have hfsurj : Function.Surjective fun k => cornerPoint T (f, k) := by
    intro p
    obtain ⟨⟨u, k⟩, rfl⟩ := hsurj p
    rcases hall u with rfl | rfl
    · exact ⟨k, rfl⟩
    · obtain ⟨j, hj⟩ := Finite.surjective_of_injective hinj k
      exact ⟨j + 1, by rw [← hj]; exact (key j).2⟩
  refine ⟨f, g, l 0, hfg, hall, ?_, ?_⟩
  · rcases reflection_or_rotation l hinj with h | h
    · exact fun k => h k ▸ hl k
    exfalso
    have hsame : ∀ k, cornerPoint T (f, k) = cornerPoint T (f, k + 1 + 1) := fun k => by
      rw [(key k).1, (key (k + 1)).2, h (k + 1), h k, add_assoc]
    have hone : ∀ k, cornerPoint T (f, k) = cornerPoint T (f, 0) := fun k => by
      fin_cases k
      · rfl
      · exact (hsame 1).trans rfl
      · exact (hsame 2).trans ((hsame 1).trans rfl)
    have : Subsingleton P := ⟨fun a b => by
      obtain ⟨i, rfl⟩ := hfsurj a
      obtain ⟨j, rfl⟩ := hfsurj b
      exact (hone i).trans (hone j).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.2 this
    rw [Fintype.card_coe] at this
    omega
  · exact (Fintype.bijective_iff_surjective_and_card _).2 ⟨hfsurj, by simp [hP]⟩

end GarsideBaxter.DonaldsonThomas.Thrice

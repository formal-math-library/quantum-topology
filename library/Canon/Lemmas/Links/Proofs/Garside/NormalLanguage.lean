import Canon.Lemmas.Garside.FellowTraveller
import Canon.Published.Garside.NormalLanguage

/-!
# The language of `Δ`-normal forms as a local language

The language `Published.Garside.normalLanguage` of `Δ`-normal forms in a group with a Garside
structure is defined through the left-canonical forms of the elements.  For the proof that the group
is biautomatic the same language is described by its letters, `Garside.Summit.IsNormalLetter`, and
its pairs of neighbouring letters, `Garside.Summit.IsNormalPair`.  The two descriptions agree: these
letters and pairs are the words of length one and two of the language, in every group, and they
determine the language if the group has a Garside structure.

## Main results

* `Published.Links.NormalLanguage.isLetter_iff`: the two sets of letters are equal.
* `Published.Links.NormalLanguage.normalWord_eq`: the two words of a left-canonical form are equal.
* `Published.Links.NormalLanguage.isNormalLetter_iff`, `isNormalPair_iff`: the words of length one
  and two.
* `Published.Links.NormalLanguage.mem_normalLanguage_iff`: the words of any length.
-/

namespace Published.Links.NormalLanguage

open Garside.Summit (Hyp IsLetter IsNormalLetter IsNormalPair isChain_normalWord)
open Published.Garside (letters normalLanguage normalWord)

variable {G : Type*} [Group G] {S : Set G} {Δ : G} {ℓ : G → ℤ}

/-- **The letters agree.**  An element is a letter in the sense of `Garside.Summit.IsLetter` exactly
when it belongs to the set `Published.Garside.letters`. -/
theorem isLetter_iff {a : G} : IsLetter S Δ a ↔ a ∈ letters S Δ := Iff.rfl

/-- **The words agree.**  The expression `Δ ^ u * A₁ * ⋯ * Aₖ` is spelled by the same word
`Garside.Summit.normalWord` and `Published.Garside.normalWord`. -/
theorem normalWord_eq (Δ : G) (u : ℤ) (l : List G) :
    Garside.Summit.normalWord Δ u l = normalWord Δ u l := by
  cases u with
  | ofNat n => exact Garside.Summit.normalWord_natCast Δ n l
  | negSucc n => exact Garside.Summit.normalWord_neg_natCast Δ (n + 1) l

/-- A word belongs to the language of `Δ`-normal forms exactly when it spells
`Δ ^ u * A₁ * ⋯ * Aₖ` for simple elements `Aᵢ` other than `1` and `Δ` whose neighbours form
left-weighted pairs. -/
theorem mem_normalLanguage_iff_exists {w : List G} :
    w ∈ normalLanguage S Δ ↔ ∃ (u : ℤ) (l : List G),
      (∀ A ∈ l, A ∈ Garside.simples S Δ ∧ A ≠ 1 ∧ A ≠ Δ) ∧
        l.IsChain (Garside.IsLeftWeighted S Δ) ∧ w = normalWord Δ u l := by
  refine exists_congr fun u => exists_congr fun l => ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ?_⟩
  refine ⟨⟨h.1, h.2.1, ?_⟩, h.2.2⟩
  rw [h.2.2, ← normalWord_eq, Garside.Summit.prod_normalWord]

/-- In every group the words of the language of `Δ`-normal forms satisfy the conditions
`Garside.Summit.IsNormalLetter` on the letters and `Garside.Summit.IsNormalPair` on pairs of
neighbouring letters. -/
theorem isChain_of_mem_normalLanguage {w : List G} (hw : w ∈ normalLanguage S Δ) :
    w.IsChain (IsNormalPair S Δ) ∧ ∀ a ∈ w, IsNormalLetter S Δ a := by
  obtain ⟨u, l, hl, hc, rfl⟩ := mem_normalLanguage_iff_exists.1 hw
  rw [← normalWord_eq]
  exact isChain_normalWord hl hc

/-- **The normal letters are the words of length one.**  An element satisfies
`Garside.Summit.IsNormalLetter` exactly when the word with this one letter belongs to the language
`Published.Garside.normalLanguage`. -/
theorem isNormalLetter_iff {a : G} : IsNormalLetter S Δ a ↔ [a] ∈ normalLanguage S Δ := by
  refine ⟨?_, fun h => (isChain_of_mem_normalLanguage h).2 a (List.mem_singleton_self a)⟩
  rw [mem_normalLanguage_iff_exists]
  rintro (rfl | rfl | ha)
  · exact ⟨1, [], by simp, .nil, rfl⟩
  · exact ⟨-1, [], by simp, .nil, rfl⟩
  · exact ⟨0, [a], by simpa using ha, .singleton a, rfl⟩

/-- **The normal pairs are the words of length two.**  Two elements satisfy
`Garside.Summit.IsNormalPair` exactly when the word with these two letters belongs to the language
`Published.Garside.normalLanguage`. -/
theorem isNormalPair_iff {a b : G} : IsNormalPair S Δ a b ↔ [a, b] ∈ normalLanguage S Δ := by
  refine ⟨?_, fun h => List.isChain_pair.1 (isChain_of_mem_normalLanguage h).1⟩
  rw [mem_normalLanguage_iff_exists]
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, hb⟩ | ⟨ha, hb, hab⟩)
  · exact ⟨2, [], by simp, .nil, rfl⟩
  · exact ⟨-2, [], by simp, .nil, rfl⟩
  · exact ⟨1, [b], by simpa using hb, .singleton b, rfl⟩
  · exact ⟨-1, [b], by simpa using hb, .singleton b, rfl⟩
  · exact ⟨0, [a, b], by simpa using ⟨ha, hb⟩, List.isChain_pair.2 hab, rfl⟩

/-- **The language of `Δ`-normal forms is the local language.**  In a group with a Garside structure
a word belongs to `Published.Garside.normalLanguage` exactly when its letters satisfy
`Garside.Summit.IsNormalLetter` and its pairs of neighbouring letters satisfy
`Garside.Summit.IsNormalPair`. -/
theorem mem_normalLanguage_iff (h : Hyp S Δ ℓ) {w : List G} :
    w ∈ normalLanguage S Δ ↔
      (∀ a ∈ w, IsNormalLetter S Δ a) ∧ w.IsChain (IsNormalPair S Δ) := by
  refine ⟨fun hw => (isChain_of_mem_normalLanguage hw).symm, fun hw => ?_⟩
  obtain ⟨u, l, hl, hc, rfl⟩ := h.exists_eq_normalWord hw.2 hw.1
  exact mem_normalLanguage_iff_exists.2 ⟨u, l, hl, hc, normalWord_eq Δ u l⟩

end Published.Links.NormalLanguage

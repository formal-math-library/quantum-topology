/-
The degrees of the joint words of buildings.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Kinds
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.WordLetters

/-!
# Degrees of joint words

Let the degree of the chord at infinity of a rigid disc be that of its word, up to a constant.  Then
so it is for the buildings of two rigid levels and their joint words.

## Main definition

* `KnotContact.wordDegree`: the degree of a word.

## Main results

* `KnotContact.DiscKind.Count.Hanging.degree_eq`, `KnotContact.DiscKind.Count.Covered.degree_eq`:
  the degrees of joint words.
-/

open Multiplicative (ofAdd toAdd)

noncomputable section

namespace KnotContact

variable {X Y : Type} {M : Type*} [AddCommGroup M] (deg : Y → M)

/-- The degree of a word: the sum of those of its letters. -/
def wordDegree : ChordWord Y →* Multiplicative M :=
  (FreeMonoid.lift fun y => ofAdd (deg y)).comp Monoid.Coprod.snd

theorem toAdd_wordDegree_substWord {k : ℕ} (β : Fin (k + 1) → Multiplicative (ℤ × ℤ))
    (v : Fin k → ChordWord Y) :
    toAdd (wordDegree deg (substWord β v)) = ∑ i, toAdd (wordDegree deg (v i)) := by
  rw [wordDegree, MonoidHom.comp_apply, snd_substWord, map_list_prod, List.map_ofFn,
    List.prod_ofFn, toAdd_prod]
  rfl

theorem toAdd_wordDegree_chordLetter (y : Y) :
    toAdd (wordDegree deg (chordLetter y)) = deg y := by
  simp [wordDegree, chordLetter]

theorem toAdd_wordDegree_alternatingWord {k : ℕ} (β : Fin (k + 1) → Multiplicative (ℤ × ℤ))
    (e : Fin k → Y) : toAdd (wordDegree deg (alternatingWord β e)) = ∑ i, deg (e i) := by
  rw [← substWord_chordLetter, toAdd_wordDegree_substWord]
  simp only [toAdd_wordDegree_chordLetter]

namespace DiscKind.Count

variable {deg} {𝒟 : DiscKind X Y}

/-- The letters of the joint word of two discs: those of both, but for the chord where the second
one hangs. -/
theorem Hanging.toAdd_wordDegree {𝒟₀ : DiscKind Y Y} {F : 𝒟.Count} {C₀ : 𝒟₀.Count} {a : X}
    {w : ChordWord Y} {m : ℤ} (t : F.Hanging C₀ a w m) :
    toAdd (wordDegree deg w) + deg (𝒟₀.top (C₀.disc t.1.2.2)) =
      ∑ l, deg (𝒟.chord (F.disc t.1.1) l) + ∑ l, deg (𝒟₀.chord (C₀.disc t.1.2.2) l) := by
  obtain ⟨⟨i, j, l⟩, rfl, -⟩ := t
  have h1 (v : ChordWord Y) : toAdd (wordDegree deg (F.toDiscCount.wordWith i j v)) =
      toAdd (wordDegree deg v) + ∑ l ∈ {j}ᶜ, deg (𝒟.chord (F.disc i) l) := by
    refine (toAdd_wordDegree_substWord deg (F.arc i) (Function.update
      (fun l => chordLetter (𝒟.chord (F.disc i) l)) j v)).trans ?_
    rw [Fintype.sum_eq_add_sum_compl j, Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (by simpa using hl), toAdd_wordDegree_chordLetter]
  refine (congrArg (· + deg (𝒟₀.top (C₀.disc l))) ((h1 _).trans (congrArg (· + _)
    (toAdd_wordDegree_alternatingWord deg (C₀.arc l) (𝒟₀.chord (C₀.disc l)))))).trans ?_
  rw [C₀.top_eq, Fintype.sum_eq_add_sum_compl j]
  abel

/-- The letters of the joint word of a disc with discs at all its punctures. -/
theorem Covered.toAdd_wordDegree {X' : Type} {𝒟₁ : DiscKind X' X} {C₁ : 𝒟₁.Count} {F : 𝒟.Count}
    {a : X'} {w : ChordWord Y} {m : ℤ} (t : C₁.Covered F a w m) :
    toAdd (wordDegree deg w) = ∑ j, ∑ l, deg (𝒟.chord (F.disc (t.1.2 j)) l) := by
  obtain ⟨⟨i, f⟩, rfl, -⟩ := t
  exact (toAdd_wordDegree_substWord ..).trans (Finset.sum_congr rfl fun j _ =>
    toAdd_wordDegree_alternatingWord deg (F.arc (f j)) (𝒟.chord (F.disc (f j))))

variable {degX : X → M} {r : M}
  (hr : ∀ D, 𝒟.IsRigid D → degX (𝒟.top D) = ∑ i, deg (𝒟.chord D i) + r)
include hr

/-- **The degree of the joint word** of a rigid disc with a rigid disc hanging. -/
theorem Hanging.degree_eq {𝒟₀ : DiscKind Y Y} {r₀ : M}
    (hr₀ : ∀ D, 𝒟₀.IsRigid D → deg (𝒟₀.top D) = ∑ i, deg (𝒟₀.chord D i) + r₀) {F : 𝒟.Count}
    {C₀ : 𝒟₀.Count} {a : X} {w : ChordWord Y} {m : ℤ} (t : F.Hanging C₀ a w m) :
    degX a = toAdd (wordDegree deg w) + r₀ + r := by
  have h1 := hr _ (F.isRigid t.1.1)
  have h2 := t.toAdd_wordDegree (deg := deg)
  rw [hr₀ _ (C₀.isRigid t.1.2.2), add_comm, add_assoc, add_comm, add_left_inj] at h2
  rw [← F.top_eq t.1.1, h1, ← h2, add_comm r₀]

/-- **The degree of the joint word** of a rigid disc with rigid discs at all its punctures. -/
theorem Covered.degree_eq {X' : Type} {𝒟₁ : DiscKind X' X} {degX' : X' → M} {r₁ : M}
    (hr₁ : ∀ D, 𝒟₁.IsRigid D → degX' (𝒟₁.top D) = ∑ i, degX (𝒟₁.chord D i) + r₁)
    {C₁ : 𝒟₁.Count} {F : 𝒟.Count} {a : X'} {w : ChordWord Y} {m : ℤ} (t : C₁.Covered F a w m) :
    degX' a = toAdd (wordDegree deg w) + 𝒟₁.arity (C₁.disc t.1.1) • r + r₁ := by
  have h1 := hr₁ _ (C₁.isRigid t.1.1)
  have h2 (j) := hr _ (F.isRigid (t.1.2 j))
  simp only [F.top_eq] at h2
  simp only [C₁.top_eq, h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin] at h1
  rw [h1, t.toAdd_wordDegree]

end DiscKind.Count

end KnotContact

end

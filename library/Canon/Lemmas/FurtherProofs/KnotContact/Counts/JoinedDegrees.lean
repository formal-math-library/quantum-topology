/-
The degrees of the joint words of buildings with discs on top.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Products
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.WordDegrees

/-!
# Degrees of joint words with discs on top

Where a disc is on top at its last or at its first letter, the joint word has its other letters.

## Main results

* `KnotContact.DiscCount.toAdd_wordDegree_wordBefore`,
  `KnotContact.DiscCount.toAdd_wordDegree_wordAfter`: all letters but the last or the first one.
* `KnotContact.DiscKind.Count.Joined.degree_eq`: the degree of the joint word of three rigid discs.
-/

open Multiplicative (ofAdd toAdd)

noncomputable section

namespace KnotContact

variable {R X Y : Type} {M : Type*} [AddCommGroup M] (deg : Y → M)

namespace DiscCount

variable (C : DiscCount R X Y) {c : X} (D : C.disc c) {k : Fin (C.arity D)}

/-- The degrees of the letters in a list with classes between them. -/
private theorem map_wordDegree :
    (List.ofFn fun i => chordLetter (C.chord D i) * Monoid.Coprod.inl (C.arc D i.succ)).map
      (wordDegree deg) = List.ofFn fun i => ofAdd (deg (C.chord D i)) := by
  rw [List.map_ofFn]
  exact congrArg _ (funext fun i => by simp [wordDegree, chordLetter])

/-- The letters before the last one. -/
theorem toAdd_wordDegree_wordBefore (hk : (k : ℕ) + 1 = C.arity D) :
    toAdd (wordDegree deg (C.wordBefore D k)) + deg (C.chord D k) = ∑ i, deg (C.chord D i) := by
  have h1 := List.prod_take_succ (List.ofFn fun i => ofAdd (deg (C.chord D i))) k (by simp)
  rw [List.take_of_length_le (by simpa using hk.ge), List.getElem_ofFn, List.prod_ofFn] at h1
  rw [wordBefore, map_mul, map_list_prod, List.map_take, map_wordDegree]
  simpa [wordDegree] using congrArg toAdd h1.symm

/-- The letters after the first one. -/
theorem toAdd_wordDegree_wordAfter (hk : (k : ℕ) = 0) :
    deg (C.chord D k) + toAdd (wordDegree deg (C.wordAfter D k)) = ∑ i, deg (C.chord D i) := by
  have h1 := List.prod_take_mul_prod_drop (List.ofFn fun i => ofAdd (deg (C.chord D i))) (k + 1)
  rw [List.prod_take_succ _ _ (by simp), List.getElem_ofFn, List.prod_ofFn, Fin.eta] at h1
  rw [wordAfter, map_mul, map_list_prod, List.map_drop, map_wordDegree]
  simpa [wordDegree, hk] using congrArg toAdd h1

end DiscCount

namespace DiscKind.Count

variable {deg} {𝒟 : DiscKind X Y} {𝒟₀ : DiscKind (Y × Y) Y} {F : 𝒟.Count} {P : 𝒟₀.Count}
  {a : X × X} {w : ChordWord Y} {m : ℤ}

/-- The letters of the joint word of three discs: those of all, but for the two chords where discs
are on top. -/
theorem Joined.toAdd_wordDegree (t : Joined F P a w m) :
    toAdd (wordDegree deg w) + (deg (𝒟₀.top (P.disc t.1.centre)).1 +
      deg (𝒟₀.top (P.disc t.1.centre)).2) = ∑ i, deg (𝒟.chord (F.disc t.1.left) i) +
        ∑ i, deg (𝒟₀.chord (P.disc t.1.centre) i) + ∑ i, deg (𝒟.chord (F.disc t.1.right) i) := by
  obtain ⟨t, rfl, -⟩ := t
  have h1 := F.toDiscCount.toAdd_wordDegree_wordBefore deg t.left t.leftEnd_add_one
  have h2 := F.toDiscCount.toAdd_wordDegree_wordAfter deg t.right t.rightEnd_eq
  have h3 : toAdd (wordDegree deg (P.toDiscCount.word t.centre)) = _ :=
    toAdd_wordDegree_alternatingWord deg (P.arc t.centre) (𝒟₀.chord (P.disc t.centre))
  have h4 : toAdd (wordDegree deg t.word) =
      toAdd (wordDegree deg (F.toDiscCount.wordBefore t.left t.leftEnd)) +
        toAdd (wordDegree deg (P.toDiscCount.word t.centre)) +
          toAdd (wordDegree deg (F.toDiscCount.wordAfter t.right t.rightEnd)) := by
    simp only [Join.word, (wordDegree deg).map_mul, toAdd_mul]
  rw [P.top_eq, h4]
  refine Eq.trans ?_ (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h3) h2)
  change _ + (deg (F.toDiscCount.chord t.left t.leftEnd) +
    deg (F.toDiscCount.chord t.right t.rightEnd)) = _
  abel

/-- **The degree of the joint word** of three rigid discs. -/
theorem Joined.degree_eq {degX : X → M} {r r₀ : M}
    (hr : ∀ D, 𝒟.IsRigid D → degX (𝒟.top D) = ∑ i, deg (𝒟.chord D i) + r)
    (hr₀ : ∀ D, 𝒟₀.IsRigid D →
      deg (𝒟₀.top D).1 + deg (𝒟₀.top D).2 = ∑ i, deg (𝒟₀.chord D i) + r₀)
    (t : Joined F P a w m) :
    degX a.1 + degX a.2 = toAdd (wordDegree deg w) + r₀ + r + r := by
  have h1 := hr _ (F.isRigid t.1.left)
  have h2 := hr _ (F.isRigid t.1.right)
  have h3 := t.toAdd_wordDegree (deg := deg)
  rw [hr₀ _ (P.isRigid t.1.centre)] at h3
  rw [F.top_eq] at h1 h2
  rw [h1, h2]
  have h4 : toAdd (wordDegree deg w) + r₀ = ∑ i, deg (𝒟.chord (F.disc t.1.left) i) +
      ∑ i, deg (𝒟.chord (F.disc t.1.right) i) := by
    refine add_left_cancel (a := ∑ i, deg (𝒟₀.chord (P.disc t.1.centre) i)) ?_
    rw [add_left_comm, h3]
    abel
  rw [h4]
  abel

end DiscKind.Count

end KnotContact

end

/-
Words of chords between the edges of a string picture: the feet of a word along the strings,
and the terms of the Kontsevich integral of a string picture.
-/
import Canon.Lemmas.Kontsevich.Milnor.StringPicture

/-!
# Words of chords of a string picture

A word of `d` chords between the edges of a string picture names, for each chord from the
highest to the lowest, the two edges that it joins.  The feet of the chords lie on the strings;
along a string they are met edge after edge, and on an edge from the top to the bottom if the
edge descends, from the bottom to the top if it ascends.  This gives the list of the feet on
each string, the chord diagram on the strings of the word, which does not depend on the heights
of the chords.  The part of degree `d` of the Kontsevich integral of the picture is the sum over
the words of the iterated integral of the word times its sign times the class of its diagram.

## Main definitions

* `StringPicture.footEdge`: the edge of a foot of a word.
* `StringPicture.wordFeet`: the feet of a word along the strings.
* `StringPicture.FootLT`: the order of the feet of a word along the strings.
* `StringPicture.term`: the part of degree `d` of the Kontsevich integral of a string picture.
* `StringPicture.IsGuarded`: every chord of a word at a critical point has a guard.

## Main results

* `StringPicture.mem_wordFeet`, `StringPicture.pairwise_wordFeet`: the feet on a string, and
  their order.
* `StringPicture.isFeetCode_wordFeet`: every foot is listed once.
* `StringPicture.eq_wordFeet`: the lists of the feet are determined by these two properties.
-/

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance stringLinkIntegral Jacobi

variable {m d : ℕ}

/-- All the feet of `d` chords: the first and the second foot of each chord, the chords in
increasing order. -/
def allFeet (d : ℕ) : List (Fin d × Bool) :=
  (List.finRange d).flatMap fun j => [(j, false), (j, true)]

/-- Every foot is in the list of all feet. -/
theorem mem_allFeet (f : Fin d × Bool) : f ∈ allFeet d := by
  unfold allFeet
  rw [List.mem_flatMap]
  refine ⟨f.1, List.mem_finRange _, ?_⟩
  obtain ⟨j, b⟩ := f
  cases b <;> simp

/-- In the list of all feet the chords increase, and the first foot of a chord comes before its
second foot. -/
theorem pairwise_allFeet (d : ℕ) :
    (allFeet d).Pairwise fun f g => f.1 < g.1 ∨ (f.1 = g.1 ∧ f.2 = false ∧ g.2 = true) := by
  unfold allFeet
  rw [List.pairwise_flatMap]
  constructor
  · intro j _
    simp
  · refine (List.pairwise_lt_finRange d).imp fun {a b} hab x hx y hy => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    left
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact hab

/-- No foot is listed twice in the list of all feet. -/
theorem nodup_allFeet (d : ℕ) : (allFeet d).Nodup := by
  refine (pairwise_allFeet d).imp fun {f g} h hfg => ?_
  subst hfg
  rcases h with h | ⟨-, h1, h2⟩
  · exact lt_irrefl _ h
  · rw [h1] at h2
    exact Bool.noConfusion h2

namespace StringPicture

variable (M : StringPicture m)

/-- The edge on which a foot of a word of chords lies: the first edge of the pair of the chord
for its first foot, the second edge for its second foot. -/
def footEdge (w : Fin d → Fin M.c × Fin M.c) (f : Fin d × Bool) : Fin M.c :=
  bif f.2 then (w f.1).2 else (w f.1).1

/-- The feet of a word on the edge `e`, in the order in which they are met along the string:
from the highest chord to the lowest on a descending edge, from the lowest to the highest on an
ascending one.  The chord `0` is the highest. -/
def edgeFeet (w : Fin d → Fin M.c × Fin M.c) (e : Fin M.c) : List (Fin d × Bool) :=
  bif M.up e then ((allFeet d).filter fun f => M.footEdge w f = e).reverse
  else (allFeet d).filter fun f => M.footEdge w f = e

/-- The feet of a word of chords between the edges of a string picture along the strings: for
each string, the feet on the string in the order in which they are met along the string, edge
after edge. -/
def wordFeet (w : Fin d → Fin M.c × Fin M.c) (i : Fin m) : List (Fin d × Bool) :=
  ((List.finRange M.c).filter fun e => M.strand e = i).flatMap (M.edgeFeet w)

/-- The order of the feet of a word along the strings: a foot comes before another one if its
edge has the smaller number, or the two feet lie on one edge and the first one belongs to the
higher chord, the chord with the smaller number, on a descending edge, to the lower chord on an
ascending edge. -/
def FootLT (w : Fin d → Fin M.c × Fin M.c) (f g : Fin d × Bool) : Prop :=
  M.footEdge w f < M.footEdge w g ∨
    (M.footEdge w f = M.footEdge w g ∧ if M.up (M.footEdge w f) then g.1 < f.1 else f.1 < g.1)

/-- The part of degree `d` of the Kontsevich integral of a string picture, as a combination of
chord diagrams on the strings: the sum over the words `w` of `d` pairs `e < f` of edges of the
sign of `w` times its iterated integral times the class of its diagram, divided by
`(2πi) ^ d`. -/
def term (d : ℕ) : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d •
    ∑ w : Fin d → Fin M.c × Fin M.c,
      if ∀ j, (w j).1 < (w j).2 then
        (((wordSign M.up w : ℤ) : ℂ) * M.wordIntegral w) • ofFeet (M.wordFeet w)
      else 0

/-- Every chord of the word that joins the two edges at a critical point has a guard: a chord
nearer to the critical point, that is, earlier in the word at a maximum and later at a minimum,
with a foot on one of these two edges, which does not join them.  The integrals of such words
converge, and the diagrams of the other words of pairs `e < f` have an isolated chord. -/
def IsGuarded (w : Fin d → Fin M.c × Fin M.c) : Prop :=
  ∀ (e : Fin M.c) (j : Fin d), M.IsTip e → w j = (e, M.next e) →
    ∃ i, (if M.up e then i < j else j < i) ∧
      ((w i).1 = e ∨ (w i).2 = e ∨ (w i).1 = M.next e ∨ (w i).2 = M.next e) ∧
      w i ≠ (e, M.next e)

variable {M}

/-- The edge of the first foot of a chord. -/
@[simp]
theorem footEdge_false (w : Fin d → Fin M.c × Fin M.c) (j : Fin d) :
    M.footEdge w (j, false) = (w j).1 :=
  rfl

/-- The edge of the second foot of a chord. -/
@[simp]
theorem footEdge_true (w : Fin d → Fin M.c × Fin M.c) (j : Fin d) :
    M.footEdge w (j, true) = (w j).2 :=
  rfl

/-- The feet of a word on an edge are the feet whose edge it is. -/
theorem mem_edgeFeet {w : Fin d → Fin M.c × Fin M.c} {e : Fin M.c} {f : Fin d × Bool} :
    f ∈ M.edgeFeet w e ↔ M.footEdge w f = e := by
  unfold edgeFeet
  cases M.up e <;> simp [mem_allFeet]

/-- The feet of a word on a string are the feet whose edge lies on the string. -/
theorem mem_wordFeet {w : Fin d → Fin M.c × Fin M.c} {i : Fin m} {f : Fin d × Bool} :
    f ∈ M.wordFeet w i ↔ M.strand (M.footEdge w f) = i := by
  unfold wordFeet
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hf⟩
    rw [List.mem_filter] at he
    rw [mem_edgeFeet.mp hf]
    simpa using he.2
  · intro h
    exact ⟨M.footEdge w f, List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using h⟩,
      mem_edgeFeet.mpr rfl⟩

/-- No foot is listed twice among the feet on an edge. -/
theorem nodup_edgeFeet (w : Fin d → Fin M.c × Fin M.c) (e : Fin M.c) :
    (M.edgeFeet w e).Nodup := by
  unfold edgeFeet
  cases M.up e
  · exact (nodup_allFeet d).filter _
  · exact List.nodup_reverse.mpr ((nodup_allFeet d).filter _)

/-- No foot is listed twice among the feet on a string. -/
theorem nodup_wordFeet (w : Fin d → Fin M.c × Fin M.c) (i : Fin m) :
    (M.wordFeet w i).Nodup := by
  unfold wordFeet
  rw [List.nodup_flatMap]
  refine ⟨fun e _ => nodup_edgeFeet w e, ?_⟩
  refine ((List.nodup_finRange M.c).filter _).imp fun {a b} hab => ?_
  rw [Function.onFun, List.disjoint_left]
  intro f hfa hfb
  exact hab ((mem_edgeFeet.mp hfa).symm.trans (mem_edgeFeet.mp hfb))

/-- The lists of the feet of a word along the strings list every foot exactly once. -/
theorem isFeetCode_wordFeet (w : Fin d → Fin M.c × Fin M.c) : IsFeetCode (M.wordFeet w) := by
  refine ⟨nodup_wordFeet w, fun i i' hii' => ?_, fun f => ⟨_, mem_wordFeet.mpr rfl⟩⟩
  rw [List.disjoint_left]
  intro f hf hf'
  exact hii' ((mem_wordFeet.mp hf).symm.trans (mem_wordFeet.mp hf'))

/-- On an edge the feet of a word of pairs of different edges are listed from the highest chord
to the lowest if the edge descends, from the lowest to the highest if it ascends. -/
theorem pairwise_edgeFeet {w : Fin d → Fin M.c × Fin M.c} (hw : ∀ j, (w j).1 ≠ (w j).2)
    (e : Fin M.c) :
    (M.edgeFeet w e).Pairwise fun f g => if M.up e then g.1 < f.1 else f.1 < g.1 := by
  have h1 : ((allFeet d).filter fun f => M.footEdge w f = e).Pairwise fun f g => f.1 < g.1 := by
    refine ((pairwise_allFeet d).filter _).imp_of_mem fun {f g} hf hg h => ?_
    rcases h with h | ⟨h0, h1, h2⟩
    · exact h
    · exfalso
      have hf' : M.footEdge w f = e := by simpa using (List.mem_filter.mp hf).2
      have hg' : M.footEdge w g = e := by simpa using (List.mem_filter.mp hg).2
      obtain ⟨j, b⟩ := f
      obtain ⟨j', b'⟩ := g
      simp only at h0 h1 h2
      subst h0 h1 h2
      exact hw j (hf'.trans hg'.symm)
  unfold edgeFeet
  cases hup : M.up e
  · simpa using h1
  · simpa [List.pairwise_reverse] using h1

/-- Along a string the feet of a word of pairs of different edges are listed in their order
along the string. -/
theorem pairwise_wordFeet {w : Fin d → Fin M.c × Fin M.c} (hw : ∀ j, (w j).1 ≠ (w j).2)
    (i : Fin m) : (M.wordFeet w i).Pairwise (M.FootLT w) := by
  unfold wordFeet
  rw [List.pairwise_flatMap]
  constructor
  · intro e _
    refine (pairwise_edgeFeet hw e).imp_of_mem fun {f g} hf hg h => ?_
    rw [mem_edgeFeet] at hf hg
    exact Or.inr ⟨hf.trans hg.symm, by rw [hf]; exact h⟩
  · refine ((List.pairwise_lt_finRange M.c).filter _).imp fun {a b} hab f hf g hg => ?_
    rw [mem_edgeFeet] at hf hg
    exact Or.inl (by rw [hf, hg]; exact hab)

/-- The order of the feet along the strings is asymmetric. -/
theorem FootLT.asymm {w : Fin d → Fin M.c × Fin M.c} {f g : Fin d × Bool} (h : M.FootLT w f g) :
    ¬ M.FootLT w g f := by
  rintro (h' | ⟨he, h'⟩)
  · rcases h with h | ⟨h, -⟩
    · exact lt_asymm h h'
    · exact h'.ne h.symm
  · rcases h with h | ⟨-, h⟩
    · exact h.ne he.symm
    · rw [he] at h'
      split_ifs at h h'
      · exact lt_asymm h h'
      · exact lt_asymm h h'

/-- The lists of the feet of a word of pairs of different edges along the strings are the only
lists that contain the feet on each string in their order along the string. -/
theorem eq_wordFeet {w : Fin d → Fin M.c × Fin M.c} (hw : ∀ j, (w j).1 ≠ (w j).2)
    {W : Fin m → List (Fin d × Bool)}
    (hmem : ∀ i f, f ∈ W i ↔ M.strand (M.footEdge w f) = i)
    (hord : ∀ i, (W i).Pairwise (M.FootLT w)) : W = M.wordFeet w := by
  funext i
  have hnd : (W i).Nodup := (hord i).imp fun {f g} h hfg => by
    subst hfg
    exact h.asymm h
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hba hab.asymm) (hord i)
    (pairwise_wordFeet hw i) ?_
  rw [List.perm_ext_iff_of_nodup hnd (nodup_wordFeet w i)]
  intro f
  rw [hmem, mem_wordFeet]

end StringPicture

end Milnor

end Kontsevich

end

/-
Infinite families of links from sequences of braid words.
-/
import Canon.Lemmas.Braid.ClosedBraidSublink
import Canon.Lemmas.Braid.ClosureComponents
import Canon.Lemmas.LinkPoly.JonesLink

/-!
# Infinite families of links from sequences of braid words

A sequence of braid words whose closed braids are pairwise inequivalent links gives an infinite
set of links, one closed braid for each word.  If the closure diagrams of the words have one and
the same Jones polynomial, then every link of the set has this Jones polynomial, on each of its
diagrams.

* `Braid.exists_infinite_pairwise_not_equivalent_of_words`: the set of links of a sequence of
  braid words.
* `Braid.exists_infinite_pairwise_not_equivalent_of_not_four_dvd`: the same, with the count of
  fixed tuples in place of the hypothesis that the closed braids are not split.
-/

open scoped Manifold

namespace Braid

variable {n k : ℕ}

/-- **An infinite set of links from a sequence of braid words.**  Let `w 0, w 1, …` be braid
words on `n` strands whose closure diagrams have `k` components and the Jones polynomial `V`.
Suppose that no closed braid of a word of the sequence is a split link, and that closed braids of
two different words of the sequence are never equivalent links.  Then there is an infinite set of
links with `k` components, pairwise inequivalent and not split, each of which has a diagram and
has the Jones polynomial `V` on every diagram. -/
theorem exists_infinite_pairwise_not_equivalent_of_words (w : ℕ → List (Fin (n - 1) × Bool))
    (V : LaurentPolynomial ℤ)
    (hcomp : ∀ m, Fintype.card (closureDiagram (w m)).Component = k)
    (hJ : ∀ m, LinkPoly.jones (closureDiagram (w m)) (closureOrientation (w m)) = V)
    (hsplit : ∀ (m : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      IsClosedBraid (w m) L → ¬ L.IsSplitLink)
    (hne : ∀ m m' : ℕ, m ≠ m' → ∀ L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k,
      IsClosedBraid (w m) L → IsClosedBraid (w m') L' → ¬ L.Equivalent L') :
    ∃ C : Set (Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      C.Infinite ∧ C.Pairwise (fun L L' => ¬ L.Equivalent L') ∧
        ∀ L ∈ C, ¬ L.IsSplitLink ∧
          (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o L) ∧
            ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o L →
              LinkPoly.jones P o = V := by
  choose L hL using fun m => ClosedBraid.exists_isClosedBraid_of_card (w m) (hcomp m)
  have hinj : Function.Injective L := by
    intro m m' h
    by_contra hmm
    exact hne m m' hmm (L m) (L m') (hL m) (hL m') (h ▸ Knot.Link.Equivalent.refl _)
  refine ⟨Set.range L, Set.infinite_range_of_injective hinj, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩ hLL
    exact hne m m' (fun h => hLL (h ▸ rfl)) _ _ (hL m) (hL m')
  · rintro _ ⟨m, rfl⟩
    exact ⟨hsplit m _ (hL m), ⟨_, _, (hL m).isDiagramOf⟩, fun P o hP =>
      (LinkPoly.jones_eq_of_isDiagramOf hP (hL m).isDiagramOf).trans (hJ m)⟩

/-- **An infinite set of links from a sequence of braid words, by counting.**  Let
`w 0, w 1, …` be non-empty braid words on `n` strands whose closure diagrams have `k` components
and the Jones polynomial `V`.  Suppose that for every word of the sequence the number of tuples
of permutations of three letters fixed by its Artin action is not divisible by `4`, and that
closed braids of two different words of the sequence are never equivalent links.  Then there is
an infinite set of links with `k` components, pairwise inequivalent and not split, each of which
has a diagram and has the Jones polynomial `V` on every diagram. -/
theorem exists_infinite_pairwise_not_equivalent_of_not_four_dvd
    (w : ℕ → List (Fin (n - 1) × Bool)) (V : LaurentPolynomial ℤ) (hw : ∀ m, w m ≠ [])
    (hcomp : ∀ m, Fintype.card (closureDiagram (w m)).Component = k)
    (hJ : ∀ m, LinkPoly.jones (closureDiagram (w m)) (closureOrientation (w m)) = V)
    (hcount : ∀ m,
      ¬ 4 ∣ Nat.card {t : Fin n → Equiv.Perm (Fin 3) // artinTuple (w m) t = t})
    (hne : ∀ m m' : ℕ, m ≠ m' → ∀ L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k,
      IsClosedBraid (w m) L → IsClosedBraid (w m') L' → ¬ L.Equivalent L') :
    ∃ C : Set (Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      C.Infinite ∧ C.Pairwise (fun L L' => ¬ L.Equivalent L') ∧
        ∀ L ∈ C, ¬ L.IsSplitLink ∧
          (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o L) ∧
            ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o L →
              LinkPoly.jones P o = V :=
  exists_infinite_pairwise_not_equivalent_of_words w V hcomp hJ
    (fun m _ hL => hL.not_isSplitLink_of_not_four_dvd_card (hw m) (hcount m)) hne

end Braid

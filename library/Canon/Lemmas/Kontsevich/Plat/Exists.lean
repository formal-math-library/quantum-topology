/-
Every link is isotopic to the hierarchical plats of a braid word.
-/
import Canon.Lemmas.Kontsevich.Plat.ParallelIsotopy
import Canon.Lemmas.Kontsevich.Plat.ParallelPlat
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Braid.ClosedBraid.SigmaUnknot

/-!
# Every link is a hierarchical plat

By Alexander's theorem every link in `ℝ³` is isotopic to the closed braid of a word `w` on `n`
strands.  Laid down, the closed braid is the plat of the parallel datum of `w`
(`Kontsevich.Plat.exists_isotopicB_presents_parallel`), which is carried through plat data to
the plat of the word path of the plat word of the reversed word
(`Kontsevich.Plat.isotopicB_of_presents_parallelDatum_wordDatum`), at the hierarchical
parameters of any scale `0 < ε < 1 / 2`.  So every link is isotopic to Morse links presented by
the hierarchical plat data of one plat word at all small scales, with twice as many critical
points on a component as its cycle has pairs.  The unknot, the closed braid of the one-letter
word `σ₀` on two strands, is obtained with four critical points.

## Main statements

* `Kontsevich.Plat.exists_hierDatum_of_isClosedBraidFrom`: the closed braid of `w` is isotopic
  to the hierarchical plats of `platWord w.reverse`.
* `Kontsevich.Plat.exists_plat`: every link is isotopic to the hierarchical plats of a plat
  word.
* `Kontsevich.Plat.exists_plat_unknot_four`: the unknot is isotopic to the hierarchical plats of
  `platWord [(0, true)]`, with four critical points.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Kontsevich

namespace Plat

open Braid LinkInvariance StrandChord.Plat

variable {n k : ℕ}

/-- **The closed braid of a word as a hierarchical plat.** The closed braid of a word `w` on `n`
strands, from base slots `f`, is isotopic, for every scale `0 < ε < 1 / 2`, to a Morse link
presented by the hierarchical plat datum of the plat word of the reversed word, with the base
slots as base pairs; its component number `i` has twice as many critical points as the cycle of
the base pair `f i` has pairs. -/
theorem exists_hierDatum_of_isClosedBraidFrom {w : List (Fin (n - 1) × Bool)}
    {f : Fin k → Fin n} {C : Link3 k} (hC : Braid.IsClosedBraidFrom w f C) :
    ∃ (g : Fin n → Fin k) (ε₀ : ℝ),
      IsBase (BraidGroup.toPerm (2 * n)
        (BraidGroup.mk (2 * n) (FreeGroup.mk (platWord w.reverse)))) f g ∧
      0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀, ∃ L' : Link3 k, C.IsotopicB L' ∧ L'.IsMorse ∧
        ((hierDatum (platWord w.reverse) ε).picture f g).Presents L' ∧
        ∀ i, numCritical L' i = 2 * (hierDatum (platWord w.reverse) ε).period f i := by
  have hbase : ∀ s, ∃! i, (slotPerm (evenPerm (strandPerm w))).SameCycle (f i) s := by
    rw [slotPerm_evenPerm]
    exact hC.1
  obtain ⟨g, hg⟩ := exists_isBase hbase
  have hg' : IsBase (BraidGroup.toPerm (2 * n)
      (BraidGroup.mk (2 * n) (FreeGroup.mk (platWord w.reverse)))) f g := by
    rw [toPerm_platWord_reverse]
    exact hg
  refine ⟨g, 1 / 2, hg', by norm_num, fun ε hε => ?_⟩
  obtain ⟨L', hM', hP', hnum⟩ := (hierDatum (platWord w.reverse) ε).exists_link
    (isPlat_hierDatum (toPerm_platWord_mod_two w.reverse) hε.1 hε.2) (f := f) (g := g) hg'
  obtain ⟨Λ, hCΛ, hΛM, hΛP⟩ := exists_isotopicB_presents_parallel hC hg
  exact ⟨L', hCΛ.trans (isotopicB_of_presents_parallelDatum_wordDatum
    (isAdmissible_hier hε.1 hε.2) w hg hΛM hM' hΛP hP'), hM', hP', hnum⟩

/-- **Every link is a hierarchical plat.** Every link with `k` components in `ℝ³` is isotopic,
for a plat word `W` on `2n` strands, base pairs `f` with their component map `g` and every small
scale `ε`, to a Morse link presented by the hierarchical plat datum of `W`, whose component
number `i` has twice as many critical points as the cycle of the base pair `f i` has pairs. -/
theorem exists_plat (L : Link3 k) :
    ∃ (n : ℕ) (W : List (Fin (2 * n - 1) × Bool)) (f : Fin k → Fin n) (g : Fin n → Fin k)
      (ε₀ : ℝ), IsPlatWord W ∧
        IsBase (BraidGroup.toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk W))) f g ∧
        0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀, ∃ L' : Link3 k, L.IsotopicB L' ∧ L'.IsMorse ∧
          ((hierDatum W ε).picture f g).Presents L' ∧
          ∀ i, numCritical L' i = 2 * (hierDatum W ε).period f i := by
  obtain ⟨L₁, h01, hbr⟩ := L.exists_isotopic_braided
  obtain ⟨N, β, w, C, -, ⟨f, hC⟩, hiso⟩ := Braid.IsBraided.exists_isClosure (K := L₁) hbr
  obtain ⟨g, ε₀, hg, hε₀, h⟩ := exists_hierDatum_of_isClosedBraidFrom hC
  refine ⟨N, platWord w.reverse, f, g, ε₀, toPerm_platWord_mod_two w.reverse, hg, hε₀,
    fun ε hε => ?_⟩
  obtain ⟨L', hCL', hM', hP', hnum⟩ := h ε hε
  exact ⟨L', (h01.trans hiso.symm).trans hCL', hM', hP', hnum⟩

/-- **The unknot as a hierarchical plat with four critical points.** For every small scale `ε`
the unknot is isotopic to a Morse knot with four critical points presented by the hierarchical
plat datum of the plat word of the one-letter word `σ₀` on two strands, with the base pair
`0`. -/
theorem exists_plat_unknot_four :
    ∃ (g : Fin 2 → Fin 1) (ε₀ : ℝ),
      IsBase (BraidGroup.toPerm (2 * 2) (BraidGroup.mk (2 * 2)
        (FreeGroup.mk (platWord [((0 : Fin (2 - 1)), true)])))) ![0] g ∧
      0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀, ∃ U : Link3 1, Knot.unknot.IsotopicB U ∧ U.IsMorse ∧
        ((hierDatum (platWord [((0 : Fin (2 - 1)), true)]) ε).picture ![0] g).Presents U ∧
        numCritical U 0 = 4 := by
  obtain ⟨K, hK, hU⟩ := Braid.ClosedBraid.exists_isClosedBraidFrom_singleton_isotopicB_unknot true
  obtain ⟨g, ε₀, hg, hε₀, h⟩ := exists_hierDatum_of_isClosedBraidFrom hK
  refine ⟨g, ε₀, hg, hε₀, fun ε hε => ?_⟩
  obtain ⟨U, hKU, hM, hP, hnum⟩ := h ε hε
  refine ⟨U, hU.trans hKU, hM, hP, ?_⟩
  have hper : (hierDatum (platWord ([((0 : Fin (2 - 1)), true)] : List _).reverse) ε).period
      ![0] 0 = 2 := by
    change Function.minimalPeriod (slotPerm (BraidGroup.toPerm (2 * 2) (BraidGroup.mk (2 * 2)
      (FreeGroup.mk (platWord ([((0 : Fin (2 - 1)), true)] : List _).reverse))))) _ = 2
    rw [toPerm_platWord_reverse, slotPerm_evenPerm]
    exact Braid.ClosedBraid.minimalPeriod_strandPerm_singleton true
  rw [hnum 0, hper]

end Plat

end Kontsevich

end

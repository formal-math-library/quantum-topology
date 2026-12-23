/-
A closed tangle whose word is that of a plat up to curls has the link of the plat.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.LabelledIsotopy
import Canon.Lemmas.Kontsevich.Combinatorial.PlatMarks

/-!
# The link of a plat

Let a closed tangle read with marks as a word with curls at its extrema, for every number of
curls below its maxima, and let these words give the morphisms of the slabs of a plat with the
curls in the reversed order.  If the maxima lie on the components that the plat prescribes, the
link of the tangle is isotopic, component by component, to the link of the plat.

## Main statements

* `Kontsevich.Plat.isotopicB_circleLink3_of_twistedSlabs`.
-/

open Braid StrandChord.Plat Kontsevich.LinkInvariance Autonomous.WordCat TangleB

noncomputable section

namespace Kontsevich

namespace Plat

variable {n k : ℕ} {x : Fin (2 * n) → ℝ} {δ : Fin (2 * n - 1) → ℝ}
  {W : List (Fin (2 * n - 1) × Bool)} {f : Fin k → Fin n} {g : Fin n → Fin k} {L : Link3 k}

/-- **The link of a tangle with the word of a plat.** -/
theorem isotopicB_circleLink3_of_twistedSlabs (h : IsAdmissible x δ) (hW : IsPlatWord W)
    (hP : ((wordDatum x δ W).picture f g).Presents L) (hL : L.IsMorse) {T : TangleB 0 k}
    {w : List (Slab RibbonCat.sig)} (hw : IsPath [] w []) (comp : ℕ → Fin k)
    (hcomp : ∀ j : Fin n,
      comp j = g (slot ((wordDatum x δ W).τ.symm (StrandChord.Plat.even j))))
    (hsurj : ∀ κ, ∃ j < n, comp j = κ)
    (hT : ∀ N, ∃ M : List (Mark 0 k), M.Nodup ∧
      T.IsWordIn 0 T.width 0 T.height M (twistedSlabs N w) ∧
      ∀ κ, |markSum M (Sum.inr κ) - ∑ j ∈ Finset.range n, if comp j = κ then N j else 0| ≤
        (w.length : ℤ))
    (e : ∀ N, RibbonCat.ofWord (twistedSlabs N w) (isPath_twistedSlabs N hw) =
      RibbonCat.ofWord (twistedSlabs (fun j => N (n - 1 - j)) (platSlabs W))
        (isPath_twistedSlabs _ (isPath_platSlabs hW))) :
    (circleLink3 T).IsotopicB L := by
  obtain ⟨T', A, B, C, hC, hcirc, hiso⟩ := exists_boxTangle L
  have hB : ((wordDatum x δ W).picture f g).IsBoxOf L T' A B C :=
    ⟨hP, hL, hC, hcirc, continuous_wordDatum_pos h hW⟩
  have key : T.circleLink.IsotopicB T'.circleLink := by
    refine isotopicB_circleLink_of_marks (l := w.length) (l' := (platSlabs W).length)
      (fun N => twistedSlabs N w) (fun N => twistedSlabs (fun j => N (n - 1 - j)) (platSlabs W))
      comp hsurj hT (fun N => ?_) _ _ e
    have hrev : ∀ j : Fin n, comp (n - 1 - j) = g (capPair (wordDatum x δ W).τ j) := by
      intro j
      rw [capPair, show n - 1 - (j : ℕ) = (j.rev : ℕ) by rw [Fin.val_rev]; omega]
      exact hcomp j.rev
    obtain ⟨M, hnd, hread, hsum⟩ := picture_exists_marks h hW hB (fun j => comp (n - 1 - j))
      hrev fun j => N (n - 1 - j)
    refine ⟨M, hnd, hread, fun κ => ?_⟩
    rw [← Finset.sum_range_reflect (fun j => if comp j = κ then N j else 0) n]
    exact hsum κ
  exact (key.map ofBoxSpace ofBoxSpace.contDiff.contMDiff ofBoxSpace_injective fun x => by
    rw [mfderiv_eq_fderiv, ofBoxSpace.fderiv]
    exact ofBoxSpace_injective).trans hiso

end Plat

end Kontsevich

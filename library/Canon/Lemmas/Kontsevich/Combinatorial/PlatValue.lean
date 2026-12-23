/-
The final integral of a link that is isotopic to all the small plats of a word.
-/
import Canon.Lemmas.Kontsevich.Link.Final
import Canon.Lemmas.Kontsevich.MorseExtension
import Canon.Lemmas.Kontsevich.Plat.DatumLink
import Canon.Lemmas.Kontsevich.Plat.TendstoTerm
import Canon.Lemmas.Kontsevich.Rationality.Pictures

/-!
# The final integral of a plat

If a link is isotopic to the Morse links presented by the hierarchical plats of a word at all
small scales, its final Kontsevich integral is the plat closure of the word for the
Knizhnik–Zamolodchikov associator, divided by the powers of the integral of the hump that the
numbers of pairs on the components prescribe.

## Main statements

* `Kontsevich.Plat.finalIntegral_eq_comb`.
-/

open scoped Topology
open Filter Set Braid ChordDiagram StrandChord KZAssociator

noncomputable section

namespace Kontsevich

namespace Plat

open LinkInvariance

variable {n k : ℕ}

/-- **The final integral of a link isotopic to the plats of a word.** -/
theorem finalIntegral_eq_comb (hKZ : IsAssociator ℂ kzAssociator)
    {W : List (Fin (2 * n - 1) × Bool)} (hW : IsPlatWord W) {f : Fin k → Fin n}
    {g : Fin n → Fin k}
    (hf : IsBase (BraidGroup.toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk W))) f g)
    {L : Link3 k}
    (h : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ∀ L' : Link3 k, L'.IsMorse →
      ((hierDatum W ε).picture f g).Presents L' → L.IsotopicB L') :
    finalIntegral L = (List.finRange k).foldr
      (fun i x => Completed.connectedSum i
        (Ring.inverse (integral hump) ^ (hierDatum W 0).period f i) x)
      (StrandChord.Plat.comb hKZ W f) := by
  obtain ⟨L', hiso, hM, hcrit, hval⟩ := exists_isotopicB_integral_eq_of_tendsto
    (fun _ _ _ _ h => finalIntegral_eq_of_isotopic h) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun ε => ((hierDatum W ε).picture f g).term)
    (fun i => 2 * (hierDatum W 0).period f i) (StrandChord.Plat.comb hKZ W f)
    (fun ε hε => by
      obtain ⟨L', hM, hP, hnum⟩ := (hierDatum W ε).exists_link
        (isPlat_hierDatum hW hε.1 hε.2) (f := f) (g := g) hf
      exact ⟨L', h ε hε L' hM hP, hM, hnum, fun m => hP.integral_term_eq (hP.isMorseLike hM) m⟩)
    fun m ℓ => tendsto_term hKZ hW hf m ℓ
  rw [LinkInvariance.finalIntegral_eq_of_isotopic hiso, finalIntegral_of_isMorse hM,
    finalIntegral.ofMorse, hval]
  simp only [finalIntegral.numMaxima, hcrit, Nat.mul_div_cancel_left _ Nat.two_pos]

end Plat

end Kontsevich

end

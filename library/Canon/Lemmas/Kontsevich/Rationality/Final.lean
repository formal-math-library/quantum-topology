/-
Rationality of the Kontsevich integral: the proof from the plat presentation of links.
-/
import Canon.Lemmas.Kontsevich.Rationality.Pictures
import Canon.Lemmas.Kontsevich.Plat.Exists
import Canon.Lemmas.Kontsevich.Plat.PlatWordBase
import Canon.Lemmas.Kontsevich.Plat.TendstoTerm
import Canon.Lemmas.StrandChord.PlatRational

/-!
# Rationality of the Kontsevich integral: the plat presentation

Every link in `ℝ³` is isotopic to the plats of a braid word at all small scales
(`Kontsevich.Plat.exists_plat`), and as the scale tends to zero the terms of the Kontsevich
integral of these plats tend to the terms of the plat closure of the word for the
Knizhnik–Zamolodchikov associator (`Kontsevich.Plat.tendsto_term`). The plat closure does not
depend on the associator, and for a rational associator it is rational
(`StrandChord.Plat.isRational_comb_of_exists`). With the chain of
`Canon.Lemmas.Kontsevich.Rationality.Pictures` this gives, from the two facts that the
Knizhnik–Zamolodchikov associator is an associator and that there is a rational associator:

* `Kontsevich.integral_hump_eq_comb`: the Kontsevich integral of the hump is the plat closure
  of the word `σ₁ σ₀ σ₁⁻¹` on four strands;
* `Kontsevich.isRational_of_isAssociator`: the Kontsevich integral, the final integral, the
  normalised integral and the final framed integrals of every Morse link are rational.
-/

open scoped Manifold Topology

noncomputable section

namespace Kontsevich

open ChordDiagram Filter Set Braid LinkInvariance StrandChord Plat

/-- **The integral of the hump is a plat closure.** The Kontsevich integral of the hump is the
plat closure, for the Knizhnik–Zamolodchikov associator, of the braid word `σ₁ σ₀ σ₁⁻¹` on four
strands, the plat word of the generator of the braid group on two strands, with the first pair
of places as the base pair. -/
theorem integral_hump_eq_comb (hKZ : IsAssociator ℂ kzAssociator) :
    integral hump =
      StrandChord.Plat.comb hKZ (platWord [((0 : Fin (2 - 1)), true)]) ![0] := by
  obtain ⟨g, ε₀, hf, hε₀, h⟩ := exists_plat_unknot_four
  refine integral_hump_eq_of_pictures hε₀
    (fun ε => (hierDatum (platWord [((0 : Fin (2 - 1)), true)]) ε).picture ![0] g) _
    (fun ε hε => ?_) fun m ℓ => tendsto_term hKZ (isPlatWord_platWord _) hf m ℓ
  obtain ⟨U, hU, hUM, hP, hc⟩ := h ε hε
  exact ⟨U, hU, hUM, hc, hP⟩

/-- **Rationality of the Kontsevich integral of Morse links.** Suppose that the
Knizhnik–Zamolodchikov associator is an associator and that there is a rational associator.
Then for every Morse link in `ℝ³` the Kontsevich integral, the final integral, the normalised
integral and, for every framing, the final framed integral are rational. -/
theorem isRational_of_isAssociator (hKZ : IsAssociator ℂ kzAssociator)
    (hQ : ∃ Ψ : CompletedChordAlgebra ℂ (Fin 3), IsRational ℂ Ψ ∧ IsAssociator ℂ Ψ) {k : ℕ}
    (L : Link3 k) (hL : L.IsMorse) :
    (integral L).IsRational ∧ (finalIntegral L).IsRational ∧ (normalizedIntegral L).IsRational ∧
      ∀ w : Fin k → ℤ, (finalFramedIntegral L w).IsRational := by
  refine isRational_of_pictures ?_ ?_ L hL
  · obtain ⟨g, ε₀, hf, hε₀, h⟩ := exists_plat_unknot_four
    refine ⟨ε₀, fun ε => (hierDatum (platWord [((0 : Fin (2 - 1)), true)]) ε).picture ![0] g,
      _, hε₀, StrandChord.Plat.isRational_comb_of_exists hKZ hQ _ ![0], fun ε hε => ?_,
      fun m ℓ => tendsto_term hKZ (isPlatWord_platWord _) hf m ℓ⟩
    obtain ⟨U, hU, hUM, hP, hc⟩ := h ε hε
    exact ⟨U, hU, hUM, hc, hP⟩
  · intro k _ L hL
    obtain ⟨n, W, f, g, ε₀, hW, hf, hε₀, h⟩ := exists_plat L
    refine ⟨ε₀, fun ε => (hierDatum W ε).picture f g,
      fun i => 2 * (hierDatum W 0).period f i, _, hε₀,
      StrandChord.Plat.isRational_comb_of_exists hKZ hQ W f, fun ε hε => ?_,
      fun m ℓ => tendsto_term hKZ hW hf m ℓ⟩
    obtain ⟨L', hL', hLM, hP, hc⟩ := h ε hε
    exact ⟨L', hL', hLM, hc, hP⟩

end Kontsevich

end

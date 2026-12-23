/-
The width of the framed link of a relative 2-handlebody in standard form.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardLink

/-!
# The width of the standard form

The framed link of a relative 2-handlebody in standard form is made thinner by an isotopy.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsBuiltFrom.eventually_exists_isIsotopic`: a relative
  2-handlebody built from a framed tangle is isotopic to one of any smaller width.
-/

open Set Function Filter Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {a c s m t : ℕ} {k : ℕ → ℕ} {S : FramedTangleB a c}

/-- **The width of the standard form is made smaller by an isotopy.** -/
theorem Handlebody.IsBuiltFrom.eventually_exists_isIsotopic {W : Handlebody s t}
    (h : W.IsBuiltFrom m k S) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ W' : Handlebody s t, W.IsIsotopic W' ∧
      W'.IsBuiltFrom m k S ∧ IsThin ε S ∧ W'.trace = (W'.region.outside : Set Space) ∩
        (lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t W'.height ε) := by
  obtain ⟨δ, hδ, htr⟩ := h.exists_width
  have hh : 2 < S.height + 2 := by linarith [S.height_pos]
  obtain ⟨n, b, hb, hw⟩ := h.isPlaced.exists_isBandFamily hδ hh
  filter_upwards [Ioc_mem_nhdsGT hδ.pos] with ε hε
  obtain ⟨V, L⟩ := W
  obtain rfl : V = standingBase s m t hh := by
    obtain ⟨v, _, H, _, _⟩ := V
    obtain rfl : v = S.height + 2 := h.height_eq
    obtain rfl : H = standingFeet s m := h.handles_eq
    rfl
  have hε' : 0 < ε / δ := div_pos hε.1 hδ.pos
  have hε1 : ε / δ ≤ 1 := (div_le_one hδ.pos).2 hε.2
  have hmul : δ * (ε / δ) = ε := mul_div_cancel₀ _ hδ.pos.ne'
  have hthin := hδ.mono hε.1 hε.2
  have hL : (L : Set _) = bandSet b := by
    refine Region.trace_injective _ (htr.trans ?_)
    have h1 := hw 1 one_pos le_rfl
    rw [thinBand_one, mul_one] at h1
    exact h1.symm
  have h2 := hw _ hε' hε1
  rw [hmul] at h2
  let L' : FramedLink (𝓡 3) (standingBase s m t hh).region.Front :=
    ⟨bandSet (thinBand (ε / δ) b), n, _, hb.thinBand hε' hε1, rfl⟩
  refine ⟨⟨_, L'⟩, Or.inr ⟨L', (FramedLink.bandIsotopic_thinBand hb hε' hε1 hL rfl).isotopic, rfl⟩,
    ⟨h.isPlaced, rfl, rfl, ε, hthin, h2⟩, hthin, h2⟩

end FurtherNotions.RelativeHandlebody

end

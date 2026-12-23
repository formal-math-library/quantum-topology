/-
The strips of thin knots along braid words have unit numbers.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisStrips
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.LongSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ModelCaps
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.RestUnits
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.StepStrips

/-!
# Units for the strips of thin knots

The strips over the short chords of thin knots have unit numbers where the strands are at rest, and
so in all steps.  This is what the relations of a thin knot round the origin need.

## Main result

* `KnotContact.Thin.KnotFamily.exists_hasUnitStrips`
-/

open Filter Set Topology

noncomputable section

namespace KnotContact.Thin.KnotFamily

/-- **The strips over short chords have unit numbers** for all closed words. -/
theorem exists_hasUnitStrips (n : ℕ) {M : ℕ} (hM : n < M) {δ : ℝ} (hδ : δ ∈ Icc (1 / 2) (3 / 2)) :
    ∃ b₀ : ℝ, ∀ b ≥ b₀, ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ T : KnotFamily n M q, T.IsThin δ b ε → T.IsGeneral →
      ∀ β : Blocks n, β.IsClosed M → T.HasUnitStrips β := by
  obtain ⟨b₀, h0⟩ := exists_isUnit_wordTotal n (by omega : 0 < M) hδ
  obtain ⟨b₁, h1⟩ := exists_longSigns n (by omega : 0 < M) hδ
  refine ⟨max b₀ b₁, fun b hb => ?_⟩
  filter_upwards [h0 b ((le_max_left _ _).trans hb), h1 b ((le_max_right _ _).trans hb),
    eventually_exists_strip_rest n hM hδ b] with q h1 h2 h3
  filter_upwards [h1, h2, h3] with ε h1 h2 h3 T hT hg β hβ
  obtain ⟨cap, hcap⟩ := exists_isUniformCapping
  obtain ⟨J, flat, half, h, h4⟩ := h2 T hT hg cap hcap
  obtain ⟨e, he, -⟩ := h3 T hT hg cap hcap ⟨J, flat, half, h, (h4.mono fun j hj β hβ =>
    ⟨fun s i k => hj.1 β hβ s i k false, fun σ i => by
      obtain ⟨k, hk, -⟩ := hj.2
      obtain ⟨κ, hκ⟩ := hk β hβ σ i
      rw [hκ, hκ]⟩).frequently⟩
  choose d hd using fun j => ((h.isDifferential j).isRegular β hβ).exists_isFramedDifferential
  obtain ⟨k, hk⟩ := eventually_atTop.1 (h1 T hT (fun β hβ s => ((hg β hβ).2.2 s).le.trans
    (by norm_num)) h β hβ ((he J flat half h).mono fun j hj s p v hs => by
      rw [hj β hβ s p v hs]
      exact (e p v).isUnit) h.tendsto hd)
  exact ⟨fun j => J (j + k), fun j => d (j + k), h.tendsto.comp (tendsto_add_atTop_nat k),
    fun j => hd _, fun j => hk _ (Nat.le_add_left k j)⟩

end KnotContact.Thin.KnotFamily

end

/-
The zeros of the combing of a turned gluing.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.ChartInclusion
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.TurnedGluing

/-!
# The combing of a turned gluing

The charts at the zeros of the combing of the open book with trivial monodromy are carried to every
turned gluing, and its combing has no other zeros.

## Main results

* `FurtherProofs.KuperbergHennings.TrivialBookDiagram.IsTurnedGluing.exists_frameGradient_ne_zero`
* `FurtherProofs.KuperbergHennings.TrivialBookDiagram.IsTurnedGluing.exists_isBaseChart`
* `FurtherProofs.KuperbergHennings.TrivialBookDiagram.IsTurnedGluing.exists_isIndexTwoChart`
-/

open Set Kuperberg
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergHennings.TrivialBookDiagram

variable {n : ℕ} {D : TrivialBookDiagram n} {Ψ : PageIsotopy n} {ε : ℝ}
  {G : D.space.carrier → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {N : BordismB.ClosedOrientedManifold 3} {j₁ j₂ : D.space.carrier → N.carrier} {k : N.carrier → ℝ}
  {F : (q : N.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) q}

/-- The function of a turned gluing is regular on the surface. -/
theorem IsTurnedGluing.exists_frameGradient_ne_zero (H : D.IsTurnedGluing Ψ ε G N j₁ j₂ k F)
    {q : N.carrier} (hq : k q = 0) : ∃ i, frameGradient F k q i ≠ 0 := by
  have hε := half_pos H.pos
  have hL := H.isLevelGluing
  obtain ⟨y, hy, rfl⟩ := hL.exists_fst q (hq.trans_lt hε)
  obtain ⟨i, hi⟩ := D.regular y ((hL.apply_fst y hy).symm.trans hq)
  refine ⟨i, fun h => hi ((frameGradient_comp
    (isOpen_lt D.contMDiff_level.continuous continuous_const) hL.isLocalDiffeomorphAt_fst
    H.frame_fst hL.contMDiff hL.apply_fst (show y ∈ {y | D.level y < ε / 2} from hy) i).symm.trans
    h)⟩

/-- **The charts at the base points** are carried along. -/
theorem IsTurnedGluing.exists_isBaseChart (H : D.IsTurnedGluing Ψ ε G N j₁ j₂ k F) (i : Fin n) :
    (∃ χ, IsBaseChart N.orientation F k χ ∧ χ 0 = (j₁ ∘ D.lower i) 1) ∧
      ∃ χ, IsBaseChart N.orientation F k χ ∧ χ 0 = (j₂ ∘ D.upper i) 1 := by
  obtain ⟨J, U, hU, hU', hJ, hinj, ho, hF, hk, hJ₁, hJ₂⟩ := H.exists_inclusion
  obtain ⟨χ, hχ, h0, hχU⟩ := D.lower_baseChart i
  obtain ⟨χ', hχ', h0', hχU'⟩ := D.upper_baseChart i
  have hc := H.isLevelGluing.contMDiff
  refine ⟨⟨fun v => J (χ v), isZeroChart_comp hU hJ hinj ho hF hc hk (fun v => hU' (hχU v)) hχ,
    (hJ₁ _ (hU' (hχU 0)) ?_).trans (congrArg j₁ h0)⟩, fun v => J (χ' v),
    isZeroChart_comp hU hJ hinj ho hF hc hk (fun v => hU' (hχU' v)) hχ',
    (hJ₂ _ (hU' (hχU' 0)) ?_).trans (congrArg j₂ h0')⟩
  · rw [h0, D.level_lower]
  · rw [h0', D.level_upper]

/-- **The chart at the singularity of index two** is carried along, and the combing has no other
zeros. -/
theorem IsTurnedGluing.exists_isIndexTwoChart (H : D.IsTurnedGluing Ψ ε G N j₁ j₂ k F) :
    ∃ χ : EuclideanSpace ℝ (Fin 3) → N.carrier, IsIndexTwoChart N.orientation F k χ ∧
      (∀ v ∈ unitDisc, ∀ (i : Fin n) (z : Circle),
        χ v ≠ (j₁ ∘ D.lower i) z ∧ χ v ≠ (j₂ ∘ D.upper i) z) ∧
      ∀ q, k q = 0 → IsCombingZero F k q →
        (∃ i, q = (j₁ ∘ D.lower i) 1) ∨ (∃ j, q = (j₂ ∘ D.upper j) 1) ∨ q ∈ χ '' unitDisc := by
  have hε := half_pos H.pos
  have hL := H.isLevelGluing
  obtain ⟨J, U, hU, hU', hJ, hinj, ho, hF, hk, hJ₁, hJ₂⟩ := H.exists_inclusion
  have hχU : ∀ v, D.chart v ∈ U := fun v => hU' (D.chart_notMem v)
  have hlev : ∀ v ∈ unitDisc, D.level (D.chart v) = 0 := fun v hv => by
    rw [← sign_eq_zero_iff, D.isIndexTwoChart.1.2.2.2 v, hv.1, sign_zero]
  obtain ⟨χu, χl, hu, hl, hup, hdown, heq, hpU⟩ := D.exists_pair
  refine ⟨fun v => J (D.chart v), isIndexTwoChart_comp hU hJ hinj ho hF hL.contMDiff hk hχU
    D.isIndexTwoChart ⟨χu, χl, hu, hl, hup, hdown, heq,
      fun v => ⟨hU' (hpU v).1, hU' (hpU v).2⟩⟩, fun v hv i z => ⟨fun he => ?_, fun he => ?_⟩,
    fun q hq hz => ?_⟩
  · exact (D.chart_ne v hv.2 i z).1 (hL.injOn_fst (by simpa [hlev v hv] using H.pos)
      (by simpa [D.level_lower] using H.pos) ((hJ₁ _ (hχU v) (hlev v hv).le).symm.trans he))
  · exact (D.chart_ne v hv.2 i z).2 (hL.injOn_snd (by simpa [hlev v hv] using H.pos)
      (by simpa [D.level_upper] using H.pos) ((hJ₂ _ (hχU v) (hlev v hv).ge).symm.trans he))
  · obtain ⟨y, hy, rfl⟩ := hL.exists_fst q (hq.trans_lt hε)
    have h0 : D.level y = 0 := (hL.apply_fst y hy).symm.trans hq
    rcases D.combing_zero y h0 ((isCombingZero_comp_iff
      (isOpen_lt D.contMDiff_level.continuous continuous_const) hL.isLocalDiffeomorphAt_fst
      H.frame_fst hL.contMDiff hL.apply_fst (show y ∈ {y | D.level y < ε / 2} from hy)).1 hz) with
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨v, hv, rfl⟩
    · exact .inl ⟨i, rfl⟩
    · obtain ⟨χ, -, hχ0, hχ⟩ := D.upper_baseChart i
      have h1 : D.upper i 1 ∈ U := hχ0 ▸ hU' (hχ 0)
      exact .inr (.inl ⟨i, (hJ₁ _ h1 h0.le).symm.trans (hJ₂ _ h1 h0.ge)⟩)
    · exact .inr (.inr ⟨v, hv, hJ₁ _ (hχU v) h0.le⟩)

end FurtherProofs.KuperbergHennings.TrivialBookDiagram

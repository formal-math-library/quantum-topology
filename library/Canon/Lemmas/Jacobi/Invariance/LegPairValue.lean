/-
The value of the face where two neighbouring legs run together.
-/
import Canon.Lemmas.Jacobi.Invariance.MergedIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The value of the face of two legs

Among at least three legs the weight of the cyclic order is the indicator of a positive offset of
the second leg times the weight of the merged legs, so the value of the face is the integral of
`1 / τ` over `(1, e)`, which is one, times the integral on the merged configurations.

## Main results

* `Jacobi.Invariance.faceValue_legPair`

This file contains lemmas and auxiliary definitions only.
-/

open Set MeasureTheory
open scoped ContDiff Classical

noncomputable section

namespace Jacobi.Invariance

open Diagram
open Convergence (Config)

variable {t m : ℕ} (q : Fin (m + 2)) (l : Fin (m + 1)) {Γ : CurveFamily} {u₀ : ℝ}

namespace Face

/-- The points of the face of two legs: a nonzero offset and distinct places. -/
theorem mem_domain_legPair {c : Config t (m + 2)} :
    c ∈ (legPair q).domain (Γ.curve u₀) ↔
      c.1 q ≠ 0 ∧ Function.Injective (knotPosition (Γ.curve u₀) (dropLeg q l c)) := by
  have hmov : Sum.inr q ∈ (legPair (t := t) q).moving := (mem_legPair_moving q).2 rfl
  have hanch : Sum.inr (q - 1) ∉ (legPair (t := t) q).moving := fun h =>
    sub_one_ne q (Sum.inr_injective ((mem_legPair_moving q).1 h))
  have hscreen : InjOn ((legPair q).screen (Γ.curve u₀) c) (legPair (t := t) q).A ↔
      c.1 q ≠ 0 := by
    constructor
    · intro h h0
      refine sub_one_ne q (Sum.inr_injective (h ((mem_legPair q).2 (Or.inl rfl))
        ((mem_legPair q).2 (Or.inr rfl)) ?_))
      simp [screen, hmov, hanch, h0]
    · intro h a ha b hb hab
      rcases (mem_legPair q).1 ha with rfl | rfl <;> rcases (mem_legPair q).1 hb with rfl | rfl
      · rfl
      · refine absurd (Eq.symm ?_) (smul_ne_zero h (Γ.immersion u₀ ((legPair q).baseParam c)))
        simpa [screen, hmov, hanch] using hab
      · refine absurd ?_ (smul_ne_zero h (Γ.immersion u₀ ((legPair q).baseParam c)))
        simpa [screen, hmov, hanch] using hab
      · rfl
  refine and_congr hscreen ⟨fun h => fun a b hab => ?_, fun h a b hab => ?_⟩
  · set lift : Fin t ⊕ Fin (m + 1) → Fin t ⊕ Fin (m + 2) :=
      Sum.map id fun j => ((legShift q l).symm j).1
    have hlift : ∀ x, mergeVertex q l (lift x) = x := by
      rintro (x | j)
      · rfl
      · simp [lift, mergeVertex, mergeLeg_of_ne q l ((legShift q l).symm j).2]
    have hne : ∀ x, lift x ≠ Sum.inr q := by
      rintro (x | j)
      · exact Sum.inl_ne_inr
      · exact fun e => ((legShift q l).symm j).2 (Sum.inr_injective e)
    have heq : lift a = lift b := by
      rcases h (lift a) (lift b) (by simpa [collapsed_legPair q l, hlift] using hab) with e | e
      · exact e
      · rw [((mem_legPair q).1 e.1).resolve_right (hne a),
          ((mem_legPair q).1 e.2).resolve_right (hne b)]
    rw [← hlift a, heq, hlift]
  · rw [collapsed_legPair q l, collapsed_legPair q l] at hab
    have e := h hab
    rcases a with a | a <;> rcases b with b | b <;> simp only [mergeVertex, Sum.map_inl,
      Sum.map_inr, id_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
    · exact Or.inl (congrArg Sum.inl e)
    · rcases (mergeLeg_eq_iff q l).1 e with e | ⟨ha, hb⟩
      · exact Or.inl (congrArg Sum.inr e)
      · exact Or.inr ⟨by simpa [mem_legPair] using ha, by simpa [mem_legPair] using hb⟩

/-- The logarithm of the offset is a gauge of the face of two legs. -/
theorem isGauge_legGauge (Γ : CurveFamily) (u₀ : ℝ) :
    (legPair (t := t) q).IsGauge (Γ.curve u₀) (legGauge q) where
  smooth c hc :=
    (((contDiff_apply ℝ ℝ q).comp contDiff_fst).contDiffAt).log
      ((mem_domain_legPair q 0).1 hc).1
  scale c hc μ hμ := by
    show Real.log (((legPair q).scale μ c).1 q) = Real.log (c.1 q) + Real.log μ
    rw [show ((legPair q).scale μ c).1 q = μ * c.1 q by simp [scale, mem_legPair_moving],
      Real.log_mul hμ.ne' ((mem_domain_legPair q 0).1 hc).1, add_comm]

/-- The representatives of the face of two legs with a positive offset. -/
theorem window_legPair_inter :
    (legPair (t := t) q).window (Γ.curve u₀) (legGauge q) ∩ {c | 0 < c.1 q} =
      {c | c.1 q ∈ Ioo 1 (Real.exp 1) ∧ dropLeg q l c ∈ knotTupleDomain (Γ.curve u₀)} := by
  ext c
  have hlog : 0 < c.1 q → (legGauge q c ∈ Ioo 0 1 ↔ c.1 q ∈ Ioo 1 (Real.exp 1)) := fun h => by
    simp only [legGauge, mem_Ioo, Real.log_pos_iff h.le, Real.log_lt_iff_lt_exp h]
  have hper : (∀ a, Sum.inr a ∉ (legPair (t := t) q).moving → c.1 a ∈ Ico 0 (2 * Real.pi)) ↔
      ∀ j, (dropLeg q l c).1 j ∈ Ico 0 (2 * Real.pi) := by
    simp only [mem_legPair_moving, Sum.inr.injEq, dropLeg_fst]
    refine ⟨fun h j => h _ ((legShift q l).symm j).2, fun h a ha => ?_⟩
    simpa using h (legShift q l ⟨a, ha⟩)
  simp only [window, knotTupleDomain, mem_inter_iff, mem_ofPred_eq, hper, mem_domain_legPair q l]
  exact ⟨fun h => ⟨(hlog h.2).1 h.1.2.2, h.1.2.1, h.1.1.2⟩,
    fun h => have h0 : 0 < c.1 q := zero_lt_one.trans h.1.1
      ⟨⟨⟨h0.ne', h.2.2⟩, h.2.1, (hlog h0).2 h.1⟩, h0⟩⟩

end Face

/-- The offset of a leg and the configuration of the other legs keep the volume. -/
theorem exists_dropLegEquiv : ∃ Φ : Config t (m + 2) ≃ᵐ ℝ × Config t (m + 1),
    MeasurePreserving Φ ∧ ∀ c, Φ c = (c.1 q, dropLeg q l c) := by
  set σ : Fin (m + 1) ≃ Fin (m + 1) :=
    (legShift q l).symm.trans (finSuccAboveEquiv q).symm
  refine ⟨(((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) q).trans
      ((MeasurableEquiv.refl ℝ).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm))).prodCongr
      (MeasurableEquiv.refl _)).trans MeasurableEquiv.prodAssoc,
    ((((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) q).trans
      ((MeasurePreserving.id volume).prod
        (volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm))).prod
      (MeasurePreserving.id volume)).trans (measurePreserving_prodAssoc volume volume volume)),
    fun c => Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_)⟩
  · simp [MeasurableEquiv.prodAssoc, MeasurableEquiv.prodCongr, MeasurableEquiv.piFinSuccAbove]
  · have h : q.succAbove (σ j) = ((legShift q l).symm j).1 := by
      exact congrArg Subtype.val ((finSuccAboveEquiv q).apply_symm_apply _)
    rw [dropLeg_fst, ← h]
    simp [MeasurableEquiv.prodAssoc, MeasurableEquiv.prodCongr, MeasurableEquiv.piFinSuccAbove,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, Fin.removeNth]
  · simp [MeasurableEquiv.prodAssoc, MeasurableEquiv.prodCongr, dropLeg_snd]

/-- **The value of the face where two neighbouring legs run together**, among at least three. -/
theorem faceValue_legPair (V : Variation Γ u₀) (hm : 1 ≤ m)
    {R : Diagram (Fin t) (Fin (m + 2))} (hR : R.IsLoopFree)
    (hne : R.pair (Sum.inr (q - 1)) ≠ Sum.inr q) :
    faceValue V R (cyclicWeight (m + 2)) (Face.legPair q).A = mergedIntegral q l V R := by
  set F := Face.legPair (t := t) q with hF
  set hT := isEdgeDirection_edgeTails R
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_dropLegEquiv (t := t) q l
  have hA : ∀ a, Sum.inr a ∈ F.A ↔ a = q - 1 ∨ a = q := fun a => by
    simp [F, Face.mem_legPair]
  have hW : MeasurableSet (F.window (Γ.curve u₀) (Face.legGauge q)) :=
    Face.measurableSet_window (F.isOpen_domain Γ u₀) (Face.isGauge_legGauge q Γ u₀)
  have hP : MeasurableSet {c : Config t (m + 2) | 0 < c.1 q} :=
    measurableSet_lt measurable_const ((measurable_pi_apply q).comp measurable_fst)
  have hint : ∫ τ in Ioo (1 : ℝ) (Real.exp 1), τ⁻¹ = 1 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
      (Real.one_le_exp zero_le_one), integral_inv_of_pos one_pos (Real.exp_pos 1), div_one,
      Real.log_exp]
  set g : ℝ × Config t (m + 1) → ℝ :=
    fun z => z.1⁻¹ * (cyclicWeight (m + 1) z.2.1 * mergedForm q l V R hT z.2) with hg
  rw [faceValue_eq V hR (isSectorWeight_cyclicWeight Γ u₀ t (m + 2)) F
    (Face.isGauge_legGauge q Γ u₀) (F.hasWeight_cyclicFaceWeight _) hT]
  calc ∫ c in F.window (Γ.curve u₀) (Face.legGauge q),
          F.cyclicFaceWeight c * F.density V R hT (Face.legGauge q) c
      = ∫ c in F.window (Γ.curve u₀) (Face.legGauge q),
          {c : Config t (m + 2) | 0 < c.1 q}.indicator (fun c => g (Φ c)) c := by
        refine setIntegral_congr_fun hW fun c hc => ?_
        rw [Face.cyclicFaceWeight_legPair hm hA rfl hc.1 l,
          Face.density_legPair q l V R hne hT c ((Face.mem_domain_legPair q l).1 hc.1).1]
        by_cases h : 0 < c.1 q <;> simp [h, hg, hΦe, ← dropLeg_fst, mul_left_comm]
    _ = ∫ c in Φ ⁻¹' Ioo 1 (Real.exp 1) ×ˢ knotTupleDomain (Γ.curve u₀), g (Φ c) := by
        rw [setIntegral_indicator hP, hF, Face.window_legPair_inter q l]
        congr 2
        ext c
        simp [hΦe]
    _ = ∫ z in Ioo 1 (Real.exp 1) ×ˢ knotTupleDomain (Γ.curve u₀), g z :=
        hΦ.setIntegral_preimage_emb Φ.measurableEmbedding _ _
    _ = mergedIntegral q l V R := by
        rw [Measure.volume_eq_prod]
        refine (setIntegral_prod_mul (fun τ : ℝ => τ⁻¹)
          (fun z : Config t (m + 1) => cyclicWeight (m + 1) z.1 * mergedForm q l V R hT z)
          _ _).trans ?_
        rw [hint, one_mul, mergedIntegral]

end Jacobi.Invariance

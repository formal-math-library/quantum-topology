/-
Inner limits over four-orbifolds whose ends begin later or have another order.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.InnerLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Reindexed
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.AttachedCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateEnds

/-!
# Inner limits for other ends

Solutions up to later and later times on the ends of a four-orbifold may have limits without
bubbles.  This does not depend on the order of the ends, and it holds for later ends as well.

## Main results

* `FurtherProofs.Orbifold.Family.HasInnerLimits.of_isReindexed`: ends in another order.
* `FurtherProofs.Orbifold.Family.HasInnerLimits.late`: later ends.
-/

open scoped Topology ENNReal NNReal
open Set MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Family.HasInnerLimits

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ κ' : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {N' : κ' → SliceDatum J} {ε' : κ' → ℝ} {W : F.Ends N ε} {W' : F.Ends N' ε'} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {U : Set Λ} {ν : ℕ}

/-- Fewer parameters. -/
theorem mono (hP : P.HasInnerLimits W U ν) {V : Set Λ} (h : V ⊆ U) : P.HasInnerLimits W V ν :=
  fun _ l _ _ _ _ _ _ hl => hP l (h hl)

/-- **Ends in another order.** -/
theorem of_isReindexed (hP : P.HasInnerLimits W U ν) {e : κ' ≃ κ} (h : W'.IsReindexed W e) :
    P.HasInnerLimits W' U ν := by
  refine h.elim (motive := fun W' => P.HasInnerLimits W' U ν) ?_
  intro ι l z t l₀ u q c₀ hl₀ hl hz h0 hq h₀
  obtain ⟨u, rfl⟩ : ∃ v : ∀ k, (N k).CriticalClass, u = fun k => v (e k) :=
    ⟨e.piCongrLeft (fun k => (N k).CriticalClass) u, funext fun k =>
      (e.piCongrLeft_apply_apply (fun k => (N k).CriticalClass) u k).symm⟩
  refine (hP l (c₀ := fun x => c₀ fun k => x (e k)) hl₀ hl hz h0 ⟨⟨hq.tendsto,
    hq.exists_lintegral_le, hq.exists_lintegral_lt_le⟩, fun hδ => (hq.exists_isNear hδ).imp
      fun R hR => hR.mono fun n hn => e.surjective.forall.2 hn, hq.tendsto_charge⟩
    fun x A R C hA hb hC hx => h₀ hA hb hC fun k => hx (e k)).imp_left fun ⟨B, hB⟩ => ⟨B, ?_⟩
  exact ⟨hB.tendsto_fst, hB.isField, hB.equation_eq_zero,
    ((W.isReindexed_comp e).withLimits_eq fun _ => .rfl).superset hB.mem_withLimits, hB.integrable,
    hB.tendsto_charge, fun hδ => (hB.exists_isNear hδ).imp fun R hR => hR.mono fun n hn k => hn _,
    hB.exists_isClose⟩

/-- **One end first.** -/
theorem split (hP : P.HasInnerLimits W U ν) (k : κ) {σ : ℝ} (hσ : ε k = σ) :
    P.HasInnerLimits (W.split k hσ) U ν := by
  classical
  subst hσ
  refine hP.of_isReindexed (e := ((Equiv.ofUnique (Fin 1) {j // j = k}).sumCongr
    (.refl {j // j ≠ k})).trans (Equiv.sumCompl (· = k))) ⟨?_, ?_, rfl, ?_⟩
  · rintro (i | i) <;> rfl
  · rintro (i | i) <;> rfl
  · rintro (i | i) <;> rfl

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The density of the energy, for later ends. -/
private theorem endDensity_le {R : ℝ} (hR : 0 ≤ R) (A : M → FormSpace) (x : M) :
    F.endDensity W.time A x ≤ F.endDensity (W.late hR).time A x := by
  rcases lt_or_ge 0 ((W.late hR).time x) with h | h
  · have h1 : 0 < W.time x := hR.trans_lt (sub_pos.1 h)
    rw [QuaternionBundle.endDensity, QuaternionBundle.endDensity, if_pos h, if_pos h1]
  · refine ((F.isEnergyPart_endDensity W.time).le A x).trans_eq ?_
    rw [QuaternionBundle.endDensity, if_neg h.not_gt]

variable [Finite κ]

/-- **Later ends.** -/
theorem late (hP : P.HasInnerLimits W U ν) {R : ℝ} (hR : 0 ≤ R) :
    P.HasInnerLimits (W.late hR) U ν := by
  intro ι l z t l₀ u q c₀ hl₀ hl hz h0 hq h₀
  have hs (s : ℝ) : {x | (W.late hR).time x ≤ s} = {x | W.time x ≤ s + R} :=
    Set.ext fun x => (sub_le_iff_le_add : W.time x - R ≤ s ↔ _)
  have hε (k : κ) (r : ℝ) : ε k * (r + ε k * R) = ε k * r + R := by
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
  have hm (A : M → FormSpace) (S : Set M) : ∫⁻ x in S, F.endDensity W.time A x ∂T.volume ≤
      ∫⁻ x in S, F.endDensity (W.late hR).time A x ∂T.volume :=
    lintegral_mono fun x => endDensity_le hR A x
  have h1 : W.IsNearUntil l (fun n => (z n).2) (fun n => t n + R) u q := by
    refine ⟨⟨tendsto_atTop_add_const_right _ _ hq.tendsto, ?_, fun hδ => ?_⟩, fun hδ => ?_, ?_⟩
    · obtain ⟨C, hC⟩ := hq.exists_lintegral_le
      exact ⟨C, hC.mono fun n hn => (hm _ _).trans (hs _ ▸ hn)⟩
    · obtain ⟨R₁, hR₁⟩ := hq.exists_lintegral_lt_le hδ
      refine ⟨R₁ + R, fun r => (hR₁ r).mono fun n hn => (hm _ _).trans (Eq.trans_le ?_ hn)⟩
      have h1 : {x | R₁ + R < W.time x ∧ W.time x < t n + R + r} =
          {x | R₁ < (W.late hR).time x ∧ (W.late hR).time x < t n + r} := Set.ext fun x => by
        simp only [W.time_late, mem_ofPred_eq, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
          add_right_comm]
      rw [h1]
    · obtain ⟨R₁, hR₁⟩ := hq.exists_isNear hδ
      refine ⟨R₁ + R, hR₁.mono fun n hn k r hr hr' => ?_⟩
      have h2 := hε k (r - ε k * R)
      rw [sub_add_cancel] at h2
      have h3 := hn k (r - ε k * R) (by linarith) (by linarith)
      change (N k).IsNear _ ((W.toEnd k).slice _ (r - ε k * R + ε k * R)) _ at h3
      rwa [sub_add_cancel] at h3
    · simpa only [hs] using hq.tendsto_charge
  have h2 : W.HasIndices P.fixedTerm c₀ := fun x A R₁ C hA hb hC hx =>
    h₀ (x := x) (R := R₁) hA hb hC fun k => (hx k).imp fun b hb => ⟨hb.1, fun s y hs =>
      hb.2 (s + ε k * R) y (lt_of_lt_of_le hs ((le_add_of_nonneg_right hR).trans_eq (hε k s).symm))⟩
  refine (hP l hl₀ hl hz (fun r => (h0 r).mono fun n hn x hx => hn x ?_) h1 h2).imp_left
    fun ⟨B, hB⟩ => ⟨B, ?_⟩
  · rw [W.time_late]
    linarith
  · refine ⟨hB.tendsto_fst, hB.isField, hB.equation_eq_zero,
      ((W.isShift_late hR).withLimits_eq u).superset hB.mem_withLimits, hB.integrable, ?_,
      fun hδ => ?_, fun hm hδ => (hB.exists_isClose hm hδ).mono fun n ⟨A, hA, h, hg⟩ => ⟨A, hA,
        fun x hx => h x (sub_le_iff_le_add.1 hx), hg⟩⟩
    · simpa only [hs] using hB.tendsto_charge
    · obtain ⟨R₁, hR₁⟩ := hB.exists_isNear hδ
      refine ⟨R₁, hR₁.mono fun n hn k r hr hr' => hn k (r + ε k * R) ?_ ?_⟩
      · rw [hε]
        linarith
      · rw [hε]
        linarith

end FurtherProofs.Orbifold.Family.HasInnerLimits

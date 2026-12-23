/-
Paths between metrics and terms of equations over an orbifold, along a line of metrics.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.MetricFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Pasted

/-!
# Paths along lines of metrics over orbifolds

Two families of metrics and terms are given, with one parameter each.  If the metrics for the
parameter zero are joined by a straight line, then there is one family which is first the one and
then the other.  In between the terms of the first family are switched off, then the metric moves,
and then the terms of the second family are switched on.

## Main result

* `FurtherProofs.Orbifold.Family.exists_path_of_line`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open Real (smoothTransition)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Family

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {Q : Perturbation F} {P₀ P₁ : Family F ℝ}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

private theorem smoothTransition_mem (t : ℝ) : smoothTransition t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg t, smoothTransition.le_one t⟩

/-- The terms of a family are switched off with a function of the parameter. -/
private theorem exists_switched {P : Family F ℝ} (hP : P.IsOver W Q) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ t, χ t ∈ Icc (0 : ℝ) 1) :
    ∃ R : Family F ℝ, R.IsOver W Q ∧ ∀ t, R.metric t = P.metric t ∧
      ∀ A x, R.term t A x = Q.toFun A x + χ t • (P.term t A x - Q.toFun A x) := by
  obtain ⟨R, hR, -, -, h⟩ := IsIn.exists_shrunk (𝒟 := univ) ⟨hP, fun _ => mem_univ _⟩
    ⟨fun _ _ _ => mem_univ _, fun _ _ _ => mem_univ _⟩ (θ := fun _ => 1) contDiff_const
      (fun _ => ⟨zero_le_one, le_rfl⟩) hχ hχ1 fun _ => .inl rfl
  refine ⟨R, hR.toIsOver, fun t => ⟨MetricFrame.Stretch.ext (funext fun x => ?_), (h t).2⟩⟩
  rw [(h t).1, sub_self, zero_smul, one_smul, zero_add]

/-- **A line of metrics** as a family. -/
private theorem exists_line (h₀ : P₀.IsOver W Q) (h₁ : P₁.IsOver W Q)
    (hst : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x,
      IsStraight ((1 - c) • (P₀.metric 0).toFun x + c • (P₁.metric 0).toFun x)) :
    ∃ R : Family F ℝ, R.IsOver W Q ∧ ∀ t, R.term t = Q.toFun ∧ ∀ x, (R.metric t).toFun x =
      (1 - smoothTransition t) • (P₀.metric 0).toFun x +
        smoothTransition t • (P₁.metric 0).toFun x := by
  let G (t : ℝ) : T.Stretch := .line (P₀.metric 0) (P₁.metric 0) (smoothTransition t) fun x =>
    (hst _ (smoothTransition_mem t) x).det_pos
  have hG {t : ℝ} {x : M} (h : (P₀.metric 0).toFun x = 1) (h' : (P₁.metric 0).toFun x = 1) :
      (G t).toFun x = 1 := by
    change (1 - smoothTransition t) • (P₀.metric 0).toFun x +
      smoothTransition t • (P₁.metric 0).toFun x = 1
    rw [h, h', ← add_smul, sub_add_cancel, one_smul]
  obtain ⟨R, hRQ, -, hRI, hR⟩ := exists_of_metrics Q ((MetricFrame.isSmoothFamily_const _).line
    (MetricFrame.isSmoothFamily_const _) smoothTransition.contDiff fun t x =>
      (hst _ (smoothTransition_mem t) x).det_pos) (P₀.isCompact_core.union P₁.isCompact_core)
        fun t x hx => hG (t := t) (P₀.metric_eq_one 0 fun h => hx (.inl h))
          (P₁.metric_eq_one 0 fun h => hx (.inr h))
  refine ⟨R, ⟨⟨fun t x => ?_, ?_, ?_⟩, hRQ, fun t x hx => ?_⟩, fun t => ⟨(hR t).2, fun x => ?_⟩⟩
  · exact (hR t).1 ▸ hst _ (smoothTransition_mem t) x
  · have h1 := h₀.isAdapted
    rwa [IsAdapted, h₀.fixedTerm_eq, ← hRQ] at h1
  · obtain ⟨r, h1, -⟩ := h₀.exists_isLocalOver
    rw [h₀.fixedTerm_eq, ← hRQ] at h1
    exact ⟨r, h1, hRI.elim⟩
  · filter_upwards [h₀.eventually_eq_one 0 hx, h₁.eventually_eq_one 0 hx] with y h2 h3
    exact (hR t).1 ▸ hG (t := t) h2 h3
  · rw [(hR t).1]
    rfl

/-- **Paths along a line of metrics.**  Up to the parameter zero the path is the first family, and
then it leads to the second one. -/
theorem exists_path_of_line (h₀ : P₀.IsIn W Q 𝒟) (hc₀ : ∀ t ≥ 0, P₀.AgreesAt t P₀ 0)
    (h₁ : P₁.IsIn W Q 𝒟) (hc₁ : ∀ t ≤ 0, P₁.AgreesAt t P₁ 0)
    (hst : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x,
      IsStraight ((1 - c) • (P₀.metric 0).toFun x + c • (P₁.metric 0).toFun x))
    (hs₀ : ∀ c ∈ Icc (0 : ℝ) 1, ∀ τ : (M → FormSpace) → M → FormSpace,
      (∀ A x, τ A x = Q.toFun A x + c • (P₀.term 0 A x - Q.toFun A x)) → (P₀.metric 0, τ) ∈ 𝒟)
    (hs₁ : ∀ c ∈ Icc (0 : ℝ) 1, ∀ τ : (M → FormSpace) → M → FormSpace,
      (∀ A x, τ A x = Q.toFun A x + c • (P₁.term 0 A x - Q.toFun A x)) → (P₁.metric 0, τ) ∈ 𝒟)
    (hl : ∀ c ∈ Icc (0 : ℝ) 1, ∀ G : T.Stretch, (∀ x, G.toFun x =
      (1 - c) • (P₀.metric 0).toFun x + c • (P₁.metric 0).toFun x) → (G, Q.toFun) ∈ 𝒟) :
    ∃ P : Family F ℝ, P.IsIn W Q 𝒟 ∧ (∀ t ≤ 1, P.AgreesAt t P₀ t) ∧
      ∀ t ≥ 11, P.AgreesAt t P₁ (t - 12) := by
  have hT (a : ℝ) : ContDiff ℝ ∞ fun t => smoothTransition (t - a) :=
    smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have h01 (t : ℝ) : 1 - smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (smoothTransition_mem t).2, sub_le_self _ (smoothTransition_mem t).1⟩
  obtain ⟨A, hA, hA'⟩ := exists_switched h₀.toIsOver (contDiff_const.sub (hT 1))
    fun t => h01 (t - 1)
  obtain ⟨L, hL, hL'⟩ := exists_line h₀.toIsOver h₁.toIsOver hst
  obtain ⟨B, hB, hB'⟩ := exists_switched (h₁.toIsOver.comp (contDiff_id.sub
    (contDiff_const (c := (12 : ℝ))))) (hT 9) fun t => smoothTransition_mem (t - 9)
  -- the three parts
  have a1 {t : ℝ} (ht : t ≤ 1) : A.AgreesAt t P₀ t := ⟨(hA' t).1, funext₂ fun a x => by
    rw [(hA' t).2, smoothTransition.zero_of_nonpos (sub_nonpos.2 ht), sub_zero, one_smul,
      add_sub_cancel]⟩
  have a2 {t : ℝ} (ht : 2 ≤ t) : A.metric t = P₀.metric 0 ∧ A.term t = Q.toFun :=
    ⟨(hA' t).1.trans (hc₀ t (by linarith)).1, funext₂ fun a x => by
      rw [(hA' t).2, smoothTransition.one_of_one_le (by linarith), sub_self, zero_smul, add_zero]⟩
  have l1 {t : ℝ} (ht : t ≤ 0) : L.metric t = P₀.metric 0 :=
    MetricFrame.Stretch.ext (funext fun x => by
      rw [(hL' t).2, smoothTransition.zero_of_nonpos ht, sub_zero, one_smul, zero_smul, add_zero])
  have l2 {t : ℝ} (ht : 1 ≤ t) : L.metric t = P₁.metric 0 :=
    MetricFrame.Stretch.ext (funext fun x => by
      rw [(hL' t).2, smoothTransition.one_of_one_le ht, sub_self, one_smul, zero_smul, zero_add])
  have b1 {t : ℝ} (ht : t ≤ 9) : B.metric t = P₁.metric 0 ∧ B.term t = Q.toFun :=
    ⟨(hB' t).1.trans (hc₁ _ (show t - 12 ≤ 0 by linarith)).1, funext₂ fun a x => by
      rw [(hB' t).2, smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero]⟩
  have b2 {t : ℝ} (ht : 10 ≤ t) : B.AgreesAt t P₁ (t - 12) := ⟨(hB' t).1, funext₂ fun a x => by
    rw [(hB' t).2, smoothTransition.one_of_one_le (by linarith), one_smul, add_sub_cancel]
    rfl⟩
  have hA₁ : A.IsIn W Q 𝒟 := ⟨hA, fun t => by
    rcases le_total t 0 with ht | ht
    · exact (a1 (by linarith)).mem (h₀.mem t)
    · refine ((hA' t).1.trans (hc₀ t ht).1) ▸ hs₀ _ (h01 (t - 1)) _ fun a x => ?_
      rw [(hA' t).2, (hc₀ t ht).2]⟩
  have hB₁ : B.IsIn W Q 𝒟 := ⟨hB, fun t => by
    rcases le_total t 12 with ht | ht
    · have h1 := hc₁ (t - 12) (by linarith)
      refine ((hB' t).1.trans h1.1) ▸ hs₁ _ (smoothTransition_mem (t - 9)) _ fun a x => ?_
      rw [(hB' t).2, ← h1.2]
      rfl
    · exact (b2 (by linarith)).mem (h₁.mem _)⟩
  have hL₁ : L.IsIn W Q 𝒟 := ⟨hL, fun t => (hL' t).1 ▸ hl _ (smoothTransition_mem t) _ (hL' t).2⟩
  have hs (a : ℝ) : ContDiff ℝ ∞ fun t : ℝ => t - a := contDiff_id.sub contDiff_const
  obtain ⟨R, hR, h2, h3⟩ := exists_pasted hA₁ (hL₁.comp (hs 5)) (hs (7 / 2)) fun t ht => by
    rw [abs_lt] at ht
    have h4 := a2 (t := t) (by linarith [ht.1])
    exact ⟨h4.1.trans (l1 (by linarith [ht.2])).symm, h4.2.trans (hL' _).1.symm⟩
  obtain ⟨P, hP, h4, h5⟩ := exists_pasted hR hB₁ (hs (15 / 2)) fun t ht => by
    rw [abs_lt] at ht
    have h6 := b1 (t := t) (by linarith [ht.2])
    refine (h3 t (by linarith [ht.1])).trans ⟨?_, (hL' _).1.trans h6.2.symm⟩
    exact (l2 (by linarith [ht.1])).trans h6.1.symm
  exact ⟨P, hP, fun t ht => (h4 t (by linarith)).trans ((h2 t (by linarith)).trans (a1 ht)),
    fun t ht => (h5 t (by linarith)).trans (b2 (by linarith))⟩

end FurtherProofs.Orbifold.Family

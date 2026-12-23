/-
The charge bounds the energy of solutions on four-manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckChain
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckHalves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.PartEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Stretching

/-!
# The energy of solutions on manifolds with long necks

The charge of a solution bounds its energies on both halves, up to the other end of the neck.  The
bounds do not depend on the length of the neck.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.lintegral_le`: one four-manifold.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_lintegral_le`: families of equations
  on longer and longer necks.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace lateTime_lt_iff)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

/-- Integrals over finite unions. -/
private theorem lintegral_iUnion_le_card {α X : Type*} [Fintype α] [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ≥0∞} {S : α → Set X} {q : ℝ≥0∞} (h : ∀ k, ∫⁻ x in S k, f x ∂μ ≤ q) :
    ∫⁻ x in ⋃ k, S k, f x ∂μ ≤ Fintype.card α * q :=
  (lintegral_iUnion_le _ _).trans ((tsum_fintype _).trans_le
    ((Finset.sum_le_card_nsmul _ _ _ fun k _ => h k).trans_eq (nsmul_eq_mul _ _)))

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {σ : ℝ} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁}

section Half

variable {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L] [IsManifold I₁ ∞ L]
  [MeasurableSpace L] [BorelSpace L] {T : MetricFrame I₁ L 4} {F : QuaternionBundle T} {s : L → ℝ}
  [Fintype η] [Fintype κ]

/-- Integrals over one half: a compact part, the other ends and the necks. -/
private theorem lintegral_lt_le {W : F.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
    (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s) {f : L → ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) {C q q' : ℝ≥0∞} (h1 : ∫⁻ x in {x | W.time x ≤ a}, f x ∂T.volume ≤ C * q)
    (h2 : ∀ k, ∫⁻ x in {x | a < W.time x} ∩ (W.endAt (.inr k)).map.target, f x ∂T.volume ≤ q)
    (h3 : ∀ k, ∫⁻ x in {x | a < W.time x ∧ W.time x ≤ b + 3} ∩ (W.endAt (.inl k)).map.target, f x
      ∂T.volume ≤ q' * q) :
    ∫⁻ x in {x | s x < b}, f x ∂T.volume ≤ (C + Fintype.card κ + Fintype.card η * q') * q := by
  have h (x : L) (hx : s x < b) : x ∈ ({x | W.time x ≤ a} ∪
      ⋃ k, {x | a < W.time x} ∩ (W.endAt (.inr k)).map.target) ∪
        ⋃ k, {x | a < W.time x ∧ W.time x ≤ b + 3} ∩ (W.endAt (.inl k)).map.target := by
    rcases le_or_gt (W.time x) a with h1 | h1
    · exact .inl (.inl h1)
    obtain ⟨k, hk⟩ := mem_iUnion.1 (W.isEndSystem.iUnion_target.ge (ha.trans_lt h1))
    rcases k with k | k
    · refine .inr (mem_iUnion.2 ⟨k, ⟨h1, ?_⟩, hk⟩)
      obtain ⟨p, hp, rfl⟩ := (W.endAt (.inl k)).map.image_source_eq_target.ge hk
      have h2 : W.time ((W.endAt (.inl k)).map p) = σ * p.1 := W.isEndSystem.apply_map (.inl k) p hp
      have h3 : 0 < σ * p.1 := ((W.endAt (.inl k)).mem_source_map p).1 hp
      rw [hs.apply_inl k h3, lateTime_lt_iff hb] at hx
      linarith
    · exact .inl (.inr (mem_iUnion.2 ⟨k, h1, hk⟩))
  rw [add_mul, add_mul, mul_assoc]
  exact (lintegral_mono_set h).trans ((lintegral_union_le _ _ _).trans (add_le_add
    ((lintegral_union_le _ _ _).trans (add_le_add h1 (lintegral_iUnion_le_card h2)))
      (lintegral_iUnion_le_card h3)))

omit [Fintype η] [Fintype κ] in
/-- The energy on a compact part. -/
private theorem lintegral_le_mul [I₁.Boundaryless] [T2Space L] (W : F.Ends N ε) {A : L → FormSpace}
    (hA : F.IsConnection A) {a m q : ℝ} {C : ℝ≥0}
    (h : ∫ x in {x | W.time x ≤ a}, F.energyDensity A x ∂T.volume ≤ C * m) (hq : m ≤ q) :
    ∫⁻ x in {x | W.time x ≤ a}, F.endDensity W.time A x ∂T.volume ≤ C * ENNReal.ofReal q := by
  have h1 := (continuous_energyDensity hA).continuousOn.integrableOn_compact (μ := T.volume)
    (W.isEndSystem.isCompact_le a)
  refine (lintegral_mono fun x => (F.isEnergyPart_endDensity W.time).le A x).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ (F.energyDensity_nonneg A)),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h.trans (mul_le_mul_of_nonneg_left hq C.coe_nonneg))

end Half

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

section End

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace}
  [J.Boundaryless] {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L] [IsManifold I₁ ∞ L]
  [BoundarylessManifold I₁ L] {T' : MetricFrame I₁ L 4} {F' : QuaternionBundle T'}
  {B : L → FormSpace}

omit [MeasurableSpace E₁] [BorelSpace E₁] in
/-- **The charge density** of a connection on an end which is identified with a part of another
four-manifold. -/
theorem QuaternionBundle.EndAt.integrableOn_chargeDensity {N : SliceDatum J} (e : F'.EndAt N σ)
    {j : OpenPartialHomeomorph L M} (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j)
    (hA : F.IsConnection A) (hi : Integrable (F.chargeDensity A) T.volume) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ p : ℝ × N.Slice, a < σ * p.1 → e.map p ∈ j.source ∧ B =ᶠ[𝓝 (e.map p)] A ∘ j) :
    IntegrableOn (fun p => F'.chargeDensity B (e.map p)) {p | a < σ * p.1}
      N.frame.cylinder.volume := by
  have h1 := (e.isIdentification.trans hj).integrableOn_comp hi
  refine (h1.mono_set fun p (hp : a < σ * p.1) => ⟨(e.mem_source_map p).2 (ha.trans_lt hp),
    (h p hp).1⟩).congr_fun (fun p hp => ?_)
    (measurableSet_lt measurable_const (measurable_fst.const_mul σ))
  obtain ⟨h2, h3⟩ := h p hp
  rw [chargeDensity_congr h3, chargeDensity_comp hj h2 (hA.1.isDiffAt _)]
  rfl

end End

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R] [IsManifold I₂ ∞ R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {s : L → ℝ} {s' : R → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

section One

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace} {B : L → FormSpace}
  {B' : R → FormSpace} {r : ℝ} {X : LongNeck T' s T'' s' T r}

variable [BoundarylessManifold I₂ R] [MeasurableSpace R] [BorelSpace R] [J.Boundaryless]

omit [MeasurableSpace E₁] [BorelSpace E₁] in
/-- **The energies on the necks**, seen from the right. -/
theorem LongNeck.JoinsEnds.lintegral_right (hX : X.JoinsEnds F W' W'')
    (hB : X.HasHalves F' F'' A B B') (k : η)
    {D : ℝ × (K k).Slice → FormSpace}
    (hDB : ∀ p : ℝ × (K k).Slice, 1 ≤ p.1 → D =ᶠ[𝓝 p] B ∘ (W'.endAt (.inl k)).map)
    {a b : ℝ} (ha : 4 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * r + 2) :
    ENNReal.ofReal (∫ t in (2 * r + 6 - b)..(2 * r + 6 - a), (K k).bundle.sliceEnergy D t) =
      ∫⁻ x in {x | a < W''.time x ∧ W''.time x ≤ b} ∩ (W''.endAt (.inl k)).map.target,
        F''.endDensity W''.time B' x ∂T''.volume := by
  obtain ⟨D', hD', hDB', -⟩ := W''.exists_isConnection (k := .inl k) hB.isConnection_right
  have h1 := W''.ofReal_abs_integral_sliceEnergy (k := .inl k) hB.isConnection_right hD'
    (by linarith : 0 ≤ a) hab fun p hp => hDB' p (by linarith)
  have h2 : ∫ t in (2 * r + 6 - b)..(2 * r + 6 - a), (K k).bundle.sliceEnergy D t =
      ∫ t in (-b)..(-a), (K k).bundle.sliceEnergy D' t := by
    rw [intervalIntegral.integral_congr fun t ht => ?_,
      intervalIntegral.integral_comp_add_right (f := (K k).bundle.sliceEnergy D') (-(2 * r + 6))]
    · ring_nf
    · rw [uIcc_of_le (by linarith)] at ht
      exact hX.sliceEnergy_eq hB.eventuallyEq_left hB.eventuallyEq_right k hDB hDB' hD'
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h3 : |∫ t in (-1 * a)..(-1 * b), (K k).bundle.sliceEnergy D' t| =
      ∫ t in (-b)..(-a), (K k).bundle.sliceEnergy D' t := by
    rw [neg_one_mul, neg_one_mul, intervalIntegral.integral_symm, abs_neg, abs_of_nonneg]
    exact intervalIntegral.integral_nonneg (by linarith) fun t _ => sliceEnergy_nonneg _ _
  rw [← h1, h2, ← h3]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [I₁.Boundaryless] [I₂.Boundaryless] [MeasurableSpace L]
  [BorelSpace L] [SigmaCompactSpace L] [SigmaCompactSpace R] [Fintype η] [Fintype κ] [Fintype κ']

/-- The charge bounds the energies on the pieces. -/
private theorem LongNeck.JoinsEnds.energies_le (hX : X.JoinsEnds F W' W'') (hA : F.IsConnection A)
    (hi : Integrable (F.chargeDensity A) T.volume) (hB : X.HasHalves F' F'' A B B') {a : ℝ}
    (ha : 4 ≤ a) (har : a < r + 3)
    (hs : ∀ k, (W'.toEnd (.inr k)).IsSolutionAfter B a)
    (hs' : ∀ k, (W''.toEnd (.inr k)).IsSolutionAfter B' a)
    {D : ∀ k, ℝ × (K k).Slice → FormSpace} (hD : ∀ k, (K k).bundle.cylinder.IsConnection (D k))
    (hDB : ∀ k (p : ℝ × (K k).Slice), 1 ≤ p.1 → D k =ᶠ[𝓝 p] B ∘ (W'.endAt (.inl k)).map)
    (hn : ∀ k, ∀ t ∈ Icc a (2 * r + 6 - a), ∀ y i, (K k).bundle.cylinder.selfDualCurvature (D k) i
      (t, y) + (K k).term.toFun (timeSlice (D k) t) y i = 0)
    {c c' q : ℝ} (h1 : 0 ≤ ∫ x in {x | W'.time x ≤ a}, F'.chargeDensity B x ∂T'.volume + c)
    (h2 : 0 ≤ ∫ x in {x | W''.time x ≤ a}, F''.chargeDensity B' x ∂T''.volume + c')
    (hq : 2 * Real.pi ^ 2 * F.charge A + c + c' + 2 * (∑ k, ((K k).term.bound : ℝ) +
      ∑ k, ((N k).term.bound : ℝ) + ∑ k, ((N' k).term.bound : ℝ)) ≤ q) :
    ∫ x in {x | W'.time x ≤ a}, F'.chargeDensity B x ∂T'.volume + c ≤ q ∧
      ∫ x in {x | W''.time x ≤ a}, F''.chargeDensity B' x ∂T''.volume + c' ≤ q ∧
      (∀ k, ∫⁻ x in {x | a < W'.time x} ∩ (W'.endAt (.inr k)).map.target,
        F'.endDensity W'.time B x ∂T'.volume ≤ ENNReal.ofReal q) ∧
      (∀ k, ∫⁻ x in {x | a < W''.time x} ∩ (W''.endAt (.inr k)).map.target,
        F''.endDensity W''.time B' x ∂T''.volume ≤ ENNReal.ofReal q) ∧
      ∀ k, ∫ t in a..(2 * r + 6 - a), (K k).bundle.sliceEnergy (D k) t ≤ q := by
  have hr : 1 < r := by linarith
  -- the other ends
  have h3 (k : κ) : ∃ e : ℝ≥0, ∫⁻ x in {x | a < W'.time x} ∩ (W'.endAt (.inr k)).map.target,
      F'.endDensity W'.time B x ∂T'.volume = e ∧
        e ≤ ∫ p in {p | a < ε k * p.1}, F'.chargeDensity B ((W'.endAt (.inr k)).map p)
          ∂(N k).frame.cylinder.volume + 2 * (N k).term.bound :=
    W'.exists_lintegral_end_eq (k := .inr k) hB.isConnection_left (by linarith) (hs k) <|
      (W'.endAt (.inr k)).integrableOn_chargeDensity hX.isIdentification_left hA hi
        (by linarith : 0 ≤ a) fun p (hp : a < ε k * p.1) => by
          have h3 := hX.isEndTime_left.apply_inr k (p := p) (by linarith)
          rw [X.isNeckHalf_left.source_eq]
          exact ⟨show s _ < _ by linarith, hB.eventuallyEq_left _ (by linarith)⟩
  have h4 (k : κ') : ∃ e : ℝ≥0, ∫⁻ x in {x | a < W''.time x} ∩ (W''.endAt (.inr k)).map.target,
      F''.endDensity W''.time B' x ∂T''.volume = e ∧
        e ≤ ∫ p in {p | a < ε' k * p.1}, F''.chargeDensity B' ((W''.endAt (.inr k)).map p)
          ∂(N' k).frame.cylinder.volume + 2 * (N' k).term.bound :=
    W''.exists_lintegral_end_eq (k := .inr k) hB.isConnection_right (by linarith) (hs' k) <|
      (W''.endAt (.inr k)).integrableOn_chargeDensity hX.isIdentification_right hA hi
        (by linarith : 0 ≤ a) fun p (hp : a < ε' k * p.1) => by
          have h3 := hX.isEndTime_right.apply_inr k (p := p) (by linarith)
          rw [X.isNeckHalf_right.source_eq]
          exact ⟨show s' _ < _ by linarith, hB.eventuallyEq_right _ (by linarith)⟩
  choose e he he' using h3
  choose e' hd hd' using h4
  have h7 (k : η) := (K k).term.integral_sum_sq_le (hD k) (by linarith : a ≤ 2 * r + 6 - a) (hn k)
  have h8 := hX.charge_eq hA hi hB.isConnection_left hB.eventuallyEq_left hB.eventuallyEq_right hDB
    (t := a) (t' := a) ⟨by linarith, har⟩ ⟨ha, har⟩
  set a₁ := ∫ x in {x | W'.time x ≤ a}, F'.chargeDensity B x ∂T'.volume
  set a₂ := ∫ x in {x | W''.time x ≤ a}, F''.chargeDensity B' x ∂T''.volume
  set f : η → ℝ := fun k => ∫ t in a..(2 * r + 6 - a), (K k).bundle.sliceEnergy (D k) t
  have hf (k : η) : 0 ≤ f k :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => sliceEnergy_nonneg _ _
  have h11 : a₁ + c + (a₂ + c') + ∑ k, (e k : ℝ) + ∑ k, (e' k : ℝ) + ∑ k, f k ≤ q := by
    have h12 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => he' k
    have h13 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hd' k
    have h14 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h7 k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h12 h13 h14
    have h15 : 2 * Real.pi ^ 2 * F.charge A = _ := congrArg (2 * Real.pi ^ 2 * ·) h8
    simp only [intervalCharge, ← Finset.mul_sum, ← mul_add] at h15
    rw [mul_inv_cancel_left₀ (by positivity)] at h15
    have h16 : ∑ k, f k ≤ _ := h14
    linarith
  have h12 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => (e k).coe_nonneg
  have h13 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => (e' k).coe_nonneg
  have h14 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hf k
  refine ⟨by linarith, by linarith, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [he, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [Finset.single_le_sum (fun k _ => (e k).coe_nonneg) (Finset.mem_univ k)]
  · rw [hd, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [Finset.single_le_sum (fun k _ => (e' k).coe_nonneg) (Finset.mem_univ k)]
  · exact (Finset.single_le_sum (fun k _ => hf k) (Finset.mem_univ k)).trans (by linarith)

variable [T2Space L] [T2Space R]

/-- **The charge bounds the energies on both halves**, up to the other end of the neck. -/
theorem LongNeck.JoinsEnds.lintegral_le (hX : X.JoinsEnds F W' W'') (hA : F.IsConnection A)
    (hi : Integrable (F.chargeDensity A) T.volume) (hB : X.HasHalves F' F'' A B B') {a : ℝ}
    (ha : 4 ≤ a) (har : a < r + 3)
    (hs : ∀ k, (W'.toEnd (.inr k)).IsSolutionAfter B a)
    (hs' : ∀ k, (W''.toEnd (.inr k)).IsSolutionAfter B' a)
    (hn : ∀ k τ y, a ≤ τ → τ ≤ 2 * r + 6 - a → ∀ i : Fin 3,
      F'.selfDualCurvature B i ((W'.endAt (.inl k)).map (τ, y)) +
        (K k).term.toFun ((W'.toEnd (.inl k)).slice B τ) y i = 0)
    {C C' : ℝ≥0} (hC : 0 < C) (hC' : 0 < C') {c c' q : ℝ}
    (h1 : ∫ x in {x | W'.time x ≤ a}, F'.energyDensity B x ∂T'.volume ≤
      C * (∫ x in {x | W'.time x ≤ a}, F'.chargeDensity B x ∂T'.volume + c))
    (h2 : ∫ x in {x | W''.time x ≤ a}, F''.energyDensity B' x ∂T''.volume ≤
      C' * (∫ x in {x | W''.time x ≤ a}, F''.chargeDensity B' x ∂T''.volume + c'))
    (hq : 2 * Real.pi ^ 2 * F.charge A + c + c' + 2 * (∑ k, ((K k).term.bound : ℝ) +
      ∑ k, ((N k).term.bound : ℝ) + ∑ k, ((N' k).term.bound : ℝ)) ≤ q) :
    ∫⁻ x in {x | s x < 2 * r - 1}, F'.endDensity W'.time B x ∂T'.volume ≤
        (C + Fintype.card κ + Fintype.card η * (1 + C')) * ENNReal.ofReal q ∧
      ∫⁻ x in {x | s' x < 2 * r - 1}, F''.endDensity W''.time B' x ∂T''.volume ≤
        (C' + Fintype.card κ' + Fintype.card η * (1 + C)) * ENNReal.ofReal q := by
  have h0 : (0 : ℝ) < C := hC
  have h0' : (0 : ℝ) < C' := hC'
  have h3 (k : η) : ∃ D, (K k).bundle.cylinder.IsConnection D ∧
      (∀ p : ℝ × (K k).Slice, 1 ≤ 1 * p.1 → D =ᶠ[𝓝 p] B ∘ (W'.endAt (.inl k)).map) ∧
      ∀ t : ℝ, 1 ≤ 1 * t → timeSlice D t = (W'.toEnd (.inl k)).slice B t ∧ ∀ y j,
        (K k).bundle.cylinder.selfDualCurvature D j (t, y) =
          F'.selfDualCurvature B j ((W'.endAt (.inl k)).map (t, y)) :=
    W'.exists_isConnection (k := .inl k) hB.isConnection_left
  choose D hD hDB hDs using h3
  simp only [one_mul] at hDB hDs
  obtain ⟨h4, h5, h6, h7, h8⟩ := hX.energies_le hA hi hB ha har hs hs' hD hDB
    (fun k t ht y i => by
      obtain ⟨h7, h8⟩ := hDs k t (by linarith [ht.1])
      rw [h7, h8]
      exact hn k t y ht.1 ht.2 i)
    ((mul_nonneg_iff_of_pos_left h0).1 ((integral_nonneg (F'.energyDensity_nonneg B)).trans h1))
    ((mul_nonneg_iff_of_pos_left h0').1 ((integral_nonneg (F''.energyDensity_nonneg B')).trans h2))
    hq
  have h9 := lintegral_le_mul W' hB.isConnection_left h1 h4
  have h10 := lintegral_le_mul W'' hB.isConnection_right h2 h5
  -- the necks, up to the other core
  have h11 (k : η) {b c d : ℝ} {e₁ e₂ : ℝ≥0∞} (hbc : b ≤ c) (hcd : c ≤ d)
      (h1 : ENNReal.ofReal (∫ t in b..c, (K k).bundle.sliceEnergy (D k) t) ≤ e₁)
      (h2 : ENNReal.ofReal (∫ t in c..d, (K k).bundle.sliceEnergy (D k) t) ≤ e₂) :
      ENNReal.ofReal (∫ t in b..d, (K k).bundle.sliceEnergy (D k) t) ≤ e₁ + e₂ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hD k).continuous_sliceEnergy.intervalIntegrable b c)
      ((hD k).continuous_sliceEnergy.intervalIntegrable c d)]
    exact ENNReal.ofReal_add_le.trans (add_le_add h1 h2)
  refine ⟨lintegral_lt_le hX.isEndTime_left (by linarith : 0 ≤ a) (by linarith) h9 h6 fun k => ?_,
    lintegral_lt_le hX.isEndTime_right (by linarith : 0 ≤ a) (by linarith) h10 h7 fun k => ?_⟩
  · have h12 := W'.ofReal_abs_integral_sliceEnergy (k := .inl k) hB.isConnection_left (hD k)
      (by linarith : 0 ≤ a) (by linarith : a ≤ 2 * r - 1 + 3)
        fun p (hp : a < 1 * p.1) => hDB k p (by linarith)
    refine h12.symm.trans_le ?_
    show ENNReal.ofReal
      |∫ t in (1 * a)..(1 * (2 * r - 1 + 3)), (K k).bundle.sliceEnergy (D k) t| ≤ _
    rw [one_mul, one_mul, abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith)
      fun t _ => sliceEnergy_nonneg _ _), add_mul, one_mul]
    refine h11 k (by linarith) (by linarith) (ENNReal.ofReal_le_ofReal (h8 k)) ?_
    rw [show 2 * r - 1 + 3 = 2 * r + 6 - 4 by ring,
      hX.lintegral_right hB k (hDB k) le_rfl ha (by linarith)]
    exact (lintegral_mono_set fun x hx => hx.1.2).trans h10
  · rw [← hX.lintegral_right hB k (hDB k) ha (by linarith : a ≤ 2 * r - 1 + 3) (by linarith),
      show 2 * r + 6 - (2 * r - 1 + 3) = 4 by ring, add_comm (1 : ℝ≥0∞), add_mul, one_mul]
    refine h11 k ha (by linarith) ?_ (ENNReal.ofReal_le_ofReal (h8 k))
    have h12 := W'.ofReal_abs_integral_sliceEnergy (k := .inl k) hB.isConnection_left (hD k)
      zero_le_four ha fun p (hp : 4 < 1 * p.1) => hDB k p (by linarith)
    refine (Eq.trans ?_ h12).trans_le ((lintegral_mono_set fun x hx => hx.1.2).trans h9)
    show _ = ENNReal.ofReal |∫ t in (1 * 4)..(1 * a), (K k).bundle.sliceEnergy (D k) t|
    rw [one_mul, one_mul, abs_of_nonneg (intervalIntegral.integral_nonneg ha
      fun t _ => sliceEnergy_nonneg _ _)]

end One

section Many

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
  [I₁.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] [MeasurableSpace L] [BorelSpace L]
  [T2Space L] [SigmaCompactSpace L] [MeasurableSpace R] [BorelSpace R] [T2Space R]
  [SigmaCompactSpace R]
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Λ' Λ'' Φ' Φ'' : Type*}
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']
  [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
  {Q' : Family F' Λ'} {Q'' : Family F'' Λ''} {Q : ∀ i, Family (F i) (Λ' × Λ'')}
  {c' : Λ' → (L → FormSpace) → Φ'} {c'' : Λ'' → (R → FormSpace) → Φ''}
  {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}

/-- **The charge bounds the energies of solutions on longer and longer necks**, on each half up to
the other end of the neck. -/
theorem LongNeck.IsStretching.exists_lintegral_le [Finite η] [Finite κ] [Finite κ']
    (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c) {z : ∀ i, (Λ' × Λ'') × (M i → FormSpace)}
    (hz : ∀ i, (F i).IsConnection (z i).2) (h0 : ∀ i, ((Q i).problem (c i)).equation (z i) = 0)
    {l₀ : Λ' × Λ''} (hl : Tendsto (fun i => (z i).1) l (𝓝 l₀))
    (hi : ∀ i, Integrable ((F i).chargeDensity (z i).2) (T i).volume)
    (hq : ∃ q, ∀ᶠ i in l, (F i).charge (z i).2 ≤ q) {B : ι → L → FormSpace}
    {B' : ι → R → FormSpace} (hB : ∀ i, (X i).HasHalves F' F'' (z i).2 (B i) (B' i)) :
    ∃ C : ℝ≥0, ∀ᶠ i in l,
      ∫⁻ x in {x | s x < 2 * r i - 1}, F'.endDensity W'.time (B i) x ∂T'.volume ≤ C ∧
        ∫⁻ x in {x | s' x < 2 * r i - 1}, F''.endDensity W''.time (B' i) x ∂T''.volume ≤ C := by
  have := Fintype.ofFinite η
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  obtain ⟨R₁, hR₁, h₁⟩ := h.isCylindrical_left.isAdapted.exists_forall_selfDualCurvature_add
  obtain ⟨R₂, hR₂, h₂⟩ := h.isCylindrical_right.isAdapted.exists_forall_selfDualCurvature_add
  set a := R₁ + R₂ + 5
  obtain ⟨C₁, hC₁, c₁, e₁⟩ :=
    Q'.exists_setIntegral_energyDensity_le l₀.1 (W'.isEndSystem.isCompact_le a)
  obtain ⟨C₂, hC₂, c₂, e₂⟩ :=
    Q''.exists_setIntegral_energyDensity_le l₀.2 (W''.isEndSystem.isCompact_le a)
  obtain ⟨q, hq⟩ := hq
  set q' := 2 * Real.pi ^ 2 * q + c₁ + c₂ + 2 * (∑ k, ((K k).term.bound : ℝ) +
    ∑ k, ((N k).term.bound : ℝ) + ∑ k, ((N' k).term.bound : ℝ))
  refine ⟨(C₁.toNNReal + Fintype.card κ + Fintype.card η * (1 + C₂.toNNReal) +
    (C₂.toNNReal + Fintype.card κ' + Fintype.card η * (1 + C₁.toNNReal))) * q'.toNNReal, ?_⟩
  filter_upwards [h.tendsto.eventually_gt_atTop a,
    ((continuous_fst.tendsto l₀).comp hl).eventually e₁,
    ((continuous_snd.tendsto l₀).comp hl).eventually e₂, hq] with i hr h3 h4 h5
  have hL {x : L} (hx : s x < 2 * r i - 1) := (hB i).equation_eq_zero (h.isGluedProblem i).left
    (hz i) (h0 i) (by linarith) hx
  have hR {x : R} (hx : s' x < 2 * r i - 1) := (hB i).swap.equation_eq_zero
    (h.isGluedProblem i).right (hz i) (h0 i) (by linarith) hx
  have h6 := (h.joinsEnds i).isEndTime_left
  have h7 := (h.joinsEnds i).isEndTime_right
  obtain ⟨h8, h9⟩ := (h.joinsEnds i).lintegral_le (hz i) (hi i) (hB i) (a := a) (by linarith)
    (by linarith)
    (fun k t y (ht : a < ε k * t) => h₁ _ _ (hB i).isConnection_left (.inr k) t y
      (show R₁ < ε k * t by linarith)
      (hL ((h6.apply_inr k (show 0 < ε k * t by linarith)).trans_lt (by linarith))))
    (fun k t y (ht : a < ε' k * t) => h₂ _ _ (hB i).isConnection_right (.inr k) t y
      (show R₂ < ε' k * t by linarith)
      (hR ((h7.apply_inr k (show 0 < ε' k * t by linarith)).trans_lt (by linarith))))
    (fun k t y ht ht' => h₁ _ _ (hB i).isConnection_left (.inl k) t y
      (show R₁ < 1 * t by linarith) (hL ((h6.apply_inl_le (c := 2 * r i + 3 - a) (by linarith) k
        (show 0 < 1 * t by linarith) (show 1 * t ≤ _ by linarith)).trans_lt (by linarith))))
    (Real.toNNReal_pos.2 hC₁) (Real.toNNReal_pos.2 hC₂) (q := q') (c := c₁) (c' := c₂)
    (by
      rw [Real.coe_toNNReal _ hC₁.le]
      exact h3 (B i) (hB i).isConnection_left fun x hx =>
        hL ((h6.lt_of_lt (by linarith) (hx.trans_lt (lt_add_of_pos_right a three_pos))).trans
          (by linarith)))
    (by
      rw [Real.coe_toNNReal _ hC₂.le]
      exact h4 (B' i) (hB i).isConnection_right fun x hx =>
        hR ((h7.lt_of_lt (by linarith) (hx.trans_lt (lt_add_of_pos_right a three_pos))).trans
          (by linarith)))
    (by
      have := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * Real.pi ^ 2)
      linarith)
  push_cast
  exact ⟨h8.trans (mul_le_mul_left le_self_add _), h9.trans (mul_le_mul_left le_add_self _)⟩

end Many

end FurtherProofs.InstantonKnot

/-
The parts of solutions on four-manifolds with two necks and their energies.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.DoubleStretching
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ThreeParts

/-!
# Solutions on manifolds with two necks

Three four-manifolds are joined in a row.  A solution on the result is given by connections on the
pieces, which solve the equations there, up to the other ends of the necks.  Its charge bounds their
energies, and the bounds do not depend on the lengths of the necks.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.HasSolutionParts`: the parts of a solution.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.HasSolutionParts.lintegral_le`: their energies.
* `FurtherProofs.InstantonKnot.LongNeck.IsDoubleStretching.exists_hasSolutionParts`: they exist.
* `FurtherProofs.InstantonKnot.LongNeck.IsDoubleStretching.exists_lintegral_le`: families of
  equations on longer and longer necks.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace lateTime_lt_iff)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- The energy on a part of a piece, from those on a compact part and on the ends. -/
private theorem QuaternionBundle.Ends.lintegral_le [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
    {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J}
    {ε : κ → ℝ} (W : F.Ends N ε) {A : M → FormSpace} (hA : F.IsConnection A) {S : Set M} {a m q : ℝ}
    (ha : 0 ≤ a) {C : ℝ≥0} (h : ∫ x in {x | W.time x ≤ a}, F.energyDensity A x ∂T.volume ≤ C * m)
    (hm : m ≤ q) (hS : ∀ k, ∫⁻ x in S ∩ ({x | a < W.time x} ∩ (W.endAt k).map.target),
      F.endDensity W.time A x ∂T.volume ≤ ENNReal.ofReal q) :
    ∫⁻ x in S, F.endDensity W.time A x ∂T.volume ≤ (C + Fintype.card κ) * ENNReal.ofReal q := by
  have h1 := (continuous_energyDensity hA).continuousOn.integrableOn_compact (μ := T.volume)
    (W.isEndSystem.isCompact_le a)
  have h2 : ∫⁻ x in {x | W.time x ≤ a}, F.endDensity W.time A x ∂T.volume ≤
      C * ENNReal.ofReal q := by
    refine (lintegral_mono fun x => (F.isEnergyPart_endDensity W.time).le A x).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ (F.energyDensity_nonneg A)),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (h.trans (mul_le_mul_of_nonneg_left hm C.coe_nonneg))
  have h3 : S ⊆ {x | W.time x ≤ a} ∪ ⋃ k, S ∩ ({x | a < W.time x} ∩ (W.endAt k).map.target) :=
    fun x hx => (le_or_gt (W.time x) a).imp_right fun h4 => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (W.isEndSystem.iUnion_target.ge (ha.trans_lt h4))
      exact mem_iUnion.2 ⟨k, hx, h4, hk⟩
  rw [add_mul]
  refine (lintegral_mono_set h3).trans ((lintegral_union_le _ _ _).trans (add_le_add h2 ?_))
  exact (lintegral_iUnion_le _ _).trans ((tsum_fintype _).trans_le
    ((Finset.sum_le_card_nsmul _ _ _ fun k _ => hS k).trans_eq (nsmul_eq_mul _ _)))

omit [MeasurableSpace E] [BorelSpace E] in
/-- Solutions on a piece of an end as solutions on the cylinder. -/
private theorem QuaternionBundle.Ends.exists_isSolutionOn [I.Boundaryless] [J.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) {k : κ}
    {A : M → FormSpace} (hA : F.IsConnection A) {S : Set ℝ} (hS : ∀ t ∈ S, 1 ≤ ε k * t)
    (h : ∀ t ∈ S, ∀ y i, F.selfDualCurvature A i ((W.endAt k).map (t, y)) +
      (N k).term.toFun ((W.toEnd k).slice A t) y i = 0) :
    ∃ D, (N k).term.IsSolutionOn S D ∧
      ∀ p : ℝ × (N k).Slice, 1 ≤ ε k * p.1 → D =ᶠ[𝓝 p] A ∘ (W.endAt k).map := by
  obtain ⟨D, hD, hDA, hDs⟩ := W.exists_isConnection (k := k) hA
  refine ⟨D, ⟨hD, fun t ht y i => ?_⟩, hDA⟩
  obtain ⟨h1, h2⟩ := hDs t (hS t ht)
  rw [h1, h2]
  exact h t ht y i

variable {L₁ : Type*} [TopologicalSpace L₁] [ChartedSpace H L₁] [IsManifold I ∞ L₁]
  {L₂ : Type*} [TopologicalSpace L₂] [ChartedSpace H L₂] [IsManifold I ∞ L₂]
  {L₃ : Type*} [TopologicalSpace L₃] [ChartedSpace H L₃] [IsManifold I ∞ L₃]
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I ∞ R]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T₁ : MetricFrame I L₁ 4} {T₂ : MetricFrame I L₂ 4} {T₃ : MetricFrame I L₃ 4}
  {T' : MetricFrame I R 4} {T : MetricFrame I M 4} {s₁ : L₁ → ℝ} {s₂ : L₂ → ℝ} {s₃ : L₃ → ℝ}
  {s' : R → ℝ} {r r' : ℝ} {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂}
  {F₃ : QuaternionBundle T₃} {F' : QuaternionBundle T'} {F : QuaternionBundle T}
  {η η' κ κ' : Type*} {K : η → SliceDatum J} {K' : η' → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {X : LongNeck T₁ s₁ T' s' T r} {Y : LongNeck T₂ s₂ T₃ s₃ T' r'}
  {W₁ : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W₂ : F₂.Ends (Sum.elim K' K) (Sum.elim (fun _ => 1) fun _ => -1)}
  {W₃ : F₃.Ends (Sum.elim K' N') (Sum.elim (fun _ => -1) ε')}
  {W' : F'.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}
  [MeasurableSpace L₁] [BorelSpace L₁] [MeasurableSpace L₂] [BorelSpace L₂] [MeasurableSpace L₃]
  [BorelSpace L₃] {Λ₁ Λ₂ Λ₃ : Type*} [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁]
  [NormedAddCommGroup Λ₂] [NormedSpace ℝ Λ₂] [NormedAddCommGroup Λ₃] [NormedSpace ℝ Λ₃]

/-- The parts `B₁`, `B₂` and `B₃` of the solution `z` on a manifold with two necks.  On the necks
they are `D` and `D'`.  On all ends and necks they solve the equations of the slices from the time
`a` on. -/
structure LongNeck.HasSolutionParts (X : LongNeck T₁ s₁ T' s' T r) (Y : LongNeck T₂ s₂ T₃ s₃ T' r')
    (W₁ : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W₂ : F₂.Ends (Sum.elim K' K) (Sum.elim (fun _ => 1) fun _ => -1))
    (W₃ : F₃.Ends (Sum.elim K' N') (Sum.elim (fun _ => -1) ε')) (P₁ : Family F₁ Λ₁)
    (P₂ : Family F₂ Λ₂) (P₃ : Family F₃ Λ₃) (a : ℝ) (z : (Λ₁ × Λ₂ × Λ₃) × (M → FormSpace))
    (B₁ : L₁ → FormSpace) (B₂ : L₂ → FormSpace) (B₃ : L₃ → FormSpace)
    (D : ∀ k, ℝ × (K k).Slice → FormSpace) (D' : ∀ k, ℝ × (K' k).Slice → FormSpace) : Prop
    extends X.HasParts Y F₁ F₂ F₃ z.2 B₁ B₂ B₃ where
  equation₁ (x : L₁) : s₁ x < 2 * r - 1 →
    (P₁.problem fun _ _ => (0 : Unit)).equation (z.1.1, B₁) x = 0
  equation₂ (x : L₂) : s₂ x < 2 * r' - 1 → s' (Y.left x) < 2 * r - 1 →
    (P₂.problem fun _ _ => (0 : Unit)).equation (z.1.2.1, B₂) x = 0
  equation₃ (x : L₃) : s₃ x < 2 * r' - 1 →
    (P₃.problem fun _ _ => (0 : Unit)).equation (z.1.2.2, B₃) x = 0
  eventuallyEq_left (k : η) (p : ℝ × (K k).Slice) :
    1 ≤ p.1 → D k =ᶠ[𝓝 p] B₁ ∘ (W₁.endAt (.inl k)).map
  eventuallyEq_right (k : η') (p : ℝ × (K' k).Slice) :
    1 ≤ p.1 → D' k =ᶠ[𝓝 p] B₂ ∘ (W₂.endAt (.inl k)).map
  isSolutionAfter₁ (k : κ) : (W₁.toEnd (.inr k)).IsSolutionAfter B₁ a
  isSolutionAfter₃ (k : κ') : (W₃.toEnd (.inr k)).IsSolutionAfter B₃ a
  isSolutionOn_left (k : η) : (K k).term.IsSolutionOn (Icc a (2 * r + 6 - a)) (D k)
  isSolutionOn_right (k : η') : (K' k).term.IsSolutionOn (Icc a (2 * r' + 6 - a)) (D' k)

section Bound

variable [J.Boundaryless] [I.Boundaryless] [SigmaCompactSpace L₁] [SigmaCompactSpace L₂]
  [SigmaCompactSpace L₃] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [Fintype η] [Fintype η'] [Fintype κ]
  [Fintype κ'] {P₁ : Family F₁ Λ₁} {P₂ : Family F₂ Λ₂} {P₃ : Family F₃ Λ₃} {a : ℝ}
  {z : (Λ₁ × Λ₂ × Λ₃) × (M → FormSpace)} {B₁ : L₁ → FormSpace} {B₂ : L₂ → FormSpace}
  {B₃ : L₃ → FormSpace} {D : ∀ k, ℝ × (K k).Slice → FormSpace}
  {D' : ∀ k, ℝ × (K' k).Slice → FormSpace}

/-- The charge bounds the energies on the compact parts, on the outer ends and on the necks. -/
private theorem LongNeck.HasSolutionParts.energies_le
    (h : X.HasSolutionParts Y W₁ W₂ W₃ P₁ P₂ P₃ a z B₁ B₂ B₃ D D') (hX : X.JoinsEnds F W₁ W')
    (hW : X.HasOuterEnds W₁ W' W) (hY : Y.JoinsEnds F' W₂ W₃) (hW' : Y.HasOuterEnds W₂ W₃ W')
    (hz : F.IsConnection z.2) (hi : Integrable (F.chargeDensity z.2) T.volume) (ha : 4 < a)
    (har : a ≤ r + 3) (har' : a ≤ r' + 3) {c₁ c₂ c₃ q : ℝ}
    (h₁ : 0 ≤ ∫ x in {x | W₁.time x ≤ a}, F₁.chargeDensity B₁ x ∂T₁.volume + c₁)
    (h₂ : 0 ≤ ∫ x in {x | W₂.time x ≤ a}, F₂.chargeDensity B₂ x ∂T₂.volume + c₂)
    (h₃ : 0 ≤ ∫ x in {x | W₃.time x ≤ a}, F₃.chargeDensity B₃ x ∂T₃.volume + c₃)
    (hq : 2 * Real.pi ^ 2 * F.charge z.2 + c₁ + c₂ + c₃ + 2 * (∑ k, ((K k).term.bound : ℝ) +
      ∑ k, ((K' k).term.bound : ℝ) + ∑ k, ((N k).term.bound : ℝ) +
        ∑ k, ((N' k).term.bound : ℝ)) ≤ q) :
    (∫ x in {x | W₁.time x ≤ a}, F₁.chargeDensity B₁ x ∂T₁.volume + c₁ ≤ q ∧
      ∫ x in {x | W₂.time x ≤ a}, F₂.chargeDensity B₂ x ∂T₂.volume + c₂ ≤ q ∧
      ∫ x in {x | W₃.time x ≤ a}, F₃.chargeDensity B₃ x ∂T₃.volume + c₃ ≤ q) ∧
      ((∀ k, ∫⁻ x in {x | a < W₁.time x} ∩ (W₁.endAt (.inr k)).map.target,
        F₁.endDensity W₁.time B₁ x ∂T₁.volume ≤ ENNReal.ofReal q) ∧
      ∀ k, ∫⁻ x in {x | a < W₃.time x} ∩ (W₃.endAt (.inr k)).map.target,
        F₃.endDensity W₃.time B₃ x ∂T₃.volume ≤ ENNReal.ofReal q) ∧
      (∀ k, ∫ t in a..(2 * r + 6 - a), (K k).bundle.sliceEnergy (D k) t ≤ q) ∧
      ∀ k, ∫ t in a..(2 * r' + 6 - a), (K' k).bundle.sliceEnergy (D' k) t ≤ q := by
  have e₁ (k : κ) : ∃ e : ℝ≥0, ∫⁻ x in {x | a < W₁.time x} ∩ (W₁.endAt (.inr k)).map.target,
      F₁.endDensity W₁.time B₁ x ∂T₁.volume = e ∧
        e ≤ ∫ p in {p | a < ε k * p.1}, F₁.chargeDensity B₁ ((W₁.endAt (.inr k)).map p)
          ∂(N k).frame.cylinder.volume + 2 * (N k).term.bound :=
    W₁.exists_lintegral_end_eq (k := .inr k) h.isConnection₁ (by linarith) (h.isSolutionAfter₁ k) <|
      (W₁.endAt (.inr k)).integrableOn_chargeDensity hX.isIdentification_left hz hi
        (by linarith : 0 ≤ a) fun p (hp : a < ε k * p.1) => by
          have h3 := hX.isEndTime_left.apply_inr k (p := p) (by linarith)
          rw [X.isNeckHalf_left.source_eq]
          exact ⟨show s₁ _ < _ by linarith, h.eventuallyEq₁ _ (by linarith)⟩
  have e₃ (k : κ') : ∃ e : ℝ≥0, ∫⁻ x in {x | a < W₃.time x} ∩ (W₃.endAt (.inr k)).map.target,
      F₃.endDensity W₃.time B₃ x ∂T₃.volume = e ∧
        e ≤ ∫ p in {p | a < ε' k * p.1}, F₃.chargeDensity B₃ ((W₃.endAt (.inr k)).map p)
          ∂(N' k).frame.cylinder.volume + 2 * (N' k).term.bound :=
    W₃.exists_lintegral_end_eq (k := .inr k) h.isConnection₃ (by linarith) (h.isSolutionAfter₃ k) <|
      (W₃.endAt (.inr k)).integrableOn_chargeDensity
        (hY.isIdentification_right.trans hX.isIdentification_right) hz hi
        (by linarith : 0 ≤ a) fun p (hp : a < ε' k * p.1) => by
          have h3 := hY.isEndTime_right.apply_inr k (p := p) (by linarith)
          have h4 := LongNeck.apply_right_eq hX hY hW' (h3.trans_lt (by linarith))
          rw [OpenPartialHomeomorph.trans_source, Y.isNeckHalf_right.source_eq,
            X.isNeckHalf_right.source_eq]
          exact ⟨⟨show s₃ _ < _ by linarith, show s' _ < _ by linarith⟩,
            h.eventuallyEq₃ _ (by linarith) (by linarith)⟩
  choose e he he' using e₁
  choose e' hd hd' using e₃
  have h4 (k : η) := (K k).term.integral_sum_sq_le (h.isSolutionOn_left k).isConnection
    (by linarith : a ≤ 2 * r + 6 - a) (h.isSolutionOn_left k).selfDualCurvature_add
  have h5 (k : η') := (K' k).term.integral_sum_sq_le (h.isSolutionOn_right k).isConnection
    (by linarith : a ≤ 2 * r' + 6 - a) (h.isSolutionOn_right k).selfDualCurvature_add
  have h6 := h.charge_eq hX hW hY hW' hz hi (fun k => (h.isSolutionOn_left k).isConnection)
    (fun k => (h.isSolutionOn_right k).isConnection) h.eventuallyEq_left h.eventuallyEq_right ha ha
      ha (by linarith) (by linarith)
  set a₁ := ∫ x in {x | W₁.time x ≤ a}, F₁.chargeDensity B₁ x ∂T₁.volume
  set a₂ := ∫ x in {x | W₂.time x ≤ a}, F₂.chargeDensity B₂ x ∂T₂.volume
  set a₃ := ∫ x in {x | W₃.time x ≤ a}, F₃.chargeDensity B₃ x ∂T₃.volume
  set f : η → ℝ := fun k => ∫ t in a..(2 * r + 6 - a), (K k).bundle.sliceEnergy (D k) t
  set f' : η' → ℝ := fun k => ∫ t in a..(2 * r' + 6 - a), (K' k).bundle.sliceEnergy (D' k) t
  have hf (k : η) : 0 ≤ f k :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => sliceEnergy_nonneg _ _
  have hf' (k : η') : 0 ≤ f' k :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => sliceEnergy_nonneg _ _
  have h7 : a₁ + c₁ + (a₂ + c₂) + (a₃ + c₃) + (∑ k, (e k : ℝ) + ∑ k, (e' k : ℝ)) +
      (∑ k, f k + ∑ k, f' k) ≤ q := by
    have h12 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => he' k
    have h13 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hd' k
    have h14 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h4 k
    have h15 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h5 k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h12 h13 h14 h15
    have h16 : 2 * Real.pi ^ 2 * F.charge z.2 = _ := congrArg (2 * Real.pi ^ 2 * ·) h6
    simp only [intervalCharge, ← Finset.mul_sum, ← mul_add] at h16
    rw [mul_inv_cancel_left₀ (by positivity)] at h16
    have h17 : ∑ k, f k ≤ _ := h14
    have h18 : ∑ k, f' k ≤ _ := h15
    linarith
  have h12 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => (e k).coe_nonneg
  have h13 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => (e' k).coe_nonneg
  have h14 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hf k
  have h15 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hf' k
  refine ⟨⟨by linarith, by linarith, by linarith⟩, ⟨fun k => ?_, fun k => ?_⟩, fun k => ?_,
    fun k => ?_⟩
  · rw [he, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [Finset.single_le_sum (fun k _ => (e k).coe_nonneg) (Finset.mem_univ k)]
  · rw [hd, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [Finset.single_le_sum (fun k _ => (e' k).coe_nonneg) (Finset.mem_univ k)]
  · exact (Finset.single_le_sum (fun k _ => hf k) (Finset.mem_univ k)).trans (by linarith)
  · exact (Finset.single_le_sum (fun k _ => hf' k) (Finset.mem_univ k)).trans (by linarith)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [J.Boundaryless]
  [MeasurableSpace L₁] [BorelSpace L₁] [SigmaCompactSpace L₁] [Fintype η] [Fintype κ] in
/-- Before a time on the necks the ends which belong to them are bounded. -/
private theorem time_le_of_lt {σ : ℝ} {W : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
    (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s₁) {b : ℝ} (hb : 0 < b) {k : η} {x : L₁}
    (hx : s₁ x < b) (hk : x ∈ (W.endAt (.inl k)).map.target) : W.time x ≤ b + 3 := by
  obtain ⟨p, hp, rfl⟩ := (W.endAt (.inl k)).map.image_source_eq_target.ge hk
  have h2 : W.time ((W.endAt (.inl k)).map p) = σ * p.1 := W.isEndSystem.apply_map (.inl k) p hp
  have h3 : 0 < σ * p.1 := ((W.endAt (.inl k)).mem_source_map p).1 hp
  rw [hs.apply_inl k h3, lateTime_lt_iff hb] at hx
  linarith

variable [T2Space L₁] [T2Space L₂] [T2Space L₃]

/-- **The charge bounds the energies on the pieces** of a manifold with two necks, up to the other
ends of the necks. -/
theorem LongNeck.HasSolutionParts.lintegral_le
    (h : X.HasSolutionParts Y W₁ W₂ W₃ P₁ P₂ P₃ a z B₁ B₂ B₃ D D') (hX : X.JoinsEnds F W₁ W')
    (hW : X.HasOuterEnds W₁ W' W) (hY : Y.JoinsEnds F' W₂ W₃) (hW' : Y.HasOuterEnds W₂ W₃ W')
    (hz : F.IsConnection z.2) (hi : Integrable (F.chargeDensity z.2) T.volume) (ha : 4 < a)
    (har : a ≤ r + 3) (har' : a ≤ r' + 3) {C₁ C₂ C₃ : ℝ≥0} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hC₃ : 0 < C₃) {c₁ c₂ c₃ q : ℝ}
    (h₁ : ∫ x in {x | W₁.time x ≤ a}, F₁.energyDensity B₁ x ∂T₁.volume ≤
      C₁ * (∫ x in {x | W₁.time x ≤ a}, F₁.chargeDensity B₁ x ∂T₁.volume + c₁))
    (h₂ : ∫ x in {x | W₂.time x ≤ a}, F₂.energyDensity B₂ x ∂T₂.volume ≤
      C₂ * (∫ x in {x | W₂.time x ≤ a}, F₂.chargeDensity B₂ x ∂T₂.volume + c₂))
    (h₃ : ∫ x in {x | W₃.time x ≤ a}, F₃.energyDensity B₃ x ∂T₃.volume ≤
      C₃ * (∫ x in {x | W₃.time x ≤ a}, F₃.chargeDensity B₃ x ∂T₃.volume + c₃))
    (hq : 2 * Real.pi ^ 2 * F.charge z.2 + c₁ + c₂ + c₃ + 2 * (∑ k, ((K k).term.bound : ℝ) +
      ∑ k, ((K' k).term.bound : ℝ) + ∑ k, ((N k).term.bound : ℝ) +
        ∑ k, ((N' k).term.bound : ℝ)) ≤ q) :
    ∫⁻ x in {x | s₁ x < 2 * r + 3 - a}, F₁.endDensity W₁.time B₁ x ∂T₁.volume ≤
        (C₁ + Fintype.card (η ⊕ κ)) * ENNReal.ofReal q ∧
      (∀ b, a ≤ b → a + b ≤ 2 * r + 6 → a + b ≤ 2 * r' + 6 →
        ∫⁻ x in {x | W₂.time x ≤ b}, F₂.endDensity W₂.time B₂ x ∂T₂.volume ≤
          (C₂ + Fintype.card (η' ⊕ η)) * ENNReal.ofReal q) ∧
      ∫⁻ x in {x | s₃ x < 2 * r' + 3 - a}, F₃.endDensity W₃.time B₃ x ∂T₃.volume ≤
        (C₃ + Fintype.card (η' ⊕ κ')) * ENNReal.ofReal q ∧
      (∀ k, ∫ t in a..(2 * r + 6 - a), (K k).bundle.sliceEnergy (D k) t ≤ q) ∧
      ∀ k, ∫ t in a..(2 * r' + 6 - a), (K' k).bundle.sliceEnergy (D' k) t ≤ q := by
  have h0 : 0 ≤ a := by linarith
  have hp {C : ℝ≥0} (hC : 0 < C) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ C * y) : 0 ≤ y :=
    (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < C from hC)).1 (hx.trans hxy)
  obtain ⟨⟨m₁, m₂, m₃⟩, ⟨n₁, n₃⟩, hn, hn'⟩ := h.energies_le hX hW hY hW' hz hi ha har har'
    (hp hC₁ (integral_nonneg (F₁.energyDensity_nonneg B₁)) h₁)
    (hp hC₂ (integral_nonneg (F₂.energyDensity_nonneg B₂)) h₂)
    (hp hC₃ (integral_nonneg (F₃.energyDensity_nonneg B₃)) h₃) hq
  refine ⟨W₁.lintegral_le h.isConnection₁ h0 h₁ m₁ ?_, fun b hab hb hb' =>
    W₂.lintegral_le h.isConnection₂ h0 h₂ m₂ ?_, W₃.lintegral_le h.isConnection₃ h0 h₃ m₃ ?_, hn,
      hn'⟩
  · rintro (k | k)
    · have h4 := W₁.ofReal_abs_integral_sliceEnergy (k := .inl k) h.isConnection₁
        (h.isSolutionOn_left k).isConnection h0 (b := 2 * r + 3 - a + 3) (by linarith)
        fun p (hp : a < 1 * p.1) => h.eventuallyEq_left k p (by linarith)
      refine (lintegral_mono_set ?_).trans (h4.symm.trans_le (ENNReal.ofReal_le_ofReal ?_))
      · exact fun x hx =>
          ⟨⟨hx.2.1, time_le_of_lt hX.isEndTime_left (by linarith) hx.1 hx.2.2⟩, hx.2.2⟩
      · show |∫ t in (1 * a)..(1 * (2 * r + 3 - a + 3)), (K k).bundle.sliceEnergy (D k) t| ≤ q
        rw [one_mul, one_mul, show 2 * r + 3 - a + 3 = 2 * r + 6 - a by ring, abs_of_nonneg
          (intervalIntegral.integral_nonneg (by linarith) fun t _ => sliceEnergy_nonneg _ _)]
        exact hn k
    · exact (lintegral_mono_set inter_subset_right).trans (n₁ k)
  · rintro (k | k)
    · obtain ⟨C, hC, hCB, -⟩ := W₃.exists_isConnection (k := .inl k) h.isConnection₃
      have h4 := W₂.ofReal_abs_integral_sliceEnergy (k := .inl k) h.isConnection₂
        (h.isSolutionOn_right k).isConnection h0 hab
        fun p (hp : a < 1 * p.1) => h.eventuallyEq_right k p (by linarith)
      refine (lintegral_mono_set ?_).trans (h4.symm.trans_le (ENNReal.ofReal_le_ofReal ?_))
      · exact fun x hx => ⟨⟨hx.2.1, hx.1⟩, hx.2.2⟩
      · show |∫ t in (1 * a)..(1 * b), (K' k).bundle.sliceEnergy (D' k) t| ≤ q
        rw [one_mul, one_mul]
        exact ((h.agreeOnNeck_right hX hY hW' (h.isSolutionOn_right k).isConnection hC
          (h.eventuallyEq_right k) hCB).abs_integral_left_le hab hb').trans (hn' k)
    · obtain ⟨C, hC, hCB, -⟩ := W₂.exists_isConnection (k := .inr k) h.isConnection₂
      have h4 := W₂.ofReal_abs_integral_sliceEnergy (k := .inr k) h.isConnection₂ hC h0 hab
        fun p (hp : a < -1 * p.1) => hCB p (show 1 ≤ -1 * p.1 by linarith)
      refine (lintegral_mono_set ?_).trans (h4.symm.trans_le (ENNReal.ofReal_le_ofReal ?_))
      · exact fun x hx => ⟨⟨hx.2.1, hx.1⟩, hx.2.2⟩
      · show |∫ t in (-1 * a)..(-1 * b), (K k).bundle.sliceEnergy C t| ≤ q
        rw [neg_one_mul, neg_one_mul]
        exact ((h.agreeOnNeck_left hX hY hW' (h.isSolutionOn_left k).isConnection hC
          (h.eventuallyEq_left k) hCB).abs_integral_right_le ha.le hab hb).trans (hn k)
  · rintro (k | k)
    · obtain ⟨C, hC, hCB, -⟩ := W₃.exists_isConnection (k := .inl k) h.isConnection₃
      have h4 := W₃.ofReal_abs_integral_sliceEnergy (k := .inl k) h.isConnection₃ hC h0
        (b := 2 * r' + 3 - a + 3) (by linarith)
        fun p (hp : a < -1 * p.1) => hCB p (show 1 ≤ -1 * p.1 by linarith)
      refine (lintegral_mono_set ?_).trans (h4.symm.trans_le (ENNReal.ofReal_le_ofReal ?_))
      · exact fun x hx =>
          ⟨⟨hx.2.1, time_le_of_lt hY.isEndTime_right (by linarith) hx.1 hx.2.2⟩, hx.2.2⟩
      · show |∫ t in (-1 * a)..(-1 * (2 * r' + 3 - a + 3)), (K' k).bundle.sliceEnergy C t| ≤ q
        rw [neg_one_mul, neg_one_mul]
        exact ((h.agreeOnNeck_right hX hY hW' (h.isSolutionOn_right k).isConnection hC
          (h.eventuallyEq_right k) hCB).abs_integral_right_le ha.le (by linarith)
            (by linarith)).trans (hn' k)
    · exact (lintegral_mono_set inter_subset_right).trans (n₃ k)

end Bound

section Many

variable [J.Boundaryless] [I.Boundaryless] [T2Space L₁] [SigmaCompactSpace L₁] [T2Space L₂]
  [SigmaCompactSpace L₂] [T2Space L₃] [SigmaCompactSpace L₃] {ι : Type*} {l : Filter ι}
  {r r' : ι → ℝ} {R : ι → Type*} [∀ i, TopologicalSpace (R i)] [∀ i, ChartedSpace H (R i)]
  [∀ i, IsManifold I ∞ (R i)] [∀ i, MeasurableSpace (R i)] [∀ i, BorelSpace (R i)]
  [∀ i, T2Space (R i)] [∀ i, SigmaCompactSpace (R i)] {T' : ∀ i, MetricFrame I (R i) 4}
  {s' : ∀ i, R i → ℝ} {F' : ∀ i, QuaternionBundle (T' i)} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {X : ∀ i, LongNeck T₁ s₁ (T' i) (s' i) (T i) (r i)}
  {Y : ∀ i, LongNeck T₂ s₂ T₃ s₃ (T' i) (r' i)}
  {W' : ∀ i, (F' i).Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {P₁ : Family F₁ Λ₁} {P₂ : Family F₂ Λ₂}
  {P₃ : Family F₃ Λ₃} {P' : ∀ i, Family (F' i) (Λ₂ × Λ₃)} {P : ∀ i, Family (F i) (Λ₁ × Λ₂ × Λ₃)}
  (h : LongNeck.IsDoubleStretching l X Y W₁ W₂ W₃ W' W P₁ P₂ P₃ P' P)
include h

/-- **The parts of solutions** on manifolds with two necks. -/
theorem LongNeck.IsDoubleStretching.exists_hasSolutionParts :
    ∃ a, 4 < a ∧ ∀ i, 1 < r i → 1 < r' i → ∀ z : (Λ₁ × Λ₂ × Λ₃) × (M i → FormSpace),
      (F i).IsConnection z.2 → ((P i).problem fun _ _ => (0 : Unit × Unit)).equation z = 0 →
        ∃ B₁ B₂ B₃ D D', (X i).HasSolutionParts (Y i) W₁ W₂ W₃ P₁ P₂ P₃ a z B₁ B₂ B₃ D D' := by
  obtain ⟨R₁, hR₁, h₁⟩ := h.isCylindrical₁.isAdapted.exists_forall_selfDualCurvature_add
  obtain ⟨R₂, hR₂, h₂⟩ := h.isCylindrical₂.isAdapted.exists_forall_selfDualCurvature_add
  obtain ⟨R₃, hR₃, h₃⟩ := h.isCylindrical₃.isAdapted.exists_forall_selfDualCurvature_add
  refine ⟨R₁ + R₂ + R₃ + 5, by linarith, fun i hr hr' z hz h0 => ?_⟩
  obtain ⟨B₁, B₂, B₃, hB, e₁, e₂, e₃⟩ := LongNeck.exists_hasParts (h.isGluedProblem_left i)
    (h.isGluedProblem_right i) rfl hr hr' hz h0
  have hX := h.joinsEnds_left i
  have hY := h.joinsEnds_right i
  have hW' := h.hasOuterEnds_right i
  have e₃' {x : L₃} (hx : s₃ x < 2 * r' i - 1) := e₃ x hx
    ((LongNeck.apply_right_eq hX hY hW' (by linarith)).trans_lt (by linarith))
  have g₁ (k : η) : ∃ D, (K k).term.IsSolutionOn (Icc (R₁ + R₂ + R₃ + 5)
      (2 * r i + 6 - (R₁ + R₂ + R₃ + 5))) D ∧
      ∀ p : ℝ × (K k).Slice, 1 ≤ 1 * p.1 → D =ᶠ[𝓝 p] B₁ ∘ (W₁.endAt (.inl k)).map :=
    W₁.exists_isSolutionOn (k := .inl k) hB.isConnection₁ (fun t ht => show 1 ≤ 1 * t by
      linarith [ht.1]) fun t ht y => h₁ _ _ hB.isConnection₁ (.inl k) t y
        (show R₁ < 1 * t by linarith [ht.1]) (e₁ _ ((hX.isEndTime_left.apply_inl_le
          (c := 2 * r i - 2) (by linarith) k (show 0 < 1 * t by linarith [ht.1])
            (show 1 * t ≤ _ by linarith [ht.2])).trans_lt (by linarith)))
  have g₂ (k : η') : ∃ D, (K' k).term.IsSolutionOn (Icc (R₁ + R₂ + R₃ + 5)
      (2 * r' i + 6 - (R₁ + R₂ + R₃ + 5))) D ∧
      ∀ p : ℝ × (K' k).Slice, 1 ≤ 1 * p.1 → D =ᶠ[𝓝 p] B₂ ∘ (W₂.endAt (.inl k)).map :=
    W₂.exists_isSolutionOn (k := .inl k) hB.isConnection₂ (fun t ht => show 1 ≤ 1 * t by
      linarith [ht.1]) fun t ht y => by
        have h4 := hY.isEndTime_left.apply_inl_le (c := 2 * r' i - 2) (by linarith) k
          (p := (t, y)) (show 0 < 1 * t by linarith [ht.1]) (show 1 * t ≤ _ by linarith [ht.2])
        exact h₂ _ _ hB.isConnection₂ (.inl k) t y (show R₂ < 1 * t by linarith [ht.1])
          (e₂ _ (h4.trans_lt (by linarith)) ((LongNeck.apply_left_map hX hY hW' k (p := (t, y))
            (show 0 < t by linarith [ht.1]) (h4.trans_lt (by linarith))).trans_lt (by linarith)))
  choose D hD hDB using g₁
  choose D' hD' hDB' using g₂
  simp only [one_mul] at hDB hDB'
  refine ⟨B₁, B₂, B₃, D, D', ⟨hB, e₁, e₂, fun x => e₃', hDB, hDB', fun k t y ht => ?_,
    fun k t y ht => ?_, hD, hD'⟩⟩
  · have h4 : R₁ + R₂ + R₃ + 5 < ε k * t := ht
    exact h₁ _ _ hB.isConnection₁ (.inr k) t y (show R₁ < ε k * t by linarith)
      (e₁ _ ((hX.isEndTime_left.apply_inr k (p := (t, y)) (by linarith)).trans_lt (by linarith)))
  · have h4 : R₁ + R₂ + R₃ + 5 < ε' k * t := ht
    exact h₃ _ _ hB.isConnection₃ (.inr k) t y (show R₃ < ε' k * t by linarith)
      (e₃' ((hY.isEndTime_right.apply_inr k (p := (t, y)) (by linarith)).trans_lt (by linarith)))

variable [Finite η] [Finite η'] [Finite κ] [Finite κ'] [∀ i, SigmaCompactSpace (M i)]

omit [∀ i, T2Space (R i)] in
/-- **The charge bounds the energies of solutions** on manifolds with two longer and longer necks,
on the pieces up to the other ends of the necks. -/
theorem LongNeck.IsDoubleStretching.exists_lintegral_le
    {z : ∀ i, (Λ₁ × Λ₂ × Λ₃) × (M i → FormSpace)} (hz : ∀ i, (F i).IsConnection (z i).2)
    {l₀ : Λ₁ × Λ₂ × Λ₃} (hl : Tendsto (fun i => (z i).1) l (𝓝 l₀))
    (hi : ∀ i, Integrable ((F i).chargeDensity (z i).2) (T i).volume)
    (hq : ∃ q, ∀ᶠ i in l, (F i).charge (z i).2 ≤ q) {a : ℝ} (ha : 4 < a) {B₁ : ι → L₁ → FormSpace}
    {B₂ : ι → L₂ → FormSpace} {B₃ : ι → L₃ → FormSpace}
    {D : ι → ∀ k, ℝ × (K k).Slice → FormSpace} {D' : ι → ∀ k, ℝ × (K' k).Slice → FormSpace}
    (hB : ∀ i, (X i).HasSolutionParts (Y i) W₁ W₂ W₃ P₁ P₂ P₃ a (z i) (B₁ i) (B₂ i) (B₃ i) (D i)
      (D' i)) :
    ∃ C : ℝ≥0, ∀ᶠ i in l,
      ∫⁻ x in {x | s₁ x < min (r i) (r' i)}, F₁.endDensity W₁.time (B₁ i) x ∂T₁.volume ≤ C ∧
      ∫⁻ x in {x | W₂.time x < min (r i) (r' i)}, F₂.endDensity W₂.time (B₂ i) x ∂T₂.volume ≤ C ∧
      ∫⁻ x in {x | s₃ x < min (r i) (r' i)}, F₃.endDensity W₃.time (B₃ i) x ∂T₃.volume ≤ C ∧
      (∀ k, ∫ t in a..(2 * r i + 6 - a), (K k).bundle.sliceEnergy (D i k) t ≤ C) ∧
      ∀ k, ∫ t in a..(2 * r' i + 6 - a), (K' k).bundle.sliceEnergy (D' i k) t ≤ C := by
  have := Fintype.ofFinite η
  have := Fintype.ofFinite η'
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  obtain ⟨C₁, hC₁, c₁, e₁⟩ :=
    P₁.exists_setIntegral_energyDensity_le l₀.1 (W₁.isEndSystem.isCompact_le a)
  obtain ⟨C₂, hC₂, c₂, e₂⟩ :=
    P₂.exists_setIntegral_energyDensity_le l₀.2.1 (W₂.isEndSystem.isCompact_le a)
  obtain ⟨C₃, hC₃, c₃, e₃⟩ :=
    P₃.exists_setIntegral_energyDensity_le l₀.2.2 (W₃.isEndSystem.isCompact_le a)
  obtain ⟨q, hq⟩ := hq
  set q' := 2 * Real.pi ^ 2 * q + c₁ + c₂ + c₃ + 2 * (∑ k, ((K k).term.bound : ℝ) +
    ∑ k, ((K' k).term.bound : ℝ) + ∑ k, ((N k).term.bound : ℝ) + ∑ k, ((N' k).term.bound : ℝ))
  set C := C₁.toNNReal + Fintype.card (η ⊕ κ) + (C₂.toNNReal + Fintype.card (η' ⊕ η)) +
    (C₃.toNNReal + Fintype.card (η' ⊕ κ')) + 1
  have hC {c : ℝ≥0} {n : ℕ} (h : c + n ≤ C) :
      (c + n) * ENNReal.ofReal q' ≤ (C * q'.toNNReal : ℝ≥0) := by
    rw [ENNReal.coe_mul]
    exact mul_le_mul_left (by exact_mod_cast h) _
  have hC' {x : ℝ} (hx : x ≤ q') : x ≤ (C * q'.toNNReal : ℝ≥0) :=
    (hx.trans (Real.le_coe_toNNReal q')).trans
      (NNReal.coe_le_coe.2 (le_mul_of_one_le_left' le_add_self))
  refine ⟨C * q'.toNNReal, ?_⟩
  filter_upwards [h.tendsto_left.eventually_gt_atTop a, h.tendsto_right.eventually_gt_atTop a,
    ((continuous_fst.tendsto l₀).comp hl).eventually e₁,
    (((continuous_fst.comp continuous_snd).tendsto l₀).comp hl).eventually e₂,
    (((continuous_snd.comp continuous_snd).tendsto l₀).comp hl).eventually e₃, hq]
    with i hr hr' g₁ g₂ g₃ hq
  have hX := h.joinsEnds_left i
  have hY := h.joinsEnds_right i
  have hW' := h.hasOuterEnds_right i
  have k₁ {x : L₁} (hx : W₁.time x ≤ a) : s₁ x < a :=
    hX.isEndTime_left.lt_of_lt (by linarith) (hx.trans_lt (lt_add_of_pos_right a three_pos))
  have k₂ {x : L₂} (hx : W₂.time x ≤ a) : s₂ x < a :=
    hY.isEndTime_left.lt_of_lt (by linarith) (hx.trans_lt (lt_add_of_pos_right a three_pos))
  have k₃ {x : L₃} (hx : W₃.time x ≤ a) : s₃ x < a :=
    hY.isEndTime_right.lt_of_lt (by linarith) (hx.trans_lt (lt_add_of_pos_right a three_pos))
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := (hB i).lintegral_le hX (h.hasOuterEnds_left i) hY hW' (hz i) (hi i)
    ha (by linarith) (by linarith) (Real.toNNReal_pos.2 hC₁) (Real.toNNReal_pos.2 hC₂)
    (Real.toNNReal_pos.2 hC₃) (q := q') (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    (by
      rw [Real.coe_toNNReal _ hC₁.le]
      exact g₁ (B₁ i) (hB i).isConnection₁ fun x hx =>
        (hB i).equation₁ x ((k₁ hx).trans (by linarith)))
    (by
      rw [Real.coe_toNNReal _ hC₂.le]
      exact g₂ (B₂ i) (hB i).isConnection₂ fun x hx =>
        (hB i).equation₂ x ((k₂ hx).trans (by linarith)) ((LongNeck.apply_left_le hX hY hW'
          (c := a) (by linarith) ((k₂ hx).trans (by linarith))
            (hx.trans (le_add_of_nonneg_right three_pos.le))).trans_lt (by linarith)))
    (by
      rw [Real.coe_toNNReal _ hC₃.le]
      exact g₃ (B₃ i) (hB i).isConnection₃ fun x hx =>
        (hB i).equation₃ x ((k₃ hx).trans (by linarith)))
    (by
      have := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * Real.pi ^ 2)
      linarith)
  have hm : min (r i) (r' i) ≤ r i := min_le_left _ _
  have hm' : min (r i) (r' i) ≤ r' i := min_le_right _ _
  refine ⟨(lintegral_mono_set ?_).trans (b₁.trans (hC ?_)), (lintegral_mono_set ?_).trans
    ((b₂ (min (r i) (r' i)) (le_min hr.le hr'.le) (by linarith) (by linarith)).trans (hC ?_)),
    (lintegral_mono_set ?_).trans (b₃.trans (hC ?_)), fun k => hC' (b₄ k), fun k => hC' (b₅ k)⟩
  · exact fun x (hx : s₁ x < _) => hx.trans_le (by linarith)
  · exact le_add_right (le_add_right le_self_add)
  · exact fun x (hx : W₂.time x < _) => hx.le
  · exact le_add_right (le_add_right le_add_self)
  · exact fun x (hx : s₃ x < _) => hx.trans_le (by linarith)
  · exact le_add_right le_add_self

end Many

end FurtherProofs.InstantonKnot

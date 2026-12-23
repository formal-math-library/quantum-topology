/-
Solutions on four-manifolds with two longer and longer necks have limits on the pieces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ExistsChain
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.HalfLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.SolutionParts

/-!
# Limits on two longer and longer necks

Three four-manifolds are joined in a row, and the lengths of both necks tend to infinity,
independently of each other.  Solutions with bounded charge have limits on the pieces, up to
bubbles.  In the necks and on the other ends they lose trajectories.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsLimitBefore.isCalmAt`: the ends at quiet
  times.
* `FurtherProofs.InstantonKnot.LongNeck.IsDoubleStretching.exists_isHalfLimit`: the limits.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

section Neck

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {ι : Type*} {l : Ultrafilter ι}

/-- Solutions on longer and longer necks break into chains between calm times. -/
private theorem SliceDatum.AgreeOnNeck.exists_isChain {N : SliceDatum J} [ConnectedSpace N.Slice]
    (hN : N.term.IsRegular) {c t t' : ι → ℝ} {D C : ι → ℝ × N.Slice → FormSpace}
    {u u' : N.CriticalClass} (h : ∀ i, N.AgreeOnNeck (c i) (D i) (C i)) (ht : Tendsto t l atTop)
    (ht' : Tendsto t' l atTop) (htc : ∀ᶠ i in l, t i + t' i ≤ c i)
    (hD : N.IsCalmAt l D (fun i => 1 * t i) u) (hC : N.IsCalmAt l C (fun i => -1 * t' i) u') {a : ℝ}
    (hs : ∀ i, N.term.IsSolutionOn (Icc a (c i - a)) (D i)) {E : ℝ}
    (hE : ∀ᶠ i in l, ∫ t in a..(c i - a), N.bundle.sliceEnergy (D i) t ≤ E) :
    ∃ q, N.IsChain l D (fun i => c i - t' i) u' t u q ∧
      Tendsto (fun i => N.bundle.intervalCharge (D i) (t i) (c i - t' i)) l (𝓝 q) := by
  simp only [one_mul, neg_one_mul] at hD hC
  refine (isSegment h ht ht' htc hD hC
    ⟨a, .of_forall fun i => (hs i).mono Ioo_subset_Icc_self⟩).exists_isChain hN ⟨E, ?_⟩
  filter_upwards [hE, ht.eventually_ge_atTop a, ht'.eventually_ge_atTop a, htc] with i h1 h2 h3 h4
  exact (intervalIntegral.integral_mono_interval h2 (by linarith) (by linarith)
    (ae_of_all _ (N.bundle.sliceEnergy_nonneg (D i)))
      ((hs i).isConnection.continuous_sliceEnergy.intervalIntegrable _ _)).trans h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {Λ Φ : Type*} [NormedAddCommGroup Λ]

/-- **Up to quiet times the ends are calm.** -/
theorem QuaternionBundle.Ends.IsLimitBefore.isCalmAt {W : F.Ends N ε}
    {P : Problem F.theory Λ Φ} {z : ι → Λ × (M → FormSpace)} {t : ι → ℝ} {z' : Λ × (M → FormSpace)}
    {u : ∀ k, (N k).CriticalClass} {m : ℕ} (h : W.IsLimitBefore P l z t z' u m)
    (ht : Tendsto t l atTop) (hq : ∀ δ > 0, ∃ R, ∀ r, ∀ᶠ n in l,
      ∫⁻ x in {x | R < W.time x ∧ W.time x < t n + r}, F.endDensity W.time (z n).2 x ∂T.volume ≤
        ENNReal.ofReal δ) (hz : ∀ i, F.IsConnection (z i).2) {k : κ}
    {D : ι → ℝ × (N k).Slice → FormSpace} (hD : ∀ i, (N k).bundle.cylinder.IsConnection (D i))
    (hDz : ∀ i (p : ℝ × (N k).Slice), 1 ≤ ε k * p.1 → D i =ᶠ[𝓝 p] (z i).2 ∘ (W.endAt k).map) :
    (N k).IsCalmAt l D (fun i => ε k * t i) (u k) := by
  refine W.isCalmAt hz hD hDz ht (W.tendsto_lintegral_of_quiet ht hq) fun δ hδ => ?_
  obtain ⟨S, hS⟩ := h.exists_isNear hδ
  filter_upwards [hS, ht.eventually_ge_atTop S] with i h1 h2
  have h3 : ε k * (ε k * t i) = t i := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  exact h1 k _ (h2.trans_eq h3.symm) h3.le

end Neck

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {L₁ : Type*} [TopologicalSpace L₁] [ChartedSpace H L₁] [IsManifold I ∞ L₁]
  {L₂ : Type*} [TopologicalSpace L₂] [ChartedSpace H L₂] [IsManifold I ∞ L₂]
  {L₃ : Type*} [TopologicalSpace L₃] [ChartedSpace H L₃] [IsManifold I ∞ L₃]
  {T₁ : MetricFrame I L₁ 4} {T₂ : MetricFrame I L₂ 4} {T₃ : MetricFrame I L₃ 4} {s₁ : L₁ → ℝ}
  {s₂ : L₂ → ℝ} {s₃ : L₃ → ℝ} {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂}
  {F₃ : QuaternionBundle T₃} {η η' κ κ' : Type*} {K : η → SliceDatum J} {K' : η' → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W₁ : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W₂ : F₂.Ends (Sum.elim K' K) (Sum.elim (fun _ => 1) fun _ => -1)}
  {W₃ : F₃.Ends (Sum.elim K' N') (Sum.elim (fun _ => -1) ε')}
  [MeasurableSpace L₁] [BorelSpace L₁] [MeasurableSpace L₂] [BorelSpace L₂] [MeasurableSpace L₃]
  [BorelSpace L₃]

section One

variable {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I ∞ R]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T' : MetricFrame I R 4} {T : MetricFrame I M 4} {s' : R → ℝ} {r r' : ℝ}
  {F' : QuaternionBundle T'} {F : QuaternionBundle T} {X : LongNeck T₁ s₁ T' s' T r}
  {Y : LongNeck T₂ s₂ T₃ s₃ T' r'}
  {W' : F'.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {A : M → FormSpace} {B₁ : L₁ → FormSpace}
  {B₂ : L₂ → FormSpace} {B₃ : L₃ → FormSpace}

omit [MeasurableSpace L₁] [BorelSpace L₁] [MeasurableSpace L₂] [BorelSpace L₂] [MeasurableSpace L₃]
  [BorelSpace L₃] in
/-- The outer ends of a connection with limits, seen from the pieces. -/
private theorem LongNeck.HasParts.exists_isNearAfter [I.Boundaryless] [J.Boundaryless]
    (h : X.HasParts Y F₁ F₂ F₃ A B₁ B₂ B₃)
    (hX : X.JoinsEnds F W₁ W') (hW : X.HasOuterEnds W₁ W' W) (hY : Y.JoinsEnds F' W₂ W₃)
    (hW' : Y.HasOuterEnds W₂ W₃ W') (hA : F.IsConnection A)
    (hi : Integrable (F.chargeDensity A) T.volume) {x : ∀ k, (Sum.elim N N' k).CriticalClass}
    (hx : ∀ δ > 0, ∃ R, ∀ k, W.IsNearAfter A k (x k) δ R) :
    (∀ k, (∀ δ > 0, ∃ R, W₁.IsNearAfter B₁ (.inr k) (x (.inl k)) δ R) ∧
      IntegrableOn (fun p => F₁.chargeDensity B₁ ((W₁.endAt (.inr k)).map p)) {p | 0 < ε k * p.1}
        (N k).frame.cylinder.volume) ∧
    ∀ k, (∀ δ > 0, ∃ R, W₃.IsNearAfter B₃ (.inr k) (x (.inr k)) δ R) ∧
      IntegrableOn (fun p => F₃.chargeDensity B₃ ((W₃.endAt (.inr k)).map p)) {p | 0 < ε' k * p.1}
        (N' k).frame.cylinder.volume := by
  have h1 (k : κ) (p : ℝ × (N k).Slice) (hp : 0 < ε k * p.1) : (W₁.endAt (.inr k)).map p ∈
      X.left.source ∧ B₁ =ᶠ[𝓝 ((W₁.endAt (.inr k)).map p)] A ∘ X.left := by
    have h1 := hX.isEndTime_left.apply_inr k hp
    rw [X.isNeckHalf_left.source_eq]
    exact ⟨h1.trans_lt (by linarith [X.pos]), h.eventuallyEq₁ _ (by linarith [X.pos])⟩
  have h3 (k : κ') (p : ℝ × (N' k).Slice) (hp : 0 < ε' k * p.1) : (W₃.endAt (.inr k)).map p ∈
      (Y.right.trans X.right).source ∧
        B₃ =ᶠ[𝓝 ((W₃.endAt (.inr k)).map p)] A ∘ Y.right.trans X.right := by
    have h1 := hY.isEndTime_right.apply_inr k hp
    have h2 := LongNeck.apply_right_eq hX hY hW' (h1.trans_lt (by linarith [Y.pos]))
    rw [OpenPartialHomeomorph.trans_source, Y.isNeckHalf_right.source_eq,
      X.isNeckHalf_right.source_eq]
    exact ⟨⟨h1.trans_lt (by linarith [Y.pos]), h2.trans_lt (by linarith [X.pos])⟩,
      h.eventuallyEq₃ _ (by linarith [Y.pos]) (by linarith [X.pos])⟩
  refine ⟨fun k => ⟨fun δ hδ => ?_, (W₁.endAt (.inr k)).integrableOn_chargeDensity
    hX.isIdentification_left hA hi le_rfl (h1 k)⟩, fun k => ⟨fun δ hδ => ?_,
      (W₃.endAt (.inr k)).integrableOn_chargeDensity
        (hY.isIdentification_right.trans hX.isIdentification_right) hA hi le_rfl (h3 k)⟩⟩
  · obtain ⟨S, hS⟩ := hx δ hδ
    refine ⟨max S 1, fun t (ht : max S 1 ≤ ε k * t) => ?_⟩
    obtain ⟨h4, h5⟩ := max_le_iff.1 ht
    have h6 : (W.toEnd (.inl k)).slice A t = (W₁.toEnd (.inr k)).slice B₁ t := funext fun y =>
      congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ)
        ((congrArg A (hW.apply_left k (t, y) (one_pos.trans_le h5))).trans
          (h1 k (t, y) (one_pos.trans_le h5)).2.eq_of_nhds.symm)
    exact h6 ▸ hS (.inl k) t h4
  · obtain ⟨S, hS⟩ := hx δ hδ
    refine ⟨max S 1, fun t (ht : max S 1 ≤ ε' k * t) => ?_⟩
    obtain ⟨h4, h5⟩ := max_le_iff.1 ht
    have h6 : (W.toEnd (.inr k)).slice A t = (W₃.toEnd (.inr k)).slice B₃ t := funext fun y =>
      congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ)
        ((congrArg A ((hW.apply_right k (t, y) (one_pos.trans_le h5)).trans
          (congrArg X.right (hW'.apply_right k (t, y) (one_pos.trans_le h5))))).trans
            (h3 k (t, y) (one_pos.trans_le h5)).2.eq_of_nhds.symm)
    exact h6 ▸ hS (.inr k) t h4

end One

variable [I.Boundaryless] [J.Boundaryless] [T2Space L₁] [SigmaCompactSpace L₁] [T2Space L₂]
  [SigmaCompactSpace L₂] [T2Space L₃] [SigmaCompactSpace L₃] {ι : Type*} {l : Ultrafilter ι}
  {r r' : ι → ℝ} {R : ι → Type*} [∀ i, TopologicalSpace (R i)] [∀ i, ChartedSpace H (R i)]
  [∀ i, IsManifold I ∞ (R i)] [∀ i, MeasurableSpace (R i)] [∀ i, BorelSpace (R i)]
  [∀ i, T2Space (R i)] [∀ i, SigmaCompactSpace (R i)] {T' : ∀ i, MetricFrame I (R i) 4}
  {s' : ∀ i, R i → ℝ} {F' : ∀ i, QuaternionBundle (T' i)} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, SigmaCompactSpace (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {X : ∀ i, LongNeck T₁ s₁ (T' i) (s' i) (T i) (r i)} {Y : ∀ i, LongNeck T₂ s₂ T₃ s₃ (T' i) (r' i)}
  {W' : ∀ i, (F' i).Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Λ₁ Λ₂ Λ₃ : Type*} [NormedAddCommGroup Λ₁]
  [NormedSpace ℝ Λ₁] [NormedAddCommGroup Λ₂] [NormedSpace ℝ Λ₂] [NormedAddCommGroup Λ₃]
  [NormedSpace ℝ Λ₃] [FiniteDimensional ℝ Λ₁] [FiniteDimensional ℝ Λ₂] [FiniteDimensional ℝ Λ₃]
  {P₁ : Family F₁ Λ₁} {P₂ : Family F₂ Λ₂} {P₃ : Family F₃ Λ₃}
  {P' : ∀ i, Family (F' i) (Λ₂ × Λ₃)} {P : ∀ i, Family (F i) (Λ₁ × Λ₂ × Λ₃)}
  [Finite η] [Finite η'] [Finite κ] [Finite κ'] [∀ k, ConnectedSpace (K k).Slice]
  [∀ k, ConnectedSpace (K' k).Slice] [∀ k, ConnectedSpace (N k).Slice]
  [∀ k, ConnectedSpace (N' k).Slice]

/-- **Solutions on two longer and longer necks** have limits on the pieces, up to bubbles.  On the
necks they break into chains of trajectories. -/
theorem LongNeck.IsDoubleStretching.exists_isHalfLimit
    (h : IsDoubleStretching l X Y W₁ W₂ W₃ W' W P₁ P₂ P₃ P' P) (hr : ∀ i, 1 < r i)
    (hr' : ∀ i, 1 < r' i) (hK : ∀ k, (K k).term.IsRegular) (hK' : ∀ k, (K' k).term.IsRegular)
    (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ k, (N' k).term.IsRegular)
    (hL₁ : ∀ U : Set L₁, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₁.time y)
    (hL₂ : ∀ U : Set L₂, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₂.time y)
    (hL₃ : ∀ U : Set L₃, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₃.time y)
    {z : ∀ i, (Λ₁ × Λ₂ × Λ₃) × (M i → FormSpace)} (hz : ∀ i, (F i).IsConnection (z i).2)
    (h0 : ∀ i, ((P i).problem fun _ _ => (0 : Unit × Unit)).equation (z i) = 0)
    {l₀ : Λ₁ × Λ₂ × Λ₃} (hl : Tendsto (fun i => (z i).1) l (𝓝 l₀))
    {x : ∀ k, (Sum.elim N N' k).CriticalClass}
    (hi : ∀ i, Integrable ((F i).chargeDensity (z i).2) (T i).volume)
    (hx : ∀ i, ∀ δ > 0, ∃ R, ∀ k, (W i).IsNearAfter (z i).2 k (x k) δ R)
    (hq : ∃ q, ∀ᶠ i in l, (F i).charge (z i).2 ≤ q) :
    ∃ z₁ t₁ b₁ u₁ m₁ q₁ z₂ t₂ b₂ u₂ m₂ z₃ t₃ b₃ u₃ m₃ q₃, ∃ (p : η → ℝ) (p' : η' → ℝ),
      W₁.IsHalfLimit (P₁.problem fun _ _ => (0 : Unit)) (l : Filter ι) z₁ t₁ (fun k => x (.inl k))
        (l₀.1, b₁) u₁ m₁ q₁ ∧
      W₂.IsLimitBefore (P₂.problem fun _ _ => (0 : Unit)) (l : Filter ι) z₂ t₂ (l₀.2.1, b₂) u₂ m₂ ∧
      W₃.IsHalfLimit (P₃.problem fun _ _ => (0 : Unit)) (l : Filter ι) z₃ t₃ (fun k => x (.inr k))
        (l₀.2.2, b₃) u₃ m₃ q₃ ∧
      (∀ k, ∃ D a b, (K k).IsChain (l : Filter ι) D b (u₂ (.inr k)) a (u₁ (.inl k)) (p k)) ∧
      (∀ k, ∃ D a b, (K' k).IsChain (l : Filter ι) D b (u₃ (.inl k)) a (u₂ (.inl k)) (p' k)) ∧
      Tendsto (fun i => (F i).charge (z i).2) l (𝓝 (F₁.charge b₁ + m₁ + ∑ᶠ k, q₁ k +
        (F₂.charge b₂ + m₂) + (F₃.charge b₃ + m₃ + ∑ᶠ k, q₃ k) + (∑ᶠ k, p k + ∑ᶠ k, p' k))) := by
  have := Fintype.ofFinite η
  have := Fintype.ofFinite η'
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  have c₁ : ∀ k, ConnectedSpace (Sum.elim K N k).Slice
    | .inl k => inferInstanceAs (ConnectedSpace (K k).Slice)
    | .inr k => inferInstanceAs (ConnectedSpace (N k).Slice)
  have c₂ : ∀ k, ConnectedSpace (Sum.elim K' K k).Slice
    | .inl k => inferInstanceAs (ConnectedSpace (K' k).Slice)
    | .inr k => inferInstanceAs (ConnectedSpace (K k).Slice)
  have c₃ : ∀ k, ConnectedSpace (Sum.elim K' N' k).Slice
    | .inl k => inferInstanceAs (ConnectedSpace (K' k).Slice)
    | .inr k => inferInstanceAs (ConnectedSpace (N' k).Slice)
  have g₁ : ∀ k, (Sum.elim K N k).term.IsRegular := Sum.rec hK hN
  have g₂ : ∀ k, (Sum.elim K' K k).term.IsRegular := Sum.rec hK' hK
  have g₃ : ∀ k, (Sum.elim K' N' k).term.IsRegular := Sum.rec hK' hN'
  obtain ⟨i₀⟩ := l.nonempty_of_neBot
  have hX := h.joinsEnds_left
  have hY := h.joinsEnds_right
  have hW' := h.hasOuterEnds_right
  obtain ⟨a, ha, h1⟩ := h.exists_hasSolutionParts
  choose B₁ B₂ B₃ D D' hB using fun i => h1 i (hr i) (hr' i) (z i) (hz i) (h0 i)
  choose n₁ n₃ using fun i => (hB i).exists_isNearAfter (hX i) (h.hasOuterEnds_left i) (hY i)
    (hW' i) (hz i) (hi i) (hx i)
  obtain ⟨C, hC⟩ := h.exists_lintegral_le hz hl hi hq ha hB
  have hρ : Tendsto (fun i => min (r i) (r' i)) l atTop := tendsto_atTop.2 fun b => by
    filter_upwards [h.tendsto_left.eventually_ge_atTop b, h.tendsto_right.eventually_ge_atTop b]
      with i h1 h2 using le_min h1 h2
  have hm (i : ι) : min (r i) (r' i) ≤ r i := min_le_left _ _
  have hm' (i : ι) : min (r i) (r' i) ≤ r' i := min_le_right _ _
  -- the first and the third piece
  obtain ⟨t₁, b₁, u₁, m₁, q₁, ht₁, hb₁⟩ := h.isCylindrical₁.isAdapted.exists_isHalfLimit
    (C := fun _ _ => (0 : Unit)) (N := N) (z := fun i => ((z i).1.1, B₁ i))
    (x := fun k => x (.inl k)) hL₁ g₁ (hX i₀).isEndTime_left hρ
    ((continuous_fst.tendsto l₀).comp hl) (fun i => (hB i).isConnection₁)
    (.of_forall fun i y (hy : s₁ y < min (r i) (r' i)) =>
      (hB i).equation₁ y (by linarith [hr i, hm i]))
    ⟨C, hC.mono fun i hi => hi.1⟩ (fun i k => (n₁ i k).1) fun i k => (n₁ i k).2
  obtain ⟨t₃, b₃, u₃, m₃, q₃, ht₃, hb₃⟩ := h.isCylindrical₃.isAdapted.exists_isHalfLimit
    (C := fun _ _ => (0 : Unit)) (N := N') (z := fun i => ((z i).1.2.2, B₃ i))
    (x := fun k => x (.inr k)) hL₃ g₃ (hY i₀).isEndTime_right hρ
    (((continuous_snd.comp continuous_snd).tendsto l₀).comp hl)
    (fun i => (hB i).isConnection₃) (.of_forall fun i y (hy : s₃ y < min (r i) (r' i)) =>
      (hB i).equation₃ y (by linarith [hr' i, hm' i]))
    ⟨C, hC.mono fun i hi => hi.2.2.1⟩ (fun i k => (n₃ i k).1) fun i k => (n₃ i k).2
  -- the second piece
  have hE : ∃ C : ℝ≥0, ∀ᶠ i in l, ∫⁻ x in {x | W₂.time x < min (r i) (r' i)},
      F₂.endDensity W₂.time (B₂ i) x ∂T₂.volume ≤ C := ⟨C, hC.mono fun i hi => hi.2.1⟩
  obtain ⟨t₂, ht₂, ht₂', hq₂⟩ := W₂.exists_quiet hρ (fun i => (hB i).isConnection₂) hE
  obtain ⟨u₂, b₂, m₂, hb₂⟩ := h.isCylindrical₂.isAdapted.exists_isLimitBefore
    (C := fun _ _ => (0 : Unit)) (z := fun i => ((z i).1.2.1, B₂ i)) hL₂ g₂
    (((continuous_fst.comp continuous_snd).tendsto l₀).comp hl) ht₂ (fun i => (hB i).isConnection₂)
    (fun b => by
      filter_upwards [ht₂' b, hρ.eventually_gt_atTop 0] with i h2 h3 y hy
      have h4 := hy.trans_le h2
      have h5 : s₂ y < min (r i) (r' i) :=
        (hY i).isEndTime_left.lt_of_lt h3 (h4.trans (lt_add_of_pos_right _ three_pos))
      exact (hB i).equation₂ y (by linarith [hr' i, hm' i]) ((LongNeck.apply_left_le (hX i) (hY i)
        (hW' i) h3.le (by linarith [hr' i, hm' i]) (by linarith)).trans_lt
          (by linarith [hr i, hm i])))
    (hE.imp fun C hC => by
      filter_upwards [hC, ht₂' 1] with i h2 h3
      exact (lintegral_mono_set fun y (hy : W₂.time y ≤ t₂ i) =>
        show W₂.time y < _ by linarith).trans h2) hq₂
  -- the necks
  have hneck (k : η) : ∃ q, (K k).IsChain (l : Filter ι) (fun i => D i k)
      (fun i => 2 * r i + 6 - t₂ i) (u₂ (.inr k)) t₁ (u₁ (.inl k)) q ∧ Tendsto (fun i =>
        (K k).bundle.intervalCharge (D i k) (t₁ i) (2 * r i + 6 - t₂ i)) l (𝓝 q) := by
    have h2 (i : ι) : ∃ C, (K k).bundle.cylinder.IsConnection C ∧
        ∀ p : ℝ × (K k).Slice, 1 ≤ -1 * p.1 → C =ᶠ[𝓝 p] B₂ i ∘ (W₂.endAt (.inr k)).map :=
      (W₂.exists_isConnection (k := .inr k) (hB i).isConnection₂).imp fun C hC => ⟨hC.1, hC.2.1⟩
    choose C' hC' hCB using h2
    refine SliceDatum.AgreeOnNeck.exists_isChain (hK k) (fun i => (hB i).agreeOnNeck_left (hX i)
      (hY i) (hW' i) ((hB i).isSolutionOn_left k).isConnection (hC' i) ((hB i).eventuallyEq_left k)
        (hCB i)) hb₁.tendsto ht₂ ?_ ?_ ?_ (fun i => (hB i).isSolutionOn_left k)
          (hC.mono fun i hi => hi.2.2.2.1 k)
    · filter_upwards [ht₁ 0, ht₂' 0] with i h2 h3
      linarith [hm i, hr i]
    · exact hb₁.isCalmAt (k := .inl k) hb₁.tendsto (fun δ hδ => hb₁.exists_lintegral_le hδ)
        (fun i => (hB i).isConnection₁) (fun i => ((hB i).isSolutionOn_left k).isConnection)
        fun i p (hp : 1 ≤ 1 * p.1) => (hB i).eventuallyEq_left k p (by linarith)
    · exact hb₂.isCalmAt (k := .inr k) ht₂ hq₂ (fun i => (hB i).isConnection₂) hC' hCB
  have hneck' (k : η') : ∃ q, (K' k).IsChain (l : Filter ι) (fun i => D' i k)
      (fun i => 2 * r' i + 6 - t₃ i) (u₃ (.inl k)) t₂ (u₂ (.inl k)) q ∧ Tendsto (fun i =>
        (K' k).bundle.intervalCharge (D' i k) (t₂ i) (2 * r' i + 6 - t₃ i)) l (𝓝 q) := by
    have h2 (i : ι) : ∃ C, (K' k).bundle.cylinder.IsConnection C ∧
        ∀ p : ℝ × (K' k).Slice, 1 ≤ -1 * p.1 → C =ᶠ[𝓝 p] B₃ i ∘ (W₃.endAt (.inl k)).map :=
      (W₃.exists_isConnection (k := .inl k) (hB i).isConnection₃).imp fun C hC => ⟨hC.1, hC.2.1⟩
    choose C' hC' hCB using h2
    refine SliceDatum.AgreeOnNeck.exists_isChain (hK' k) (fun i => (hB i).agreeOnNeck_right (hX i)
      (hY i) (hW' i) ((hB i).isSolutionOn_right k).isConnection (hC' i)
        ((hB i).eventuallyEq_right k) (hCB i)) ht₂ hb₃.tendsto ?_ ?_ ?_
          (fun i => (hB i).isSolutionOn_right k) (hC.mono fun i hi => hi.2.2.2.2 k)
    · filter_upwards [ht₃ 0, ht₂' 0] with i h2 h3
      linarith [hm' i, hr' i]
    · exact hb₂.isCalmAt (k := .inl k) ht₂ hq₂ (fun i => (hB i).isConnection₂)
        (fun i => ((hB i).isSolutionOn_right k).isConnection)
        fun i p (hp : 1 ≤ 1 * p.1) => (hB i).eventuallyEq_right k p (by linarith)
    · exact hb₃.isCalmAt (k := .inl k) hb₃.tendsto (fun δ hδ => hb₃.exists_lintegral_le hδ)
        (fun i => (hB i).isConnection₃) hC' hCB
  choose p hp hpc using hneck
  choose p' hp' hpc' using hneck'
  refine ⟨_, t₁, b₁, u₁, m₁, q₁, _, t₂, b₂, u₂, m₂, _, t₃, b₃, u₃, m₃, q₃, p, p', hb₁, hb₂, hb₃,
    fun k => ⟨_, _, _, hp k⟩, fun k => ⟨_, _, _, hp' k⟩, ?_⟩
  simp only [finsum_eq_sum_of_fintype]
  refine ((((hb₁.tendsto_charge.add (tendsto_finsetSum _ fun k _ => hb₁.tendsto_end k)).add
    hb₂.tendsto_charge).add (hb₃.tendsto_charge.add
      (tendsto_finsetSum _ fun k _ => hb₃.tendsto_end k))).add ((tendsto_finsetSum _ fun k _ =>
        hpc k).add (tendsto_finsetSum _ fun k _ => hpc' k))).congr' ?_
  filter_upwards [ht₁ 0, ht₂' 0, ht₃ 0, hb₁.tendsto.eventually_gt_atTop 4,
    ht₂.eventually_gt_atTop 4, hb₃.tendsto.eventually_gt_atTop 4] with i h1 h2 h3 h4 h5 h6
  rw [(hB i).charge_eq (hX i) (h.hasOuterEnds_left i) (hY i) (hW' i) (hz i) (hi i)
    (fun k => ((hB i).isSolutionOn_left k).isConnection)
    (fun k => ((hB i).isSolutionOn_right k).isConnection) (hB i).eventuallyEq_left
    (hB i).eventuallyEq_right h4 h5 h6 (by linarith [hm i, hr i]) (by linarith [hm' i, hr' i])]
  ring

end FurtherProofs.InstantonKnot

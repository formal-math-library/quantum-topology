/-
Solutions on a four-manifold with long necks break into trajectories on the necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.EndEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Segment

/-!
# Segments in necks

Some of the ends of two four-manifolds are joined in long necks.  A family of solutions with less
and less energy near a time on the left and near a time on the right has a segment on each neck.
The charge of a connection is the sum of those on a piece of each half, on the other ends and on the
necks.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.charge_eq`: the charge.
* `FurtherProofs.InstantonKnot.LongNeck.exists_isSegment`: the segments.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open QuaternionBundle

section Neck

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T r}
  {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {A : M → FormSpace} {B : L → FormSpace} {B' : R → FormSpace}

/-- On the neck the connections on the halves agree. -/
private theorem JoinsEnds.comp_left_eventuallyEq (hX : X.JoinsEnds F W' W'')
    (hB : ∀ x, s x ≤ 2 * r - 1 → B =ᶠ[𝓝 x] A ∘ X.left)
    (hB' : ∀ x, s' x ≤ 2 * r - 1 → B' =ᶠ[𝓝 x] A ∘ X.right) (k : η) {p : ℝ × (K k).Slice}
    (hp : p.1 ∈ Icc 4 (2 * r + 2)) : B ∘ (W'.endAt (.inl k)).map =ᶠ[𝓝 p]
      B' ∘ (W''.endAt (.inl k)).map ∘ translate (K k).Slice (-(2 * r + 6)) := by
  have hr : 1 ≤ r := by linarith [hp.1, hp.2]
  have h0 : 0 < 1 * p.1 := by linarith [hp.1]
  set q : ℝ × (K k).Slice := translate (K k).Slice (-(2 * r + 6)) p
  have hq : q.1 = p.1 - (2 * r + 6) := (sub_eq_add_neg _ _).symm
  have h1 : 0 < -1 * q.1 := by linarith [hp.2]
  have h2 := hX.isEndTime_left.apply_inl_le (by linarith : 0 ≤ 2 * r - 1) k h0 (by linarith [hp.2])
  have h3 := hX.isEndTime_right.apply_inl_le (by linarith : 0 ≤ 2 * r - 1) k h1 (by linarith [hp.1])
  have h4 : ContinuousAt (W'.endAt (.inl k)).map p :=
    (W'.endAt (.inl k)).map.continuousAt (((W'.endAt (.inl k)).mem_source_map p).2 h0)
  have h5 : ContinuousAt ((W''.endAt (.inl k)).map ∘ translate (K k).Slice (-(2 * r + 6))) p :=
    ContinuousAt.comp (f := translate (K k).Slice (-(2 * r + 6)))
      ((W''.endAt (.inl k)).map.continuousAt (((W''.endAt (.inl k)).mem_source_map q).2 h1))
      ((translate (K k).Slice (-(2 * r + 6))).continuousAt (mem_univ p))
  filter_upwards [h4.eventually (hB _ h2), h5.eventually (hB' _ h3), continuousAt_fst.eventually
    (Ioo_mem_nhds (by linarith [hp.1] : 3 < p.1) (by linarith [hp.2] : p.1 < 2 * r + 3))]
    with y h6 h7 h8
  exact h6.trans ((congrArg A (hX.apply_neck k y.1 y.2 h8)).trans h7.symm)

/-- **Connections on the cylinder** which belong to those on the halves agree on the neck. -/
theorem JoinsEnds.eventuallyEq_comp_translate (hX : X.JoinsEnds F W' W'')
    (hB : ∀ x, s x ≤ 2 * r - 1 → B =ᶠ[𝓝 x] A ∘ X.left)
    (hB' : ∀ x, s' x ≤ 2 * r - 1 → B' =ᶠ[𝓝 x] A ∘ X.right) (k : η)
    {D D' : ℝ × (K k).Slice → FormSpace}
    (hD : ∀ p : ℝ × (K k).Slice, 1 ≤ p.1 → D =ᶠ[𝓝 p] B ∘ (W'.endAt (.inl k)).map)
    (hD' : ∀ p : ℝ × (K k).Slice, 1 ≤ -1 * p.1 → D' =ᶠ[𝓝 p] B' ∘ (W''.endAt (.inl k)).map)
    {p : ℝ × (K k).Slice} (hp : p.1 ∈ Icc 4 (2 * r + 2)) :
    D =ᶠ[𝓝 p] D' ∘ translate (K k).Slice (-(2 * r + 6)) := by
  have h1 : ContinuousAt (translate (K k).Slice (-(2 * r + 6))) p :=
    (translate (K k).Slice (-(2 * r + 6))).continuousAt (mem_univ p)
  exact (hD p (by linarith [hp.1])).trans ((hX.comp_left_eventuallyEq hB hB' k hp).trans
    ((h1.eventually (hD' _ (by
      show 1 ≤ -1 * (p.1 + -(2 * r + 6))
      linarith [hp.2]))).mono fun _ h => h.symm))

/-- **The energies of the slices** on the neck. -/
theorem JoinsEnds.sliceEnergy_eq [J.Boundaryless] (hX : X.JoinsEnds F W' W'')
    (hB : ∀ x, s x ≤ 2 * r - 1 → B =ᶠ[𝓝 x] A ∘ X.left)
    (hB' : ∀ x, s' x ≤ 2 * r - 1 → B' =ᶠ[𝓝 x] A ∘ X.right) (k : η)
    {D D' : ℝ × (K k).Slice → FormSpace}
    (hD : ∀ p : ℝ × (K k).Slice, 1 ≤ p.1 → D =ᶠ[𝓝 p] B ∘ (W'.endAt (.inl k)).map)
    (hD' : ∀ p : ℝ × (K k).Slice, 1 ≤ -1 * p.1 → D' =ᶠ[𝓝 p] B' ∘ (W''.endAt (.inl k)).map)
    (hc : (K k).bundle.cylinder.IsConnection D') {τ : ℝ} (hτ : τ ∈ Icc 4 (2 * r + 2)) :
    (K k).bundle.sliceEnergy D τ = (K k).bundle.sliceEnergy D' (τ + -(2 * r + 6)) := by
  rw [← hc.sliceEnergy_comp_translate]
  exact integral_congr_ae (.of_forall fun y => by
    simp only [curvature_congr (hX.eventuallyEq_comp_translate hB hB' k hD hD' (p := (τ, y)) hτ)])

end Neck

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂}
  {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ}

section Charge

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold I₁ L] [SigmaCompactSpace L]
  {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I₂ R] [SigmaCompactSpace R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T r}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {A : M → FormSpace} {B : L → FormSpace} {B' : R → FormSpace}

/-- **The charge of a connection** is the sum of those on a piece of each half, on the other ends
and on the necks. -/
theorem JoinsEnds.charge_eq [Fintype η] [Fintype κ] [Fintype κ'] (hX : X.JoinsEnds F W' W'')
    (hA : F.IsConnection A) (hi : Integrable (F.chargeDensity A) T.volume) (hBc : F'.IsConnection B)
    (hB : ∀ x, s x ≤ 2 * r - 1 → B =ᶠ[𝓝 x] A ∘ X.left)
    (hB' : ∀ x, s' x ≤ 2 * r - 1 → B' =ᶠ[𝓝 x] A ∘ X.right)
    {D : ∀ k, ℝ × (K k).Slice → FormSpace}
    (hD : ∀ k (p : ℝ × (K k).Slice), 1 ≤ p.1 → D k =ᶠ[𝓝 p] B ∘ (W'.endAt (.inl k)).map) {t t' : ℝ}
    (ht : t ∈ Ico 1 (r + 3)) (ht' : t' ∈ Ico 4 (r + 3)) :
    F.charge A =
      (2 * Real.pi ^ 2)⁻¹ * (∫ x in {x | W'.time x ≤ t}, F'.chargeDensity B x ∂T'.volume +
        ∑ k, ∫ p in {p | t < ε k * p.1}, F'.chargeDensity B ((W'.endAt (.inr k)).map p)
          ∂(N k).frame.cylinder.volume) +
      (2 * Real.pi ^ 2)⁻¹ * (∫ x in {x | W''.time x ≤ t'}, F''.chargeDensity B' x ∂T''.volume +
        ∑ k, ∫ p in {p | t' < ε' k * p.1}, F''.chargeDensity B' ((W''.endAt (.inr k)).map p)
          ∂(N' k).frame.cylinder.volume) +
      ∑ k, (K k).bundle.intervalCharge (D k) t (2 * r + 6 - t') := by
  have hr : 1 < r := by linarith [ht'.1, ht'.2]
  have hL {x : L} (hx : s x ≤ 2 * r - 1) :
      F.chargeDensity A (X.left x) = F'.chargeDensity B x := by
    rw [chargeDensity_congr (hB x hx), chargeDensity_comp hX.isIdentification_left (by
      rw [X.isNeckHalf_left.source_eq]
      exact hx.trans_lt (sub_one_lt _)) (hA.1.isDiffAt _)]
  have hR {x : R} (hx : s' x ≤ 2 * r - 1) :
      F.chargeDensity A (X.right x) = F''.chargeDensity B' x := by
    rw [chargeDensity_congr (hB' x hx), chargeDensity_comp hX.isIdentification_right (by
      rw [X.isNeckHalf_right.source_eq]
      exact hx.trans_lt (sub_one_lt _)) (hA.1.isDiffAt _)]
  rw [charge, hX.integral_eq_add (continuous_chargeDensity hA) hi ⟨by linarith [ht.1], ht.2⟩
    ⟨by linarith [ht'.1], ht'.2⟩, mul_add, mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg _ (congrArg₂ (· + ·) ?_ ?_))
    (congrArg _ (congrArg₂ (· + ·) ?_ ?_))) (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
  · exact setIntegral_congr_fun (measurableSet_le W'.isEndSystem.contMDiff.continuous.measurable
      measurable_const) fun x hx => hL (by
        linarith [hX.isEndTime_left.lt_of_lt (c := r) (by linarith) (hx.trans_lt ht.2)])
  · refine Finset.sum_congr rfl fun k _ => setIntegral_congr_fun
      (measurableSet_lt measurable_const (measurable_fst.const_mul (ε k)))
      fun p (hp : t < ε k * p.1) => hL ?_
    linarith [hX.isEndTime_left.apply_inr k (p := p) (by linarith [ht.1])]
  · exact setIntegral_congr_fun (measurableSet_le W''.isEndSystem.contMDiff.continuous.measurable
      measurable_const) fun x hx => hR (by
        linarith [hX.isEndTime_right.lt_of_lt (c := r) (by linarith) (hx.trans_lt ht'.2)])
  · refine Finset.sum_congr rfl fun k _ => setIntegral_congr_fun
      (measurableSet_lt measurable_const (measurable_fst.const_mul (ε' k)))
      fun p (hp : t' < ε' k * p.1) => hR ?_
    linarith [hX.isEndTime_right.apply_inr k (p := p) (by linarith [ht'.1])]
  · refine intervalIntegral.integral_congr fun u hu => integral_congr_ae (.of_forall fun y => ?_)
    rw [uIcc_of_le (by linarith [ht.2, ht'.2])] at hu
    have h0 : 0 < u := by linarith [ht.1, hu.1]
    have h1 : s ((W'.endAt (.inl k)).map (u, y)) ≤ 2 * r - 1 :=
      hX.isEndTime_left.apply_inl_le (by linarith) k (p := (u, y)) (by simpa using h0) (by
        rw [one_mul]
        linarith [hu.2, ht'.1])
    exact (hL h1).trans ((chargeDensity_congr (hD k (u, y) (ht.1.trans hu.1))).trans
      (chargeDensity_comp (W'.endAt (.inl k)).isIdentification
        (((W'.endAt (.inl k)).mem_source_map _).2 (by simpa using h0)) (hBc.1.isDiffAt _))).symm

end Charge

section Segment

variable {ι : Type*} {l : Filter ι}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)]
  {L : ι → Type*} [∀ i, TopologicalSpace (L i)] [∀ i, ChartedSpace H₁ (L i)]
  [∀ i, IsManifold I₁ ∞ (L i)] [∀ i, MeasurableSpace (L i)] [∀ i, BorelSpace (L i)]
  [∀ i, BoundarylessManifold I₁ (L i)]
  {R : ι → Type*} [∀ i, TopologicalSpace (R i)] [∀ i, ChartedSpace H₂ (R i)]
  [∀ i, IsManifold I₂ ∞ (R i)] [∀ i, MeasurableSpace (R i)] [∀ i, BorelSpace (R i)]
  [∀ i, BoundarylessManifold I₂ (R i)]
  {T : ∀ i, MetricFrame I (M i) 4} {T' : ∀ i, MetricFrame I₁ (L i) 4}
  {T'' : ∀ i, MetricFrame I₂ (R i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {F' : ∀ i, QuaternionBundle (T' i)} {F'' : ∀ i, QuaternionBundle (T'' i)}
  {s : ∀ i, L i → ℝ} {s' : ∀ i, R i → ℝ} {r : ι → ℝ}
  {X : ∀ i, LongNeck (T' i) (s i) (T'' i) (s' i) (T i) (r i)}
  {W' : ∀ i, (F' i).Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : ∀ i, (F'' i).Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {A : ∀ i, M i → FormSpace} {B : ∀ i, L i → FormSpace} {B' : ∀ i, R i → FormSpace}

/-- **The neck between two quiet times** is a segment. -/
theorem exists_isSegment (hX : ∀ i, (X i).JoinsEnds (F i) (W' i) (W'' i)) (k : η)
    (hB : ∀ i, (F' i).IsConnection (B i)) (hB' : ∀ i, (F'' i).IsConnection (B' i))
    (hBA : ∀ i x, s i x ≤ 2 * r i - 1 → B i =ᶠ[𝓝 x] A i ∘ (X i).left)
    (hBA' : ∀ i x, s' i x ≤ 2 * r i - 1 → B' i =ᶠ[𝓝 x] A i ∘ (X i).right)
    {t t' : ι → ℝ} (ht : Tendsto t l atTop) (ht' : Tendsto t' l atTop)
    (htt' : ∀ b, ∀ᶠ i in l, t i + b ≤ 2 * r i + 6 - t' i) {u u' : (K k).CriticalClass}
    (hu : ∀ δ > 0, ∀ᶠ i in l, (K k).IsNear δ (((W' i).toEnd (.inl k)).slice (B i) (t i)) u)
    (hu' : ∀ δ > 0, ∀ᶠ i in l,
      (K k).IsNear δ (((W'' i).toEnd (.inl k)).slice (B' i) (-t' i)) u')
    (hq : ∀ b, Tendsto (fun i => ∫⁻ x in {x | |(W' i).time x - t i| ≤ b},
      (F' i).endDensity (W' i).time (B i) x ∂(T' i).volume) l (𝓝 0))
    (hq' : ∀ b, Tendsto (fun i => ∫⁻ x in {x | |(W'' i).time x - t' i| ≤ b},
      (F'' i).endDensity (W'' i).time (B' i) x ∂(T'' i).volume) l (𝓝 0))
    (hs : ∃ R, ∀ᶠ i in l, ∀ (τ : ℝ) (y : (K k).Slice), R < τ → τ < 2 * r i + 2 → ∀ j : Fin 3,
      (F' i).selfDualCurvature (B i) j (((W' i).endAt (.inl k)).map (τ, y)) +
        (K k).term.toFun (((W' i).toEnd (.inl k)).slice (B i) τ) y j = 0) :
    ∃ D : ι → ℝ × (K k).Slice → FormSpace, (∀ i (p : ℝ × (K k).Slice), 1 ≤ p.1 →
      D i =ᶠ[𝓝 p] B i ∘ ((W' i).endAt (.inl k)).map) ∧
        (K k).IsSegment l D t (fun i => 2 * r i + 6 - t' i) u u' := by
  -- the connections on the cylinder
  have h1 (i : ι) : ∃ D, (K k).bundle.cylinder.IsConnection D ∧
      (∀ p : ℝ × (K k).Slice, 1 ≤ 1 * p.1 → D =ᶠ[𝓝 p] B i ∘ ((W' i).endAt (.inl k)).map) ∧
      ∀ t : ℝ, 1 ≤ 1 * t → timeSlice D t = ((W' i).toEnd (.inl k)).slice (B i) t ∧ ∀ y j,
        (K k).bundle.cylinder.selfDualCurvature D j (t, y) =
          (F' i).selfDualCurvature (B i) j (((W' i).endAt (.inl k)).map (t, y)) :=
    (W' i).exists_isConnection (k := .inl k) (hB i)
  have h2 (i : ι) : ∃ D, (K k).bundle.cylinder.IsConnection D ∧
      (∀ p : ℝ × (K k).Slice, 1 ≤ -1 * p.1 → D =ᶠ[𝓝 p] B' i ∘ ((W'' i).endAt (.inl k)).map) ∧
      ∀ t : ℝ, 1 ≤ -1 * t → timeSlice D t = ((W'' i).toEnd (.inl k)).slice (B' i) t ∧ _ :=
    (W'' i).exists_isConnection (k := .inl k) (hB' i)
  choose D hD hDB hDs using h1
  choose C hC hCB hCs using h2
  simp only [one_mul] at hDB hDs
  -- the two connections agree on the neck
  have hDC (i : ι) (p : ℝ × (K k).Slice) (hp : p.1 ∈ Icc 4 (2 * r i + 2)) :
      D i =ᶠ[𝓝 p] C i ∘ translate (K k).Slice (-(2 * r i + 6)) :=
    (hX i).eventuallyEq_comp_translate (hBA i) (hBA' i) k (hDB i) (hCB i) hp
  have hDE (i : ι) {τ : ℝ} (hτ : τ ∈ Icc 4 (2 * r i + 2)) : (K k).bundle.sliceEnergy (D i) τ =
      (K k).bundle.sliceEnergy (C i) (τ + -(2 * r i + 6)) :=
    (hX i).sliceEnergy_eq (hBA i) (hBA' i) k (hDB i) (hCB i) (hC i) hτ
  have h0 {f : ι → ℝ} {g : ι → ℝ≥0∞} (hf : ∀ i, 0 ≤ f i) (hg : Tendsto g l (𝓝 0))
      (hfg : ∀ᶠ i in l, ENNReal.ofReal (f i) ≤ g i) : Tendsto f l (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
        (.of_forall fun _ => zero_le) hfg)
    exact h1.congr fun i => ENNReal.toReal_ofReal (hf i)
  refine ⟨D, hDB, hD, fun b => ?_, (htt' 0).mono fun i hi => by linarith, ⟨fun {b} hb => ?_,
    fun {δ} hδ => ?_⟩, ⟨fun {b} hb => ?_, fun {δ} hδ => ?_⟩⟩
  · obtain ⟨R, hR⟩ := hs
    filter_upwards [hR, ht.eventually_ge_atTop (|R| + |b| + 2), ht'.eventually_ge_atTop (|b| + 5)]
      with i hi h1 h2
    refine ⟨hD i, fun τ hτ y j => ?_⟩
    have h3 : 1 ≤ τ := by linarith [hτ.1, abs_nonneg R, le_abs_self b]
    have h4 := hi τ y (by linarith [hτ.1, le_abs_self R, le_abs_self b])
      (by linarith [hτ.2, le_abs_self b]) j
    obtain ⟨h5, h6⟩ := hDs i τ h3
    exact (congrArg₂ (fun a b => a + (K k).term.toFun b y j) (h6 y j) h5).trans h4
  · refine h0 (fun i => intervalIntegral.integral_nonneg (by linarith) fun τ _ =>
      sliceEnergy_nonneg _ _) (hq b) ?_
    filter_upwards [ht.eventually_ge_atTop (b + 1)] with i hi
    have h1 := (W' i).ofReal_integral_sliceEnergy_le (k := .inl k) (hB i) (hD i)
      (fun p hp => hDB i p (by simpa using hp)) hb hi
    simpa using h1.trans (lintegral_mono_set inter_subset_left)
  · filter_upwards [hu δ hδ, ht.eventually_ge_atTop 1] with i hi h1
    exact (hDs i _ h1).1 ▸ hi
  · refine h0 (fun i => intervalIntegral.integral_nonneg (by linarith) fun τ _ =>
      sliceEnergy_nonneg _ _) (hq' b) ?_
    filter_upwards [ht.eventually_ge_atTop 4, ht'.eventually_ge_atTop (b + 4), htt' b]
      with i h1 h2 h3
    have h4 : ENNReal.ofReal (∫ τ in (-1 * t' i - b)..(-1 * t' i + b),
        (K k).bundle.sliceEnergy (C i) τ) ≤ _ :=
      (W'' i).ofReal_integral_sliceEnergy_le (k := .inl k) (hB' i) (hC i) (hCB i) hb
        (by linarith : b + 1 ≤ t' i)
    refine (congrArg ENNReal.ofReal ?_).trans_le (h4.trans (lintegral_mono_set inter_subset_left))
    have h5 : -1 * t' i - b = 2 * r i + 6 - t' i - b + -(2 * r i + 6) := by ring
    have h6 : -1 * t' i + b = 2 * r i + 6 - t' i + b + -(2 * r i + 6) := by ring
    rw [h5, h6, ← intervalIntegral.integral_comp_add_right]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le (by linarith)] at hτ
    exact hDE i ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  · filter_upwards [hu' δ hδ, ht.eventually_ge_atTop 4, ht'.eventually_ge_atTop 4, htt' 0]
      with i hi h1 h2 h3
    have h4 : timeSlice (D i) (2 * r i + 6 - t' i) = timeSlice (C i) (-t' i) := funext fun y => by
      have h5 := (hDC i (2 * r i + 6 - t' i, y) ⟨by linarith, by linarith⟩).eq_of_nhds
      have h6 : translate (K k).Slice (-(2 * r i + 6)) (2 * r i + 6 - t' i, y) = (-t' i, y) :=
        Prod.ext (show 2 * r i + 6 - t' i + -(2 * r i + 6) = -t' i by ring) rfl
      rw [timeSlice, h5, Function.comp_apply, h6, timeSlice]
    exact (h4.trans (hCs i _ (by linarith : 1 ≤ -1 * -t' i)).1) ▸ hi

end Segment

end FurtherProofs.InstantonKnot.LongNeck

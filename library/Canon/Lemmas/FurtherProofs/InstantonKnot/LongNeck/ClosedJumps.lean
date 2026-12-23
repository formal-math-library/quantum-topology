/-
Gauge transformations with given jumps on the necks of a closed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Integral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Asymptotic
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Jumps
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.MatchedGlue
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NearLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.OtherMetric

/-!
# Jumps on closed manifolds

Let all ends of two four-manifolds be joined in long necks.  Gauge transformations of the slices of
the necks which carry the limits of a connection on the one half to those of a connection on the
other half are jumps if the charges fit: the sum of the two charges is that of the bundle on the
closed manifold.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.areJumps_of_charge`: the theorem for connections which do
  not depend on the time far out.
* `FurtherProofs.InstantonKnot.LongNeck.canBeJoined_of_charge`: the theorem for solutions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace lateTime lateTime_pos_iff)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] {T' : MetricFrame I₁ L 4} {F' : QuaternionBundle T'} {s : L → ℝ}

/-- Identifications carry transforms to transforms. -/
private theorem gaugeTransform_comp {j : OpenPartialHomeomorph L M}
    (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j) {x : L} (hx : x ∈ j.source)
    {u : M → ℍ[ℝ]} (hu : F.IsDiffAt u (j x)) (A : M → FormSpace) :
    F'.gaugeTransform (u ∘ j) (A ∘ j) x = F.gaugeTransform u A (j x) := by
  ext i : 1
  rw [gaugeTransform_apply, gaugeTransform_apply, hj.deriv_comp hx hu, Function.comp_apply,
    Function.comp_apply]

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T'' : MetricFrame I₂ R 4} {F'' : QuaternionBundle T''} {s' : R → ℝ}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ} {r : ℝ}
  {a : L → FormSpace} {b : R → FormSpace} {C : M → FormSpace}

variable [FiniteDimensional ℝ E₁] [BoundarylessManifold I₁ L]

/-- The density of the charge vanishes on the neck. -/
private theorem chargeDensity_eq_zero {δ : ℝ}
    {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => δ) ε)}
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s) (ha : F'.IsConnection a)
    {B : ∀ k, (Sum.elim K N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : ∀ k, (Sum.elim K N k).bundle.IsConnection (B k))
    (haB : ∀ k t y, 1 < Sum.elim (fun _ => δ) ε k * t →
      a ((W'.endAt k).map (t, y)) = liftForm (B k y)) {x : L} (hx : 0 < s x) :
    F'.chargeDensity a x = 0 := by
  obtain ⟨k, t, y, h3, -, -, h4⟩ := hs.exists_map_eq (Φ := fun k => (W'.toEnd k).toEnd)
    W'.isEndSystem hx
  refine W'.isEndSystem.chargeDensity_eq_zero (Φ := W'.toEnd) (R := 1) ha hB haB ?_
  rw [h4, max_eq_right zero_le_one]
  linarith

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

/-- **A connection on one half** as one on the joined manifold.  Its charge lies off the neck. -/
private theorem exists_isConnection_half [SigmaCompactSpace M] {δ : ℝ}
    {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => δ) ε)} (X : LongNeck T' s T'' s' T r)
    (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s) (ha : F'.IsConnection a)
    {B : ∀ k, (Sum.elim K N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : ∀ k, (Sum.elim K N k).bundle.IsConnection (B k))
    (haB : ∀ k t y, 1 < Sum.elim (fun _ => δ) ε k * t →
      a ((W'.endAt k).map (t, y)) = liftForm (B k y)) :
    ∃ A, F.IsConnection A ∧ (∀ x, s x ≤ 3 / 2 * r → A (X.left x) = a x ∧
      F.chargeDensity A (X.left x) = F'.chargeDensity a x) ∧
      ∀ z, -r < X.time z → X.time z ≤ r / 2 → F.chargeDensity A z = 0 := by
  have hr := X.pos
  obtain ⟨A, hA, hAa⟩ := exists_isConnection_comp hX.symm ha
    (isClosed_le X.isNeckTime.contMDiff.continuous (continuous_const (y := r / 2))) fun z hz =>
      (X.apply_left_symm (show X.time z < r by linarith [show X.time z ≤ r / 2 from hz])).1
  have h1 {x : L} (hx : s x ≤ 3 / 2 * r) : A (X.left x) = a x ∧
      F.chargeDensity A (X.left x) = F'.chargeDensity a x := by
    have hx' : x ∈ X.left.source := by
      rw [X.isNeckHalf_left.source_eq]
      exact hx.trans_lt (by linarith)
    have h2 := hAa (X.left x) (by
      show X.time (X.left x) ≤ r / 2
      rw [X.isNeckHalf_left.apply_eq x (by linarith)]
      linarith)
    have h3 := X.left.left_inv hx'
    refine ⟨h2.self_of_nhds.trans (congrArg a h3), (chargeDensity_congr h2).trans ?_⟩
    refine (chargeDensity_comp hX.symm (X.left.map_source hx') (ha.1.isDiffAt _)).trans ?_
    exact congrArg _ h3
  refine ⟨A, hA, fun x => h1, fun z h2 h3 => ?_⟩
  obtain ⟨h4, h5⟩ := X.apply_left_symm (y := z) (by linarith)
  have h6 := (h1 (x := X.left.symm z) (by linarith)).2
  rw [X.left.right_inv h4] at h6
  exact h6.trans (chargeDensity_eq_zero hs ha hB haB (by linarith))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [PreconnectedSpace M]
  [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I₂ R] [SigmaCompactSpace R] [IsEmpty κ] [IsEmpty κ']
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}

/-- **Jumps on the necks of a closed manifold.**  The connections `a` and `b` on the halves do not
depend on the time far out, and together they have the charge of a connection. -/
theorem LongNeck.areJumps_of_charge (X : LongNeck T' s T'' s' T r) (hX : X.JoinsEnds F W' W'')
    (hW : X.HasOuterEnds W' W'' W) (ha : F'.IsConnection a) (hb : F''.IsConnection b)
    {B : ∀ k, (Sum.elim K N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {B' : ∀ k, (Sum.elim K N' k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : ∀ k, (Sum.elim K N k).bundle.IsConnection (B k))
    (hB' : ∀ k, (Sum.elim K N' k).bundle.IsConnection (B' k))
    (haB : ∀ k t y, 1 < Sum.elim (fun _ => 1) ε k * t →
      a ((W'.endAt k).map (t, y)) = liftForm (B k y))
    (hbB : ∀ k t y, 1 < Sum.elim (fun _ => -1) ε' k * t →
      b ((W''.endAt k).map (t, y)) = liftForm (B' k y))
    (hC : F.IsConnection C) (hq : |F'.charge a + F''.charge b - F.charge C| < 1)
    {h : ∀ k, (K k).Slice → ℍ[ℝ]} (hh : ∀ k, h k ∈ (K k).bundle.gaugeGroup)
    (hhB : ∀ k, (K k).bundle.gaugeTransform (h k) (B (.inl k)) = B' (.inl k)) :
    W'.AreJumps W'' h := by
  have hr := X.pos
  have hT := X.isNeckTime.contMDiff.continuous
  have hl {z : M} : z ∈ X.left.target ↔ X.time z < r := by rw [X.isNeckHalf_left.target_eq]; rfl
  have hl' {z : M} : z ∈ X.right.target ↔ -X.time z < r := by
    rw [X.isNeckHalf_right.target_eq]
    rfl
  have hWt (z : M) : W.time z ≤ 0 := not_lt.1 fun h => by
    obtain ⟨k, -⟩ := W.isEndSystem.exists_map_eq h
    exact isEmptyElim k
  have : CompactSpace M := ⟨by simpa [hWt] using W.isEndSystem.isCompact_le 0⟩
  -- the connections on the joined manifold
  obtain ⟨A₁, hA₁, hA₁a, hA₁0⟩ := exists_isConnection_half X hX.isIdentification_left
    hX.isEndTime_left ha hB haB
  obtain ⟨A₂, hA₂, hA₂b, hA₂0⟩ := exists_isConnection_half X.swap hX.isIdentification_right
    hX.isEndTime_right hb hB' hbB
  simp only [X.swap_time, neg_lt_neg_iff] at hA₂0
  let A (c : Bool) : Set M := cond c {z | X.time z < r / 2} {z | -X.time z < r / 2}
  let ρ (z : M) : ℝ := if X.time z ≤ 0 then F.chargeDensity A₁ z else F.chargeDensity A₂ z
  have hA (c : Bool) : IsOpen (A c) := by
    rcases c with - | -
    exacts [isOpen_lt hT.neg continuous_const, isOpen_lt hT continuous_const]
  have hρ (c : Bool) (z : M) (hz : z ∈ A c) : F.chargeDensity (cond c A₁ A₂) z = ρ z := by
    rcases c with - | - <;> rcases le_or_gt (X.time z) 0 with h0 | h0
    · refine Eq.trans ?_ (if_pos h0).symm
      have h1 : -X.time z < r / 2 := hz
      exact (hA₂0 z (by linarith) h1.le).trans (hA₁0 z (by linarith) (by linarith)).symm
    · exact (if_neg h0.not_ge).symm
    · exact (if_pos h0).symm
    · refine Eq.trans ?_ (if_neg h0.not_ge).symm
      have h1 : X.time z < r / 2 := hz
      exact (hA₁0 z (by linarith) h1.le).trans (hA₂0 z (by linarith) (by linarith)).symm
  have hAA (z : M) : ∃ c, z ∈ A c := by
    rcases le_or_gt (X.time z) 0 with h0 | h0
    exacts [⟨true, show X.time z < r / 2 by linarith⟩, ⟨false, show -X.time z < r / 2 by linarith⟩]
  have hi : Integrable ρ T.volume := by
    refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun z => ?_)
      (.of_compactSpace ρ)
    obtain ⟨c, hc⟩ := hAA z
    have h1 : F.IsConnection (cond c A₁ A₂) := by
      rcases c with - | -
      exacts [hA₂, hA₁]
    refine (continuous_chargeDensity h1).continuousAt.congr ?_
    filter_upwards [(hA c).mem_nhds hc] with y hy using hρ c y hy
  have hρi : ∫ z, ρ z ∂T.volume = ∫ x, F'.chargeDensity a x ∂T'.volume +
      ∫ x, F''.chargeDensity b x ∂T''.volume := by
    have hs := X.isNeckTime_left.contMDiff.continuous.measurable
    have hs' := X.isNeckTime_right.contMDiff.continuous.measurable
    rw [X.integral_eq_add hi, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {x | s x ≤ r})
      fun x hx => chargeDensity_eq_zero hX.isEndTime_left ha hB haB (hr.trans (not_le.1 hx)),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {x | s' x < r}) fun x hx =>
        chargeDensity_eq_zero hX.isEndTime_right hb hB' hbB (hr.trans_le (not_lt.1 hx))]
    refine congrArg₂ (· + ·) (setIntegral_congr_fun (measurableSet_le hs measurable_const)
      fun x hx => ?_) (setIntegral_congr_fun (measurableSet_lt hs' measurable_const) fun x hx => ?_)
    · have hx' : s x ≤ r := hx
      refine (if_pos ?_).trans (hA₁a x (by linarith)).2
      rw [X.isNeckHalf_left.apply_eq x (by linarith)]
      linarith
    · have hx' : s' x < r := hx
      refine (if_neg ?_).trans (hA₂b x (by linarith)).2
      have h1 := X.isNeckHalf_right.apply_eq x (by linarith)
      linarith
  -- the jumps
  obtain ⟨f, hf, hfh⟩ := X.exists_neckSection hX hh
  have hfA (z : M) (hz : z ∈ A true ∩ A false) : A₂ z = F.gaugeTransform f A₁ z := by
    obtain ⟨h1, h2⟩ : X.time z < r / 2 ∧ -X.time z < r / 2 := hz
    obtain ⟨h3, h4⟩ := X.apply_left_symm (y := z) (by linarith)
    set x := X.left.symm z
    have hxz : X.left x = z := X.left.right_inv h3
    obtain ⟨k, t, y, ht, hx, hst, hR⟩ := hX.exists_map_eq (x := x) (by linarith) (by linarith)
    have hp : (t, y) ∈ (W'.endAt (.inl k)).map.source :=
      ((W'.endAt (.inl k)).mem_source_map _).2 (show 0 < 1 * t by linarith [ht.1])
    have hxs : x ∈ X.left.source := X.left.map_target h3
    have h5 : A₂ z = liftForm (B' (.inl k) y) := by
      have h6 := hl'.2 (show -X.time z < r by linarith)
      have h7 := X.swap.apply_left_symm (y := z) (show -X.time z < r by linarith)
      have h8 := (hA₂b (X.right.symm z) (h7.2.trans_le (show -X.time z + r ≤ _ by linarith))).1
      refine (congrArg A₂ (X.right.right_inv h6).symm).trans (h8.trans ?_)
      rw [← hxz, hR]
      exact hbB (.inl k) _ y (show 1 < -1 * (t - (2 * r + 6)) by linarith)
    have h6 : (f ∘ X.left) ∘ (W'.endAt (.inl k)).map =ᶠ[𝓝 (t, y)] fun q => h k q.2 := by
      filter_upwards [(W'.endAt (.inl k)).map.open_source.mem_nhds hp,
        ((W'.endAt (.inl k)).map.continuousAt hp).preimage_mem_nhds
          (X.left.open_source.mem_nhds (hx ▸ hxs))] with q hq hqX using hfh k q hq hqX
    have h7 : (A₁ ∘ X.left) ((W'.endAt (.inl k)).map (t, y)) = liftForm (B (.inl k) y) := by
      refine ((hA₁a _ ?_).1).trans (haB (.inl k) t y (show 1 < 1 * t by linarith [ht.1]))
      rw [hx]
      linarith
    have h8 := gaugeTransform_comp hX.isIdentification_left hxs (hf (X.left x) (by
      rw [hxz]
      exact ⟨h3, hl'.2 (by linarith)⟩)).1.isDiffAt A₁
    rw [h5, ← hhB k, ← hxz, ← h8, ← hx]
    exact ((W'.toEnd (.inl k)).gaugeTransform_map_eq hp (hh k).1 h6 h7).symm
  have hAl {z : M} (hz : z ∈ A true ∩ A false) : z ∈ X.left.target ∩ X.right.target :=
    ⟨hl.2 (by linarith [show X.time z < r / 2 from hz.1]),
      hl'.2 (by linarith [show -X.time z < r / 2 from hz.2])⟩
  rcases isEmpty_or_nonempty (Σ k, (K k).Slice) with hK | ⟨k₀, y₀⟩
  · exact ⟨1, one_mem _, 1, one_mem _, fun _ => 1, fun _ => 1, 0, fun _ => one_mem _,
      fun _ => one_mem _, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun k y => hK.elim ⟨k, y⟩⟩
  have hx₀ : X.left ((W'.endAt (.inl k₀)).map (1, y₀)) ∉ closure (A false) := fun h => by
    have h1 : -X.time (X.left ((W'.endAt (.inl k₀)).map (1, y₀))) ≤ r / 2 :=
      closure_lt_subset_le hT.neg continuous_const h
    have h2 : s ((W'.endAt (.inl k₀)).map (1, y₀)) = lateTime (1 * 1 - 1) :=
      hX.isEndTime_left.apply_map k₀ (1, y₀) (((W'.endAt (.inl k₀)).mem_source_map _).2
        (show (0 : ℝ) < 1 * 1 by norm_num))
    have h3 : ¬0 < lateTime (1 * 1 - 1) := fun h => by norm_num [lateTime_pos_iff] at h
    rw [X.isNeckHalf_left.apply_eq _ (by linarith)] at h1
    linarith
  have hq' : |∫ z, ρ z ∂T.volume - ∫ z, F.chargeDensity C z ∂T.volume| < 2 * Real.pi ^ 2 := by
    have h1 : 0 < 2 * Real.pi ^ 2 := by positivity
    rwa [charge, charge, charge, ← mul_add, ← mul_sub, ← hρi, abs_mul, abs_inv, abs_of_pos h1,
      inv_mul_lt_iff₀ h1, mul_one] at hq
  obtain ⟨p, hp, hph⟩ := exists_gaugePair_of_charge (F := F) hA hAA hx₀ (fun z hz => hf z (hAl hz))
    (D := fun c => cond c A₁ A₂) (Bool.forall_bool.2 ⟨hA₂, hA₁⟩) hfA hρ hC hq'
  exact X.areJumps_of_gaugePair hX hW (fun z hz _ => hp true z (show X.time z < r / 2 by linarith))
    (fun z hz _ => hp false z (show -X.time z < r / 2 by linarith)) (fun z hz => hph z
      ⟨show X.time z < r / 2 by linarith, show -X.time z < r / 2 by linarith⟩) hfh

/-- **The charge of a solution** is that of a connection with the same limits which does not depend
on the time far out. -/
private theorem exists_charge_eq [I₁.Boundaryless] [T2Space L] {κ : Type*} [Finite κ]
    {N : κ → SliceDatum J} [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} {W : F'.Ends N ε}
    {x : ∀ k, (N k).CriticalClass} (hN : ∀ k, (N k).term.IsRegular) (ha : F'.IsConnection a)
    (hx : a ∈ W.withLimits x) (hs : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter a R) {A : L → FormSpace}
    (hA : F'.IsGaugeEquivalent a A) {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : W.IsAsymptotic A B) : (∀ k, (N k).bundle.IsConnection (B k)) ∧ ∃ A₀, F'.IsConnection A₀ ∧
      (∀ k t y, 1 < ε k * t → A₀ ((W.endAt k).map (t, y)) = liftForm (B k y)) ∧
      F'.charge A₀ = F'.charge a := by
  obtain ⟨g, hg, B₀, -, h⟩ := W.exists_isAsymptotic hN ha hx hs
  have hA' : F'.IsConnection A := by
    obtain ⟨v, hv, rfl⟩ := hA
    exact ha.gaugeTransform hv
  obtain ⟨B', hB', -⟩ := h.exists_isCritical (ha.gaugeTransform hg) hN
    (.trans (.symm ⟨g, hg, rfl⟩) hA) hB
  obtain rfl : (fun k => (B' k).1) = B := funext hB'
  obtain ⟨A₁, R, hA₁, hn, hA₁B⟩ := hB.mem_near hA'
  obtain ⟨A₀, hA₀, hA₀B⟩ := W.isEndSystem.exists_isConnection_map_eq (Φ := W.toEnd)
    (a := fun k => (B' k).1) fun k => (B' k).2.1
  refine ⟨fun k => (B' k).2.1, A₀, hA₀, hA₀B, ?_⟩
  have hc : HasCompactSupport fun y => A₀ y - A₁ y :=
    .intro (W.isEndSystem.isCompact_le (max 1 R)) fun y (hy : ¬W.time y ≤ max 1 R) => by
      obtain ⟨h1, h2⟩ := max_lt_iff.1 (not_le.1 hy)
      obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (one_pos.trans h1)
      rw [W.isEndSystem.apply_map k p hp] at h1 h2
      exact sub_eq_zero.2 ((hA₀B k p.1 p.2 h1).trans (hA₁B k p.1 p.2 h2).symm)
  have h1 := (integral_chargeDensity_sub_eq_zero hA₁ hA₀ hc).2
  rw [integral_sub (W.isEndSystem.integrable_chargeDensity (Φ := W.toEnd) hA₀
    (fun k => (B' k).2.1) hA₀B) (W.isEndSystem.integrable_chargeDensity (Φ := W.toEnd) hA₁
    (fun k => (B' k).2.1) hA₁B), sub_eq_zero] at h1
  rw [Ends.charge_eq hN hA₁ (.of_isGaugeEquivalent (.of_isNear hn) hA.symm)
    (fun k => ⟨B' k, rfl, hA₁B k⟩) ha hs, charge, charge, h1]

/-- **Which pairs can be joined on a closed manifold**: those whose charges add up to the charge of
a connection. -/
theorem LongNeck.canBeJoined_of_charge [I₁.Boundaryless] [T2Space L] [I₂.Boundaryless] [T2Space R]
    [Finite η] [∀ k, ConnectedSpace (K k).Slice] (X : LongNeck T' s T'' s' T r)
    (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W) (hK : ∀ k, (K k).term.IsRegular)
    {x : ∀ k, (Sum.elim K N k).CriticalClass} {y : ∀ k, (Sum.elim K N' k).CriticalClass}
    (ha : F'.IsConnection a) (hx : a ∈ W'.withLimits x)
    (has : ∀ k, ∃ c, (W'.toEnd k).IsSolutionAfter a c) (hb : F''.IsConnection b)
    (hy : b ∈ W''.withLimits y) (hbs : ∀ k, ∃ c, (W''.toEnd k).IsSolutionAfter b c)
    (hC : F.IsConnection C) (hq : |F'.charge a + F''.charge b - F.charge C| < 1) :
    W'.CanBeJoined W'' a b := fun A A' B B' hA hA' hAB hAB' h hh hhB => by
  have hK' (k) : (Sum.elim K N k).term.IsRegular := k.rec hK isEmptyElim
  have hK'' (k) : (Sum.elim K N' k).term.IsRegular := k.rec hK isEmptyElim
  have : ∀ k, ConnectedSpace (Sum.elim K N k).Slice := by
    rintro (k | k)
    exacts [inferInstanceAs (ConnectedSpace (K k).Slice), isEmptyElim k]
  have : ∀ k, ConnectedSpace (Sum.elim K N' k).Slice := by
    rintro (k | k)
    exacts [inferInstanceAs (ConnectedSpace (K k).Slice), isEmptyElim k]
  obtain ⟨hB, A₀, hA₀, hA₀B, h1⟩ := exists_charge_eq hK' ha hx has hA hAB
  obtain ⟨hB', A₁, hA₁, hA₁B, h2⟩ := exists_charge_eq hK'' hb hy hbs hA' hAB'
  exact X.areJumps_of_charge hX hW hA₀ hA₁ hB hB' hA₀B hA₁B hC (by rwa [h1, h2]) hh hhB

end FurtherProofs.InstantonKnot

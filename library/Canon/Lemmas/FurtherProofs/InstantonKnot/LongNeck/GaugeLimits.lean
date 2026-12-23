/-
Limits of gauge transformations at the ends of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.EndlessGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.StaticGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FormAction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Matched
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Separation

/-!
# Limits of gauge transformations

A gauge transformation between connections which have limits at the ends of a four-manifold tends to
a gauge transformation between these limits.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.HasGap.eq_or_eq_neg`: gauge transformations which
  carry a connection with a gap to the same connection.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsAsymptotic.exists_gaugeLimit`: the limits
  of a gauge transformation.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsAsymptotic.gaugeTransform`: transforms by a
  gauge transformation which is constant far out.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsAsymptotic.exists_neckLimit`: gauge
  transformations on both sides of a neck.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {A : M → FormSpace} {B B₁ : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {g : M → ℍ[ℝ]}

omit [J.Boundaryless] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] in
/-- The time on an end. -/
private theorem Ends.time_map (W : F.Ends N ε) {k : κ} {t : ℝ} (ht : 0 < ε k * t)
    (y : (N k).Slice) :
    W.time ((W.endAt k).map (t, y)) = ε k * t :=
  W.isEndSystem.apply_map k (t, y) (((W.endAt k).mem_source_map (t, y)).2 ht)

/-- Gauge transformations which carry a connection with a gap to the same connection are equal up to
the sign. -/
theorem HasGap.eq_or_eq_neg {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
    {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u v : M → ℍ[ℝ]} [BoundarylessManifold I M]
    [CompactSpace M] [ConnectedSpace M] [T2Space M] {C : ℝ≥0} (hC : F.HasGap A C)
    (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup) (hv : v ∈ F.gaugeGroup)
    (h : F.gaugeTransform u A = F.gaugeTransform v A) : u = v ∨ u = -v := by
  obtain ⟨D, -, hD⟩ := (hC.gaugeTransform hv).exists_norm_sub_le_or (hA.gaugeTransform hv)
  have h1 := hD A u hu v hv 0 (fun y => by rw [h, sub_self, norm_zero]) fun y => by
    rw [sub_self, norm_zero]
  rw [mul_zero] at h1
  refine (forall_norm_sub_le_or isPreconnected_univ (fun y _ => ⟨hu.1.isSmoothAt y, hu.2 y⟩)
    (fun y _ => hv.1.isSmoothAt y) one_pos fun y _ => h1 y).imp (fun h2 => funext fun y => ?_)
      fun h2 => funext fun y => ?_
  · exact sub_eq_zero.1 (norm_le_zero_iff.1 (h2 y (mem_univ y)))
  · exact eq_neg_of_add_eq_zero_left (norm_le_zero_iff.1 (h2 y (mem_univ y)))

namespace Ends.IsAsymptotic

omit [J.Boundaryless] in
/-- The slices of a connection tend to its limits. -/
theorem exists_norm_slice_sub_le (h : W.IsAsymptotic A B) (k : κ) {η : ℝ} (hη : 0 < η) :
    ∃ c, ∀ t y, c < ε k * t → ‖(W.toEnd k).slice A t y - B k y‖ ≤ η := by
  obtain ⟨A₀, c, h0, h1⟩ := h
  obtain ⟨c', hc'⟩ := h1.exists_norm_le hη
  refine ⟨max (max c c') 0, fun t y ht => ?_⟩
  obtain ⟨⟨h2, h3⟩, h4⟩ : (c < ε k * t ∧ c' < ε k * t) ∧ 0 < ε k * t := by
    simpa only [max_lt_iff] using ht
  have h5 := hc' _ (h3.le.trans_eq (W.time_map h4 y).symm)
  rw [h0 k t y h2] at h5
  exact (norm_tailForm_le (A ((W.endAt k).map (t, y)) - liftForm (B k y))).trans h5

/-- The limits of a connection are connections. -/
theorem isConnection (h : W.IsAsymptotic A B) (hA : F.IsConnection A) (k : κ) :
    (N k).bundle.IsConnection (B k) := by
  obtain ⟨A₀, c, h0, h1⟩ := h
  obtain ⟨K, u, c', hK, hu⟩ := h1.exists_isJet
  set r := max (max c c') 0 + 1
  have hr : ε k * (ε k * r) = r := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  obtain ⟨⟨h2, h3⟩, h4⟩ : (c < r ∧ c' < r) ∧ 0 < r := by
    simpa only [max_lt_iff] using lt_add_one (max (max c c') 0)
  have h5 := (W.toEnd k).isConnection_slice (hA.sub (isConnection_toForm hK.isSmooth))
    (t := ε k * r) (h4.trans_eq hr.symm)
  have h6 : (W.toEnd k).slice (A - fun x => toForm (u x)) (ε k * r) = B k := funext fun y => by
    have h7 := hu ((W.endAt k).map (ε k * r, y))
      (h3.le.trans_eq ((W.time_map (h4.trans_eq hr.symm) y).trans hr).symm)
    rw [h0 k _ y (h2.trans_eq hr.symm), ← sub_eq_iff_eq_add] at h7
    exact PiLp.ext fun i => congrArg (fun v : FormSpace => v i.succ) h7
  exact h6 ▸ h5

variable [BoundarylessManifold I M] [T2Space M]

/-- **Gauge transformations between connections with limits** have limits at the ends. -/
theorem exists_gaugeLimit {k : κ} [ConnectedSpace (N k).Slice] (h : W.IsAsymptotic A B)
    (hA : F.IsConnection A) (hg : g ∈ F.gaugeGroup)
    (h₁ : W.IsAsymptotic (F.gaugeTransform g A) B₁) {C : ℝ≥0}
    (hC : (N k).bundle.HasGap (B k) C) :
    ∃ v ∈ (N k).bundle.gaugeGroup, (N k).bundle.gaugeTransform v (B k) = B₁ k ∧
      ∀ δ > 0, ∃ c, ∀ t y, c < ε k * t → ‖g ((W.endAt k).map (t, y)) - v y‖ ≤ δ := by
  have hB₁ := h₁.isConnection (hA.gaugeTransform hg) k
  have hs {t : ℝ} (ht : 0 < ε k * t) :
      (fun y => g ((W.endAt k).map (t, y))) ∈ (N k).bundle.gaugeGroup :=
    (W.toEnd k).slice_mem_gaugeGroup hg ht
  have key {η : ℝ} (hη : 0 < η) : ∃ c, 0 ≤ c ∧ ∀ t, c < ε k * t → ∀ y,
      ‖(N k).bundle.gaugeTransform (fun y => g ((W.endAt k).map (t, y))) (B k) y - B₁ k y‖ ≤ η := by
    obtain ⟨c, hc⟩ := h.exists_norm_slice_sub_le k (half_pos hη)
    obtain ⟨c', hc'⟩ := h₁.exists_norm_slice_sub_le k (half_pos hη)
    refine ⟨max (max c c') 0, le_max_right _ _, fun t ht y => ?_⟩
    obtain ⟨⟨h2, h3⟩, h4⟩ : (c < ε k * t ∧ c' < ε k * t) ∧ 0 < ε k * t := by
      simpa only [max_lt_iff] using ht
    have h5 := norm_gaugeTransform_sub_gaugeTransform (F := (N k).bundle)
      (u := fun y => g ((W.endAt k).map (t, y))) ((hs h4).2 y) (B k) ((W.toEnd k).slice A t)
    have h6 := hc' t y h3
    rw [(W.toEnd k).slice_gaugeTransform hg.1 A h4] at h6
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (h5.trans_le ?_) h6).trans_eq (add_halves η))
    rw [norm_sub_rev]
    exact hc t y h2
  obtain ⟨v₀, hv₀, hvB₀⟩ : (N k).bundle.IsGaugeEquivalent (B k) (B₁ k) := by
    by_contra hne
    obtain ⟨η, hη, h2⟩ := exists_lt_norm_gaugeTransform_sub (h.isConnection hA k).1 hB₁.1 hne
    obtain ⟨c, hc0, hc⟩ := key hη
    have h3 : ε k * (ε k * (c + 1)) = c + 1 := by rw [← mul_assoc, W.sign_mul_self, one_mul]
    obtain ⟨y, hy⟩ := h2 _ (hs (t := ε k * (c + 1)) (by rw [h3]; positivity))
    exact hy.not_ge (hc _ (by rw [h3]; exact lt_add_one c) y)
  obtain ⟨D, hD0, hD⟩ := (hvB₀ ▸ hC.gaugeTransform hv₀ :
    (N k).bundle.HasGap (B₁ k) C).exists_norm_sub_le_or hB₁
  have near {v : (N k).Slice → ℍ[ℝ]} (hv : v ∈ (N k).bundle.gaugeGroup)
      (hvB : (N k).bundle.gaugeTransform v (B k) = B₁ k) {δ : ℝ} (hδ : 0 < δ) :
      ∃ c, 0 ≤ c ∧ ∀ t, c < ε k * t → ∀ y, ‖g ((W.endAt k).map (t, y)) - v y‖ ≤ δ ∨
        ‖g ((W.endAt k).map (t, y)) + v y‖ ≤ δ := by
    obtain ⟨c, hc0, hc⟩ := key (η := δ / (D + 1)) (by positivity)
    refine ⟨c, hc0, fun t ht y => ?_⟩
    have h2 : D * (δ / (D + 1)) ≤ δ := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    exact (hD (B k) _ (hs (hc0.trans_lt ht)) v hv _ (hc t ht) (fun y => by
      rw [hvB, sub_self, norm_zero]
      positivity) y).imp (·.trans h2) (·.trans h2)
  obtain ⟨v, hv, hvB, c₀, hc₀⟩ : ∃ v ∈ (N k).bundle.gaugeGroup,
      (N k).bundle.gaugeTransform v (B k) = B₁ k ∧ ∃ c₀, ∀ t y, c₀ < ε k * t →
        ‖g ((W.endAt k).map (t, y)) - v y‖ ≤ 1 / 2 := by
    obtain ⟨c₀, hc₀, hn⟩ := near hv₀ hvB₀ one_half_pos
    have h2 : IsPreconnected ({t : ℝ | c₀ < ε k * t} ×ˢ (univ : Set (N k).Slice)) :=
      ((convex_halfSpace_gt (IsLinearMap.isLinearMap_smul (ε k)) c₀).isPreconnected).prod
        isPreconnected_univ
    rcases forall_norm_sub_le_or (F := (N k).bundle.cylinder) h2 (u := g ∘ (W.endAt k).map)
      (v := fun p => v₀ p.2) (fun p hp => ⟨((W.endAt k).isIdentification.isSmoothAt_comp_iff
        (((W.endAt k).mem_source_map p).2 (hc₀.trans_lt hp.1))).2 (hg.1.isSmoothAt _), hg.2 _⟩)
        (fun p _ => (static_mem_gaugeGroup hv₀).1.isSmoothAt p) one_half_lt_one
        (fun p hp => hn p.1 hp.1 p.2) with h3 | h3
    · exact ⟨v₀, hv₀, hvB₀, c₀, fun t y ht => h3 (t, y) ⟨ht, mem_univ y⟩⟩
    · refine ⟨-v₀, neg_mem_gaugeGroup hv₀, funext fun y => ?_, c₀, fun t y ht => ?_⟩
      · rw [gaugeTransform_neg (hv₀.1.isDiffAt y), hvB₀]
      · rw [Pi.neg_apply, sub_neg_eq_add]
        exact h3 (t, y) ⟨ht, mem_univ y⟩
  refine ⟨v, hv, hvB, fun δ hδ => ?_⟩
  obtain ⟨c, hc0, hc⟩ := near hv hvB (lt_min hδ one_half_pos)
  refine ⟨max c c₀, fun t y ht => ?_⟩
  obtain ⟨h2, h3⟩ := max_lt_iff.1 ht
  refine ((hc t h2 y).resolve_right fun h4 => ?_).trans (min_le_left _ _)
  have h5 := (norm_add_le _ _).trans (add_le_add (hc₀ t y h3) (h4.trans (min_le_right _ _)))
  rw [sub_add_add_cancel, ← two_smul ℝ, norm_smul, hg.2] at h5
  norm_num at h5

/-- **Transforms** by a gauge transformation which is constant far out. -/
theorem gaugeTransform [Finite κ] (h : W.IsAsymptotic A B) (hg : g ∈ F.gaugeGroup)
    {v : ∀ k, (N k).Slice → ℍ[ℝ]} (hv : ∀ k, v k ∈ (N k).bundle.gaugeGroup) {c : ℝ}
    (hgv : ∀ k t y, c < ε k * t → g ((W.endAt k).map (t, y)) = v k y) :
    W.IsAsymptotic (F.gaugeTransform g A) fun k => (N k).bundle.gaugeTransform (v k) (B k) := by
  have h0 := ne_zero_of_mem_gaugeGroup hg
  have hmap {A' : M → FormSpace} {b : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {k : κ}
      {t : ℝ} {y : (N k).Slice} (ht : max c 0 < ε k * t)
      (hb : A' ((W.endAt k).map (t, y)) = liftForm (b k y)) :
      F.gaugeTransform g A' ((W.endAt k).map (t, y)) =
        liftForm ((N k).bundle.gaugeTransform (v k) (b k) y) := by
    refine (W.toEnd k).gaugeTransform_map_eq (p := (t, y))
      (((W.endAt k).mem_source_map (t, y)).2 ((le_max_right _ _).trans_lt ht)) (hv k).1 ?_ hb
    filter_upwards [(isOpen_lt (continuous_const (y := c)) (f := fun _ => c)
      (g := fun p : ℝ × (N k).Slice => ε k * p.1) (by fun_prop)).mem_nhds
        ((le_max_left _ _).trans_lt ht)] with p hp using hgv k p.1 p.2 hp
  obtain ⟨A₀, c', hA₀, h1⟩ := h
  refine ⟨F.gaugeTransform g A₀, max (max c 0) c', fun k t y ht => ?_, ?_, fun {η} hη => ?_⟩
  · exact hmap ((le_max_left _ _).trans_lt ht) (hA₀ k t y ((le_max_right _ _).trans_lt ht))
  · obtain ⟨K, u, c'', hK, hu⟩ := h1.exists_isJet
    choose D hD using fun k => (isCompact_range
      ((isConnection_zero (F := (N k).bundle)).gaugeTransform (hv k)).1.continuous_norm).bddAbove
    obtain ⟨D', hD'⟩ := (finite_range D).bddAbove
    obtain ⟨K', hK'⟩ := (W.isEndSystem.isCompact_le (max c 0)).exists_bound_of_continuousOn
      (isConnection_zero.gaugeTransform hg).1.continuous_norm.continuousOn
    have hG (x : M) (i : Fin 4) : ‖F.deriv i g x‖ ≤ (max K' D').toNNReal := by
      have h2 : F.gaugeTransform g 0 x i = (g x)⁻¹ * F.deriv i g x := by
        simp [gaugeTransform_apply]
      have h3 : ‖F.deriv i g x‖ = ‖F.gaugeTransform g 0 x i‖ := by
        rw [h2, norm_mul, norm_inv, hg.2, inv_one, one_mul]
      refine (h3.trans_le (PiLp.norm_apply_le _ i)).trans (le_trans ?_ (Real.le_coe_toNNReal _))
      rcases le_or_gt (W.time x) (max c 0) with hx | hx
      · exact ((norm_norm _).symm.trans_le (hK' x hx)).trans (le_max_left _ _)
      · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq ((le_max_right _ _).trans_lt hx)
        have h4 : (0 : FormSpace) = liftForm 0 :=
          (norm_eq_zero.1 ((norm_liftForm _).trans norm_zero)).symm
        have h5 := hmap (A' := 0) (b := fun _ => 0) (t := p.1) (y := p.2)
          (hx.trans_eq (W.isEndSystem.apply_map k p hp)) h4
        refine le_trans ?_ (le_max_right _ _)
        exact (congrArg norm h5).trans_le
          ((norm_liftForm _).trans_le ((hD k ⟨p.2, rfl⟩).trans (hD' ⟨k, rfl⟩)))
    let G : F.boundedGaugeGroup := ⟨⟨g, hg⟩, _, hG⟩
    refine ⟨conjugateJets G⁻¹ K, _, c'', isJet_conjugateJets G⁻¹ hK, fun x hx => ?_⟩
    ext i : 1
    rw [toForm_conjugate, PiLp.add_apply, PropertyP.twistForm_apply, gaugeTransform_apply,
      gaugeTransform_apply, hu x hx]
    show _ = _ + (g x)⁻¹ * _ * ((g x)⁻¹)⁻¹
    rw [inv_inv, PiLp.add_apply, mul_add, add_mul]
    abel
  · obtain ⟨c'', hc''⟩ := h1.exists_norm_le hη
    refine ⟨c'', fun x hx => ?_⟩
    rw [norm_gaugeTransform_sub_gaugeTransform (hg.2 x)]
    exact hc'' x hx

end Ends.IsAsymptotic

section Neck

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {a : L → FormSpace}
  {b : R → FormSpace} {B B₁ : ∀ k, (Sum.elim K N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {B' B₁' : ∀ k, (Sum.elim K N' k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {g : L → ℍ[ℝ]}
  {h : R → ℍ[ℝ]} {k : η} {d : (K k).Slice → ℍ[ℝ]}

/-- **Gauge transformations on both sides of a neck.**  If the transforms have the same limit on a
neck, then the limits of the gauge transformations agree there up to the sign. -/
theorem Ends.IsAsymptotic.exists_neckLimit [ConnectedSpace (K k).Slice] (hB : W'.IsAsymptotic a B)
    (hB' : W''.IsAsymptotic b B') (ha : F'.IsConnection a) (hb : F''.IsConnection b)
    (hd : d ∈ (K k).bundle.gaugeGroup)
    (hBB' : (K k).bundle.gaugeTransform d (B (.inl k)) = B' (.inl k)) {C : ℝ≥0}
    (hC : (K k).bundle.HasGap (B (.inl k)) C) (hg : g ∈ F'.gaugeGroup) (hh : h ∈ F''.gaugeGroup)
    (hB₁ : W'.IsAsymptotic (F'.gaugeTransform g a) B₁)
    (hB₁' : W''.IsAsymptotic (F''.gaugeTransform h b) B₁') (hBB₁' : B₁ (.inl k) = B₁' (.inl k)) :
    ∃ v ∈ (K k).bundle.gaugeGroup, ∃ ς : ℤˣ,
      (∀ δ > 0, ∃ c, ∀ (t : ℝ) (y : (K k).Slice), c < t →
        ‖g ((W'.endAt (.inl k)).map (t, y)) - ς • (d y * v y)‖ ≤ δ) ∧
      ∀ δ > 0, ∃ c, ∀ (t : ℝ) (y : (K k).Slice), c < -t →
        ‖h ((W''.endAt (.inl k)).map (t, y)) - v y‖ ≤ δ := by
  have : ConnectedSpace (Sum.elim K N (.inl k)).Slice := ‹ConnectedSpace (K k).Slice›
  have : ConnectedSpace (Sum.elim K N' (.inl k)).Slice := ‹ConnectedSpace (K k).Slice›
  obtain ⟨u, hu, huB, hul⟩ : ∃ u ∈ (K k).bundle.gaugeGroup,
      (K k).bundle.gaugeTransform u (B (.inl k)) = B₁ (.inl k) ∧ ∀ δ > 0, ∃ c, ∀ (t : ℝ)
        (y : (K k).Slice), c < 1 * t → ‖g ((W'.endAt (.inl k)).map (t, y)) - u y‖ ≤ δ :=
    hB.exists_gaugeLimit (k := Sum.inl k) ha hg hB₁ hC
  obtain ⟨v, hv, hvB, hvl⟩ : ∃ v ∈ (K k).bundle.gaugeGroup,
      (K k).bundle.gaugeTransform v (B' (.inl k)) = B₁' (.inl k) ∧ ∀ δ > 0, ∃ c, ∀ (t : ℝ)
        (y : (K k).Slice), c < -1 * t → ‖h ((W''.endAt (.inl k)).map (t, y)) - v y‖ ≤ δ :=
    hB'.exists_gaugeLimit (k := Sum.inl k) hb hh hB₁' (hBB' ▸ hC.gaugeTransform hd)
  simp only [one_mul, neg_mul] at hul hvl
  refine ⟨v, hv, ?_⟩
  have h1 : (K k).bundle.gaugeTransform u (B (.inl k)) =
      (K k).bundle.gaugeTransform (d * v) (B (.inl k)) :=
    (huB.trans (hBB₁'.trans hvB.symm)).trans ((congrArg _ hBB').symm.trans
      (gaugeTransform_mul hd hv _).symm)
  rcases hC.eq_or_eq_neg (hB.isConnection ha (Sum.inl k)) hu (mul_mem hd hv) h1 with rfl | rfl
  · refine ⟨1, ?_, hvl⟩
    simp only [one_smul]
    exact hul
  · refine ⟨-1, ?_, hvl⟩
    simp only [Units.neg_smul, one_smul]
    exact hul

end Neck

end FurtherProofs.InstantonKnot.QuaternionBundle

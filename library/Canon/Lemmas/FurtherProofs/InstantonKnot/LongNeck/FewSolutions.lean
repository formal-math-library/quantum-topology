/-
Solutions on long necks which have the same loud windows and are far from each other are few.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckHalves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FewSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.BeforeNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Stretching

/-!
# Few solutions on long necks

On manifolds with longer and longer necks let solutions be given which have regular limits on both
halves, and which have little energy outside of the same windows.  Then few of them are far from
each other.  For on the halves there are few such solutions, and solutions which are near each other
on both halves only differ by a sign for each component of the neck.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_card_le`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A finite set is small if few of its members are far from each other, and few of them are near
any given one. -/
private theorem card_le_mul {α : Type*} {near : α → α → Prop} {C : Finset α} {m n : ℕ}
    (h0 : ∀ a ∈ C, near a a)
    (h : ∀ D ⊆ C, (D : Set α).Pairwise (fun a b => ¬near a b) → D.card ≤ m)
    (h' : ∀ b ∈ C, ∀ D ⊆ C, (∀ a ∈ D, near a b ∨ near b a) → D.card ≤ n) : C.card ≤ m * n := by
  classical
  obtain ⟨D, hD, hmax⟩ := (C.powerset.filter fun D : Finset α =>
    (D : Set α).Pairwise fun a b => ¬near a b).exists_max_image Finset.card ⟨∅, by simp⟩
  obtain ⟨hDC, hD⟩ := Finset.mem_filter.1 hD
  rw [Finset.mem_powerset] at hDC
  have h1 : C ⊆ D.biUnion fun b => C.filter fun a => near a b ∨ near b a := fun a ha => by
    by_contra h2
    simp only [Finset.mem_biUnion, Finset.mem_filter, not_exists, not_and, not_or] at h2
    have h3 : a ∉ D := fun h3 => (h2 a h3 ha).1 (h0 a ha)
    have h4 := hmax (insert a D) (Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (Finset.insert_subset ha hDC), by
        rw [Finset.coe_insert, Set.pairwise_insert]
        exact ⟨hD, fun b hb _ => h2 b hb ha⟩⟩)
    rw [Finset.card_insert_of_notMem h3] at h4
    omega
  exact ((Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ _ _ fun b hb =>
    h' b (hDC hb) _ (Finset.filter_subset _ _) fun a ha => (Finset.mem_filter.1 ha).2)).trans
      (Nat.mul_le_mul_right n (h D hDC hD))

/-- Quotients of unit quaternions. -/
private theorem norm_mul_inv_sub_le {a b c d : ℍ[ℝ]} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
    ‖a * b⁻¹ - c * d⁻¹‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (hb.trans_ne one_ne_zero)
  have hd0 : d ≠ 0 := norm_ne_zero_iff.1 (hd.trans_ne one_ne_zero)
  have h1 : a * b⁻¹ - c * d⁻¹ = (a - c) * b⁻¹ - c * (b⁻¹ * (b - d) * d⁻¹) := by
    rw [mul_sub, inv_mul_cancel₀ hb0, sub_mul 1, one_mul, mul_assoc b⁻¹, mul_inv_cancel₀ hd0]
    noncomm_ring
  rw [h1]
  refine (norm_sub_le _ _).trans_eq ?_
  simp [hb, hc, hd]

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A B C : M → FormSpace}
  {S : Set M} {u v : M → ℍ[ℝ]} {δ δ' : ℝ≥0}

variable (F) in
/-- On the set `S` the section `u` carries `A` to within `δ` of `B`. -/
private def Carries (S : Set M) (u : M → ℍ[ℝ]) (A B : M → FormSpace) (δ : ℝ≥0) : Prop :=
  (∀ x ∈ S, F.IsSmoothAt u x ∧ ‖u x‖ = 1 ∧ ‖F.gaugeTransform u A x - B x‖ ≤ δ) ∧
    ∀ p ∈ ({2, 4} : Set ℝ≥0∞),
      eLpNorm (fun x => F.gaugeTransform u A x - B x) p (T.volume.restrict S) ≤ δ

private theorem isQuiet_iff : F.IsQuiet {B} A S δ ↔ ∃ u, F.Carries S u A B δ := by
  simp only [IsQuiet, mem_singleton_iff, exists_eq_left, Carries]

private theorem carries_one (S : Set M) (A : M → FormSpace) (δ : ℝ≥0) : F.Carries S 1 A A δ :=
  ⟨fun x _ => ⟨isSmooth_one.isSmoothAt x, norm_one, by simp [gaugeTransform_one]⟩,
    fun p _ => by simp [gaugeTransform_one]⟩

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] {T' : MetricFrame I₁ L 4} {F' : QuaternionBundle T'}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  {X : LongNeck T' s T'' s' T r}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F'.Ends N ε} {f : η → κ}

/-- Identifications carry connections which are near each other to such connections. -/
private theorem isQuiet_image {j : OpenPartialHomeomorph L M}
    (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j) {S : Set L} (hS : IsOpen S)
    (hSj : S ⊆ j.source) {a b : L → FormSpace} {A B : M → FormSpace} {δ : ℝ≥0}
    (h : F'.IsQuiet {b} a S δ) (ha : ∀ x ∈ S, a x = A (j x)) (hb : ∀ x ∈ S, b x = B (j x)) :
    F.IsQuiet {B} A (j '' S) δ := by
  obtain ⟨u, hu, hu'⟩ := isQuiet_iff.1 h
  have h1 : F'.IsNearOn S a b fun x => ‖F'.gaugeTransform u a x - b x‖ :=
    ⟨u, fun x hx => ⟨⟨(hu x hx).1, (hu x hx).2.1⟩, le_rfl⟩⟩
  refine (h1.comp (S' := j '' S) (A' := A) (B' := B) hj.symm ?_).isQuiet
    (j.isOpen_image_of_subset_source hS hSj).measurableSet ?_ fun p hp => ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [j.left_inv (hSj hx)]
    exact ⟨j.map_source (hSj hx), hx, (ha x hx).symm, (hb x hx).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [Function.comp_apply, j.left_inv (hSj hx)]
    exact (hu x hx).2.2
  · rw [hj.toIsIdentification.eLpNorm_image hSj]
    refine (eLpNorm_congr_ae ((ae_restrict_mem hS.measurableSet).mono fun x hx => ?_)).trans_le
      ((eLpNorm_norm _).trans_le (hu' p hp))
    exact congrArg (fun x => ‖F'.gaugeTransform u a x - b x‖) (j.left_inv (hSj hx))

open Classical in
/-- Connections on a manifold with a long neck which are far from each other on the left half. -/
private theorem card_le_of_left (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hs : IsEndTime (fun k => (W.toEnd (f k)).toEnd) s) {D : Finset (M → FormSpace)}
    {B : (M → FormSpace) → L → FormSpace}
    (hB : ∀ A ∈ D, ∀ x, s x ≤ 2 * r - 1 → B A x = A (X.left x)) {n : ℕ} (hn : n + 3 ≤ 2 * r)
    (h : (D.image B : Set (L → FormSpace)).Pairwise (fun b b' =>
      ¬F'.IsQuiet {b'} b (W.beforeOn (range f) (2 * r - n)) δ) → (D.image B).card ≤ n)
    (hD : (D : Set (M → FormSpace)).Pairwise fun A A' =>
      ¬F.IsQuiet {A'} A {y | X.time y < r - n - 3} δ) : D.card ≤ n := by
  have hsc := X.isNeckTime_left.contMDiff.continuous
  have key (A) (hA : A ∈ D) (A') (hA' : A' ∈ D)
      (hAA' : F'.IsQuiet {B A'} (B A) (W.beforeOn (range f) (2 * r - n)) δ) :
      F.IsQuiet {A'} A {y | X.time y < r - n - 3} δ := by
    have h1 (x : L) (hx : x ∈ {x | s x < 2 * r - n - 3}) : s x ≤ 2 * r - 1 :=
      (show s x < _ from hx).le.trans (by linarith [n.cast_nonneg (α := ℝ)])
    refine (isQuiet_image hX (S := {x | s x < 2 * r - n - 3}) (isOpen_lt hsc continuous_const)
      (fun x hx => ?_) (hAA'.mono (fun x hx => hs.mem_beforeOn (by linarith) hx) le_rfl)
      (fun x hx => hB A hA x (h1 x hx)) fun x hx => hB A' hA' x (h1 x hx)).mono (fun y hy => ?_)
        le_rfl
    · exact X.isNeckHalf_left.source_eq.ge ((h1 x hx).trans_lt (by linarith))
    · replace hy : X.time y < r - n - 3 := hy
      obtain ⟨x, hx, rfl⟩ := X.left.image_source_eq_target.ge (X.isNeckHalf_left.target_eq.ge
        (hy.trans_le (by linarith [n.cast_nonneg (α := ℝ)])))
      rw [X.isNeckHalf_left.apply_eq x (X.isNeckHalf_left.source_eq.le hx)] at hy
      exact ⟨x, show s x < 2 * r - n - 3 by linarith, rfl⟩
  have hinj : Set.InjOn B D := fun A hA A' hA' hAA' => by
    by_contra hne
    exact hD hA hA' hne (key A hA A' hA' (hAA' ▸ isQuiet_iff.2 ⟨1, carries_one _ _ _⟩))
  rw [← Finset.card_image_of_injOn hinj]
  refine h ?_
  rw [Finset.coe_image]
  rintro _ ⟨A, hA, rfl⟩ _ ⟨A', hA', rfl⟩ hne hq
  exact hD hA hA' (fun h => hne (congrArg B h)) (key A hA A' hA' hq)

variable [J.Boundaryless]

/-- The volume of a slab in the neck. -/
private theorem volume_slab_le [Fintype η]
    (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hs : IsEndTime (fun k => (W.toEnd (f k)).toEnd) s) {t : ℝ} (ht : 4 ≤ t) (htr : t ≤ 2 * r) :
    T.volume {y | |X.time y - (t - 3 - r)| < 1} ≤ ∑ k, 2 * (N (f k)).frame.volume univ := by
  have h1 := hX.toIsIdentification
  have h2 : MeasurableSet {y | |X.time y - (t - 3 - r)| < 1} := (isOpen_lt
    (X.isNeckTime.contMDiff.continuous.sub continuous_const).abs continuous_const).measurableSet
  have h3 : {y | |X.time y - (t - 3 - r)| < 1} ⊆ X.left.target := fun y hy =>
    X.isNeckHalf_left.target_eq.ge (show X.time y < r by linarith [(abs_lt.1 (mem_ofPred.1 hy)).2])
  have h4 := Measure.map_apply_of_aemeasurable h1.aemeasurable h2
  rw [h1.map_restrict, Measure.restrict_eq_self _ h3,
    Measure.restrict_apply' X.left.open_source.measurableSet] at h4
  rw [h4]
  refine (measure_mono (t := ⋃ k, W.piece (f k) (Ioo (t - 1) (t + 1))) fun x hx => ?_).trans
    ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun k _ =>
      (Ends.volume_piece_le W _ _ _).trans_eq ?_))
  · have h5 := X.isNeckHalf_left.apply_eq x (X.isNeckHalf_left.source_eq.le hx.2)
    have h6 : |X.time (X.left x) - (t - 3 - r)| < 1 := hx.1
    rw [h5, show s x - r - (t - 3 - r) = s x - (t - 3) by ring] at h6
    exact mem_iUnion.2 ((hs.abs_sub_lt_iff ht).1 h6)
  · rw [show t + 1 - (t - 1) = 2 by ring, ENNReal.ofReal_ofNat]

omit [SigmaCompactSpace L] in
/-- **Signs at quiet places of the ends.**  Two gauge transformations which carry a connection near
to a solution agree up to one sign where the solution has little energy. -/
private theorem Ends.exists_signs [Finite κ] {P : Perturbation F'} {c₀ : ℝ}
    (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun c₀)
    (hN : ∀ k, (N k).term.IsRegular) (hc : ∀ k, ConnectedSpace (N k).Slice) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∃ C : ℝ≥0, ∀ ν : ℝ≥0, 0 < ν → C * ν < 1 → ∃ ℓ : ℝ, 1 ≤ ℓ ∧
      ∀ (Z : Set κ) (c t : ℝ) (B : L → FormSpace) (Y : Finset (κ × ℕ)), F'.IsConnection B →
        (∀ x ∈ W.beforeOn Z c, P.equation B x = 0) → W.IsQuietBefore Z c B Y e → 2 * ℓ ≤ t →
        t + ℓ ≤ c → ∀ k, (∀ j : ℕ, (k, j) ∈ Y → j < t - ℓ ∨ t + ℓ < j) →
        ∀ (A : L → FormSpace) (u v : L → ℍ[ℝ]), (∀ f ∈ ({u, v} : Set (L → ℍ[ℝ])),
          ∀ x ∈ W.piece k (Ioo (t - 1) (t + 1)),
            F'.IsSmoothAt f x ∧ ‖f x‖ = 1 ∧ ‖F'.gaugeTransform f A x - B x‖ ≤ ν) →
          (∀ x ∈ W.piece k (Ioo (t - 1) (t + 1)), ‖u x - v x‖ ≤ C * ν) ∨
            ∀ x ∈ W.piece k (Ioo (t - 1) (t + 1)), ‖u x + v x‖ ≤ C * ν := by
  obtain ⟨e, he, δ, hδ, K, hK, r, h⟩ := exists_norm_sub_le_of_isQuietBefore hP hN hc
  have := fun k => (N k).term.finite_criticalClass (hN k)
  choose C₀ hC₀ using fun x : Σ k, (N k).CriticalClass => (hN x.1).exists_hasGap x.2.out.2
  choose C₁ hC₁ using fun x : Σ k, (N k).CriticalClass => haveI := hc x.1
    exists_forall_norm_sub_le_or (W.endAt x.1).isIdentification (hC₀ x) x.2.out.2.1
  obtain ⟨C, hC⟩ := (finite_range C₁).bddAbove
  refine ⟨e, he, C, fun ν hν hCν => ?_⟩
  obtain ⟨ℓ, hℓν, hℓr, hℓ3⟩ : ∃ ℓ, K * Real.exp (-δ * (ℓ - 2)) ≤ ν ∧ r ≤ ℓ ∧ 3 ≤ ℓ := by
    have h1 : Tendsto (fun ℓ => K * Real.exp (-(δ * (ℓ - 2)))) atTop (𝓝 (K * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_atTop_add_const_right _ (-2) tendsto_id).const_mul_atTop hδ)).const_mul K
    rw [mul_zero] at h1
    simp only [neg_mul]
    exact ((h1.eventually_le_const (NNReal.coe_pos.2 hν)).and
      ((eventually_ge_atTop r).and (eventually_ge_atTop 3))).exists
  refine ⟨ℓ, by linarith, fun Z c t B Y hB hB0 hBY ht htc k hj A u v huv => ?_⟩
  obtain ⟨x, w, hw, hwx⟩ := (h Z c B Y hB hB0 hBY k (t - ℓ + 1) (by linarith)).1 (t + ℓ)
    (by linarith) (fun _ => htc) fun j hjY => (hj j hjY).imp_left fun h => by linarith
  have h0 : Ioo (t - 1) (t + 1) ⊆ Ioi 0 := fun s hs => (show 0 < s by linarith [hs.1])
  have hCx : (C₁ ⟨k, x⟩ : ℝ) * ν ≤ C * ν :=
    mul_le_mul_of_nonneg_right (hC (mem_range_self (⟨k, x⟩ : Σ k, (N k).CriticalClass)))
      ν.coe_nonneg
  have key := hC₁ ⟨k, x⟩ {s | ε k * s ∈ Ioo (t - 1) (t + 1)} A B u v w ν
    ((convex_Ioo (t - 1) (t + 1)).linear_preimage (LinearMap.mulLeft ℝ (ε k))).isPreconnected
    (fun p hp => ((W.endAt k).mem_source_map p).2 (h0 hp)) (hCx.trans_lt hCν)
    (fun f hf p hp => huv f hf _ ((mem_piece_iff h0).2 ⟨p, hp, rfl⟩)) fun p hp =>
      ⟨hw.1.isSmoothAt p, hw.2 p, (hwx p ⟨by linarith [hp.1], by linarith [hp.2]⟩).trans ?_⟩
  · refine key.imp (fun h y hy => ?_) fun h y hy => ?_ <;>
    · obtain ⟨p, hp, rfl⟩ := (mem_piece_iff h0).1 hy
      exact (h p hp).trans hCx
  · have h1 : ℓ - 2 ≤ min (ε k * p.1 - (t - ℓ + 1)) (t + ℓ - ε k * p.1) :=
      le_min (by linarith [hp.1]) (by linarith [hp.2])
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (le_of_lt hK)).trans hℓν
    nlinarith

variable [BoundarylessManifold I M] [T2Space M]

/-- Sections which carry `A` and `B` near to `C`. -/
private theorem Carries.mul_inv (hS : IsOpen S) (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hC : F.IsConnection C) (hu : F.Carries S u A C δ) (hv : F.Carries S v B C δ') :
    F.Carries S (fun x => u x * (v x)⁻¹) A B (δ + δ') := by
  have key (x : M) (hx : x ∈ S) :
      (F.IsSmoothAt (fun x => u x * (v x)⁻¹) x ∧ ‖u x * (v x)⁻¹‖ = 1) ∧
        ‖F.gaugeTransform (fun x => u x * (v x)⁻¹) A x - B x‖ ≤
          ‖F.gaugeTransform u A x - C x‖ + ‖F.gaugeTransform v B x - C x‖ := by
    obtain ⟨h1, h2, -⟩ := hu.1 x hx
    obtain ⟨h3, h4, -⟩ := hv.1 x hx
    have h5 : ‖u x * (v x)⁻¹‖ = 1 := by simp [h2, h4]
    refine ⟨⟨isSmoothAt_mul h1 (isSmoothAt_inv h3
      (norm_ne_zero_iff.1 (h4.trans_ne one_ne_zero))), h5⟩, ?_⟩
    rw [norm_gaugeTransform_sub (f := fun x => u x * (v x)⁻¹) h5, norm_defect_mul_inv h1 h2 h3 h4,
      ← sub_sub_sub_cancel_right _ _ (C x)]
    exact norm_sub_le _ _
  have hm {w : M → ℍ[ℝ]} {D : M → FormSpace} {δ : ℝ≥0} (hD : F.IsConnection D)
      (hw : F.Carries S w D C δ) :
      AEStronglyMeasurable (fun x => ‖F.gaugeTransform w D x - C x‖) (T.volume.restrict S) :=
    (aestronglyMeasurable_indicator_iff hS.measurableSet).1
      (aestronglyMeasurable_indicator_norm_sub hD hC hS fun x hx =>
        ⟨(hw.1 x hx).1, (hw.1 x hx).2.1⟩)
  refine ⟨fun x hx => ⟨(key x hx).1.1, (key x hx).1.2, (key x hx).2.trans
    (add_le_add (hu.1 x hx).2.2 (hv.1 x hx).2.2)⟩, fun p hp => ?_⟩
  refine (eLpNorm_mono_ae_real ((ae_restrict_mem hS.measurableSet).mono fun x hx =>
    (key x hx).2)).trans ((eLpNorm_add_le (hm hA hu) (hm hB hv) ?_).trans ?_)
  · rcases hp with rfl | rfl <;> norm_num
  · rw [eLpNorm_norm, eLpNorm_norm, ENNReal.coe_add]
    exact add_le_add (hu.2 p hp) (hv.2 p hp)

/-- Connections which are near a third one, or the third one near them. -/
private theorem isQuiet_of_or (hS : IsOpen S) (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hC : F.IsConnection C) (h : F.IsQuiet {C} A S δ ∨ F.IsQuiet {A} C S δ)
    (h' : F.IsQuiet {C} B S δ ∨ F.IsQuiet {B} C S δ) : F.IsQuiet {B} A S (δ + δ) := by
  have key {D : M → FormSpace} (hD : F.IsConnection D)
      (h : F.IsQuiet {C} D S δ ∨ F.IsQuiet {D} C S δ) : F.IsQuiet {C} D S δ := by
    refine h.elim id fun h => ?_
    obtain ⟨u, hu⟩ := isQuiet_iff.1 h
    have h1 := (carries_one S D 0).mul_inv hS hD hC hD hu
    rw [zero_add] at h1
    exact isQuiet_iff.2 ⟨_, h1⟩
  obtain ⟨u, hu⟩ := isQuiet_iff.1 (key hA h)
  obtain ⟨v, hv⟩ := isQuiet_iff.1 (key hB h')
  exact isQuiet_iff.2 ⟨_, hu.mul_inv hS hA hB hC hv⟩

/-- **Connections near a given one on both sides of a slab** are near each other or few, if the
gauge transformations agree in the slab up to a sign for each of its components. -/
private theorem card_le_of_signs {η : Type*} [Finite η] {σ : M → ℝ} (hσ : T.IsNeckTime σ)
    {A₀ : M → FormSpace} (hA₀ : F.IsConnection A₀) {S : η → Set M}
    (hS : ∀ y, |σ y - 1| < 1 → ∃ k, y ∈ S k) (hS' : ∀ k, ∀ y ∈ S k, σ y ∈ Ioo (-1) 3)
    {D : Finset (M → FormSpace)}
    (hD : ∀ A ∈ D, F.IsConnection A) {ν δ V ρ : ℝ≥0}
    (hl : ∀ A ∈ D, F.IsQuiet {A₀} A {y | σ y < 3} ν)
    (hr : ∀ A ∈ D, F.IsQuiet {A₀} A {y | -1 < σ y} ν)
    (hs : ∀ k, ∀ A ∈ D, ∀ u v : M → ℍ[ℝ], (∀ f ∈ ({u, v} : Set (M → ℍ[ℝ])), ∀ y ∈ S k,
      F.IsSmoothAt f y ∧ ‖f y‖ = 1 ∧ ‖F.gaugeTransform f A y - A₀ y‖ ≤ ν) →
        (∀ y ∈ S k, ‖u y - v y‖ ≤ δ) ∨ ∀ y ∈ S k, ‖u y + v y‖ ≤ δ)
    (hδ : δ + δ ≤ 1 / 2) (hV : T.volume {y | |σ y - 1| < 1} ≤ V)
    (hρ : 4 * (ν + ν) + 8 * ((δ + δ) * (1 + V)) ≤ ρ)
    (h : (D : Set (M → FormSpace)).Pairwise fun A B => ¬F.IsQuiet {B} A univ ρ) :
    D.card ≤ Nat.card (η → Prop) := by
  have hσc := hσ.contMDiff.continuous
  have h₁ : IsOpen {y | σ y < 3} := isOpen_lt hσc continuous_const
  have h₂ : IsOpen {y | -1 < σ y} := isOpen_lt continuous_const hσc
  choose! u hu using fun A hA => isQuiet_iff.1 (hl A hA)
  choose! v hv using fun A hA => isQuiet_iff.1 (hr A hA)
  have hsign (k : η) (A : M → FormSpace) (hA : A ∈ D) := hs k A hA (u A) (v A) (by
    rintro f (rfl | rfl) y hy
    exacts [(hu A hA).1 y (hS' k y hy).2, (hv A hA).1 y (hS' k y hy).1])
  have key : Function.Injective fun (A : D) k => ∀ y ∈ S k, ‖u A y - v A y‖ ≤ δ := by
    intro A B hAB
    by_contra hne
    refine h A.2 B.2 (fun h' => hne (Subtype.ext h')) ?_
    have hA := (hu A A.2).mul_inv h₁ (hD A A.2) (hD B B.2) hA₀ (hu B B.2)
    have hB := (hv A A.2).mul_inv h₂ (hD A A.2) (hD B B.2) hA₀ (hv B B.2)
    refine (isQuiet_of_halves hσ isOpen_univ (hD A A.2) (hD B B.2) hδ
      (by simpa only [univ_inter] using hA.1) (by simpa only [univ_inter] using hA.2)
      (by simpa only [univ_inter] using hB.1) (by simpa only [univ_inter] using hB.2)
      (fun y _ hy => ?_) hV).mono subset_rfl hρ
    obtain ⟨k, hk⟩ := hS y hy
    have h3 := ((hu B B.2).1 y (hS' k y hk).2).2.1
    have h4 := ((hv A A.2).1 y (hS' k y hk).1).2.1
    have h5 := ((hv B B.2).1 y (hS' k y hk).1).2.1
    by_cases h6 : ∀ y ∈ S k, ‖u A y - v A y‖ ≤ δ
    · exact (norm_mul_inv_sub_le h3 h4 h5).trans
        (add_le_add (h6 y hk) ((congrFun hAB k).mp h6 y hk))
    · have h7 := (hsign k A A.2).resolve_left h6 y hk
      have h8 := (hsign k B B.2).resolve_left (fun h => h6 ((congrFun hAB k).mpr h)) y hk
      have h9 := norm_mul_inv_sub_le (a := u A y) (b := u B y) (c := -v A y) (d := -v B y) h3
        (by simpa using h4) (by simpa using h5)
      rw [inv_neg, neg_mul_neg, sub_neg_eq_add, sub_neg_eq_add] at h9
      exact h9.trans (add_le_add h7 h8)
  simpa using Nat.card_le_card_of_injective _ key

/-- **Connections near a given one on both halves** are near each other or few. -/
private theorem card_le_of_near [Fintype η]
    (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hs : IsEndTime (fun k => (W.toEnd (f k)).toEnd) s) {t : ℝ} (ht : 4 ≤ t) (htr : t ≤ 2 * r)
    {A₀ : M → FormSpace} (hA₀ : F.IsConnection A₀) {B₀ : L → FormSpace}
    (hB₀ : ∀ x, s x ≤ 2 * r - 1 → B₀ x = A₀ (X.left x)) {D : Finset (M → FormSpace)}
    (hD : ∀ A ∈ D, F.IsConnection A) {ν δ V ρ : ℝ≥0}
    (hl : ∀ A ∈ D, F.IsQuiet {A₀} A {y | X.time y < t - r - 1} ν)
    (hr : ∀ A ∈ D, F.IsQuiet {A₀} A {y | t - r - 5 < X.time y} ν)
    (hB₀' : ∀ k (b : L → FormSpace) (u v : L → ℍ[ℝ]), (∀ g ∈ ({u, v} : Set (L → ℍ[ℝ])),
      ∀ x ∈ W.piece (f k) (Ioo (t - 1) (t + 1)),
        F'.IsSmoothAt g x ∧ ‖g x‖ = 1 ∧ ‖F'.gaugeTransform g b x - B₀ x‖ ≤ ν) →
      (∀ x ∈ W.piece (f k) (Ioo (t - 1) (t + 1)), ‖u x - v x‖ ≤ δ) ∨
        ∀ x ∈ W.piece (f k) (Ioo (t - 1) (t + 1)), ‖u x + v x‖ ≤ δ)
    (hδ : δ + δ ≤ 1 / 2) (hV : ∑ k, 2 * (N (f k)).frame.volume univ ≤ V)
    (hρ : 4 * (ν + ν) + 8 * ((δ + δ) * (1 + V)) ≤ ρ)
    (h : (D : Set (M → FormSpace)).Pairwise fun A A' => ¬F.IsQuiet {A'} A univ ρ) :
    D.card ≤ Nat.card (η → Prop) := by
  have h1 (x : L) (hx : |s x - (t - 3)| < 1) :
      x ∈ X.left.source ∧ X.time (X.left x) = s x - r ∧ s x ≤ 2 * r - 1 := by
    have h2 := (abs_lt.1 hx).2
    have h3 : s x < 2 * r := by linarith
    exact ⟨X.isNeckHalf_left.source_eq.ge h3, X.isNeckHalf_left.apply_eq x h3, by linarith⟩
  refine card_le_of_signs (X.isNeckTime.sub_const (t - r - 4)) hA₀
    (S := fun k => X.left '' W.piece (f k) (Ioo (t - 1) (t + 1))) (fun y hy => ?_) ?_ hD
    (fun A hA => (hl A hA).mono (fun y hy => ?_) le_rfl)
    (fun A hA => (hr A hA).mono (fun y hy => ?_) le_rfl) (fun k A hA u v huv => ?_) hδ ?_ hρ h
  · have h2 : y ∈ X.left.target := X.isNeckHalf_left.target_eq.ge
      (show X.time y < r by linarith [(abs_lt.1 hy).2])
    obtain ⟨x, hx, rfl⟩ := X.left.image_source_eq_target.ge h2
    rw [X.isNeckHalf_left.apply_eq x (X.isNeckHalf_left.source_eq.le hx),
      show s x - r - (t - r - 4) - 1 = s x - (t - 3) by ring] at hy
    obtain ⟨k, hk⟩ := (hs.abs_sub_lt_iff ht).1 hy
    exact ⟨k, x, hk, rfl⟩
  · rintro k _ ⟨x, hx, rfl⟩
    have h2 := (hs.abs_sub_lt_iff ht).2 ⟨k, hx⟩
    rw [(h1 x h2).2.1]
    exact ⟨by linarith [(abs_lt.1 h2).1], by linarith [(abs_lt.1 h2).2]⟩
  · exact (show X.time y < t - r - 1 by linarith [show X.time y - (t - r - 4) < 3 from hy])
  · exact (show t - r - 5 < X.time y by linarith [show -1 < X.time y - (t - r - 4) from hy])
  · refine (hB₀' k (A ∘ X.left) (u ∘ X.left) (v ∘ X.left) fun g hg x hx => ?_).imp ?_ ?_
    · obtain ⟨h2, -, h3⟩ := h1 x ((hs.abs_sub_lt_iff ht).2 ⟨k, hx⟩)
      obtain ⟨w, hw, rfl⟩ : ∃ w ∈ ({u, v} : Set (M → ℍ[ℝ])), w ∘ X.left = g := by
        rcases hg with rfl | rfl
        exacts [⟨u, by simp, rfl⟩, ⟨v, by simp, rfl⟩]
      obtain ⟨h4, h5, h6⟩ := huv w hw _ (mem_image_of_mem _ hx)
      have h7 : F'.gaugeTransform (w ∘ X.left) (A ∘ X.left) x = F.gaugeTransform w A (X.left x) :=
        PiLp.ext fun i => by
          rw [gaugeTransform_apply, gaugeTransform_apply, hX.deriv_comp h2 h4.isDiffAt]
          rfl
      refine ⟨(hX.isSmoothAt_comp_iff h2).2 h4, h5, ?_⟩
      rwa [h7, hB₀ x h3]
    · rintro h2 _ ⟨x, hx, rfl⟩
      exact h2 x hx
    · rintro h2 _ ⟨x, hx, rfl⟩
      exact h2 x hx
  · simp only [show ∀ y, X.time y - (t - r - 4) - 1 = X.time y - (t - 3 - r) from
      fun y => by ring]
    exact (volume_slab_le hX hs ht htr).trans hV

end QuaternionBundle

namespace LongNeck

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [T2Space L] [SigmaCompactSpace L] [BoundarylessManifold I₁ L]
  [MeasurableSpace L] [BorelSpace L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [T2Space R] [SigmaCompactSpace R] [BoundarylessManifold I₂ R]
  [MeasurableSpace R] [BorelSpace R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {P' : Perturbation F'}
  {P'' : Perturbation F''}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  [∀ k, ConnectedSpace (K k).Slice] [∀ k, ConnectedSpace (N k).Slice]
  [∀ k, ConnectedSpace (N' k).Slice]
  {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, T2Space (M i)]
  [∀ i, BoundarylessManifold I (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {P : ∀ i, Perturbation (F i)}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] {c' : Λ' → (L → FormSpace) → Φ'} {c'' : Λ'' → (R → FormSpace) → Φ''}
  {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}

/-- **Few solutions with given loud windows are far from each other** on longer and longer necks, if
the solutions have regular limits on both halves. -/
theorem IsStretching.exists_card_le
    (h : IsStretching l X W' W'' W (P'.family Λ') (P''.family Λ'')
      (fun i => (P i).family (Λ' × Λ'')) c' c'' c) (hK : ∀ k, (K k).term.IsRegular)
    (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ k, (N' k).term.IsRegular)
    {S : ∀ i, Set (M i → FormSpace)} (hS : ∀ i, ∀ A ∈ S i, (F i).IsConnection A)
    (hS' : W'.HasLimitsBefore l P' (range Sum.inl) (fun i => 2 * r i) fun i =>
      {B | ∃ A ∈ S i, ∃ B', (X i).HasHalves F' F'' A B B'})
    (hS'' : W''.HasLimitsBefore l P'' (range Sum.inl) (fun i => 2 * r i) fun i =>
      {B' | ∃ A ∈ S i, ∃ B, (X i).HasHalves F' F'' A B B'}) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∀ (m : ℕ) (ρ : ℝ≥0), 0 < ρ → ∃ n : ℕ, ∀ᶠ i in l,
      ∀ (Y : Finset ((η ⊕ κ) × ℕ)) (Y' : Finset ((η ⊕ κ') × ℕ)) (C : Finset (M i → FormSpace)),
        Y.card ≤ m → Y'.card ≤ m → ↑C ⊆ S i →
        (∀ A ∈ C, ∀ B B', (X i).HasHalves F' F'' A B B' →
          W'.IsQuietBefore (range Sum.inl) (2 * r i) B Y e ∧
            W''.IsQuietBefore (range Sum.inl) (2 * r i) B' Y' e) →
        (C : Set (M i → FormSpace)).Pairwise (fun A A' => ¬(F i).IsQuiet {A'} A univ ρ) →
          C.card ≤ n := by
  classical
  cases nonempty_fintype η
  have hc : ∀ k, ConnectedSpace (Sum.elim K N k).Slice
    | .inl k => inferInstanceAs (ConnectedSpace (K k).Slice)
    | .inr k => inferInstanceAs (ConnectedSpace (N k).Slice)
  have hc' : ∀ k, ConnectedSpace (Sum.elim K N' k).Slice
    | .inl k => inferInstanceAs (ConnectedSpace (K k).Slice)
    | .inr k => inferInstanceAs (ConnectedSpace (N' k).Slice)
  obtain ⟨R₁, h₁⟩ := h.isCylindrical_left.isAdapted
  obtain ⟨R₂, h₂⟩ := h.isCylindrical_right.isAdapted
  obtain ⟨e₁, he₁, hl⟩ := hS'.exists_card_le h₁ (Sum.rec hK hN) hc
  obtain ⟨e₂, he₂, hr⟩ := hS''.exists_card_le h₂ (Sum.rec hK hN') hc'
  obtain ⟨e₃, he₃, C₀, hsign⟩ := Ends.exists_signs h₁ (Sum.rec hK hN) hc
  refine ⟨min e₁ (min e₂ e₃), lt_min he₁ (lt_min he₂ he₃), fun m ρ hρ => ?_⟩
  -- the distances
  obtain ⟨V, hV⟩ : ∃ V : ℝ≥0, ∑ k, 2 * (K k).frame.volume univ ≤ V :=
    ⟨_, (ENNReal.coe_toNNReal (ENNReal.sum_ne_top.2 fun k _ => ENNReal.mul_ne_top (by simp)
      isCompact_univ.measure_ne_top)).ge⟩
  obtain ⟨ν, hν, hν1, hν2⟩ : ∃ ν : ℝ≥0, 0 < ν ∧ C₀ * (ν + ν) + C₀ * (ν + ν) ≤ 1 / 2 ∧
      4 * (ν + ν + (ν + ν)) + 8 * ((C₀ * (ν + ν) + C₀ * (ν + ν)) * (1 + V)) ≤ ρ := by
    have hsmall {g : ℝ≥0 → ℝ≥0} (hg : Continuous g) (h0 : g 0 = 0) {b : ℝ≥0} (hb : 0 < b) :
        ∀ᶠ ν in 𝓝[>] 0, g ν ≤ b :=
      nhdsWithin_le_nhds ((hg.tendsto' 0 0 h0).eventually_le_const hb)
    exact (eventually_mem_nhdsWithin.and ((hsmall
      (g := fun ν => C₀ * (ν + ν) + C₀ * (ν + ν)) (by fun_prop) (by simp) (by positivity)).and
        (hsmall (by fun_prop) (by simp) hρ))).exists
  obtain ⟨n₁, hn₁⟩ := hl m ν hν
  obtain ⟨n₂, hn₂⟩ := hr m ν hν
  obtain ⟨ℓ, hℓ, hsign⟩ := hsign (ν + ν) (by positivity)
    (lt_of_le_of_lt le_self_add (hν1.trans_lt (by norm_num)))
  set a := max (2 * ℓ) (n₂ + 8)
  refine ⟨n₁ * (n₂ * Nat.card (η → Prop)), ?_⟩
  filter_upwards [hn₁, hn₂, h.tendsto.eventually_ge_atTop (a + m * (2 * ℓ + 1) + ℓ + n₁ + n₂ + 9)]
    with i hi₁ hi₂ hri Y Y' C hY hY' hCS hCe hCρ
  have hX := h.joinsEnds i
  have hC {A : M i → FormSpace} (hA : A ∈ C) := hS i A (hCS hA)
  choose! B B' hB using fun A (hA : A ∈ C) => exists_hasHalves (X := X i)
    hX.isIdentification_left hX.isIdentification_right (hC hA)
  obtain ⟨t, ⟨ht, ht'⟩, htY⟩ := Ends.exists_far (S := Y.image fun p => ((), p.2))
    (Finset.card_image_le.trans hY) (show 0 ≤ ℓ by linarith) () a
  have h3 := le_max_left (2 * ℓ) (n₂ + 8)
  have h4 := le_max_right (2 * ℓ) (n₂ + 8 : ℝ)
  have hn₁' : (0 : ℝ) ≤ n₁ := n₁.cast_nonneg
  have hn₂' : (0 : ℝ) ≤ n₂ := n₂.cast_nonneg
  refine card_le_mul (near := fun A A' => (F i).IsQuiet {A'} A
    {y | (X i).time y < r i - n₁ - 3} ν) (fun A _ => isQuiet_iff.2 ⟨1, carries_one _ _ _⟩)
    (fun D hD hDn => card_le_of_left hX.isIdentification_left hX.isEndTime_left (B := B)
      (fun A hA x hx => ((hB A (hD hA)).eventuallyEq_left x hx).eq_of_nhds) (by linarith)
      (hi₁ Y (D.image B) hY ?_ ?_) hDn) fun P hP D hD hDP => ?_
  · intro b hb
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    exact ⟨A, hCS (hD hA), B' A, hB A (hD hA)⟩
  · intro b hb
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hb
    exact fun k j hj => ((hCe A (hD hA) _ _ (hB A (hD hA))).1 k j hj).trans (min_le_left _ _)
  refine card_le_mul (near := fun A A' => (F i).IsQuiet {A'} A
    {y | (X i).swap.time y < r i - n₂ - 3} ν) (fun A _ => isQuiet_iff.2 ⟨1, carries_one _ _ _⟩)
    (fun D' hD' hDn => card_le_of_left (X := (X i).swap) hX.isIdentification_right
      hX.isEndTime_right (B := B')
      (fun A hA x hx => ((hB A (hD (hD' hA))).eventuallyEq_right x hx).eq_of_nhds) (by linarith)
      (hi₂ Y' (D'.image B') hY' ?_ ?_) hDn) fun Q hQ D' hD' hDQ => ?_
  · intro b hb
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    exact ⟨A, hCS (hD (hD' hA)), B A, hB A (hD (hD' hA))⟩
  · intro b hb
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hb
    exact fun k j hj => ((hCe A (hD (hD' hA)) _ _ (hB A (hD (hD' hA)))).2 k j hj).trans
      ((min_le_right _ _).trans (min_le_left _ _))
  obtain rfl | ⟨A₀, hA₀⟩ := D'.eq_empty_or_nonempty
  · simp
  have hD₀ {A : M i → FormSpace} (hA : A ∈ D') := hD (hD' hA)
  refine card_le_of_near hX.isIdentification_left hX.isEndTime_left (t := t) (by linarith)
    (by linarith) (hC (hD₀ hA₀)) (B₀ := B A₀)
    (fun x hx => ((hB A₀ (hD₀ hA₀)).eventuallyEq_left x hx).eq_of_nhds) (fun A hA => hC (hD₀ hA))
    (fun A hA => ?_) (fun A hA => ?_) (fun k b u v huv => ?_) hν1 hV hν2
    (hCρ.mono fun A hA => hD₀ hA)
  · refine (isQuiet_of_or (isOpen_lt (X i).isNeckTime.contMDiff.continuous continuous_const)
      (hC (hD₀ hA)) (hC (hD₀ hA₀)) (hC hP) (hDP A (hD' hA)) (hDP A₀ (hD' hA₀))).mono
        (fun y hy => ?_) le_rfl
    exact (show (X i).time y < t - r i - 1 from hy).trans_le (by linarith)
  · refine (isQuiet_of_or (isOpen_lt (X i).swap.isNeckTime.contMDiff.continuous continuous_const)
      (hC (hD₀ hA)) (hC (hD₀ hA₀)) (hC (hD hQ)) (hDQ A hA) (hDQ A₀ hA₀)).mono
        (fun y hy => ?_) le_rfl
    exact (show -(X i).time y < r i - n₂ - 3 by linarith [show t - r i - 5 < (X i).time y from hy])
  · exact hsign (range Sum.inl) (2 * r i) t (B A₀) Y (hB A₀ (hD₀ hA₀)).isConnection_left
      (hS'.equation_eq_zero ⟨A₀, hCS (hD₀ hA₀), _, hB A₀ (hD₀ hA₀)⟩)
      (fun k j hj => ((hCe A₀ (hD₀ hA₀) _ _ (hB A₀ (hD₀ hA₀))).1 k j hj).trans
        ((min_le_right _ _).trans (min_le_right _ _))) (h3.trans ht) (by linarith) (.inl k)
      (fun j hj => htY j (Finset.mem_image_of_mem (fun p => ((), p.2)) hj)) b u v huv

end LongNeck

end FurtherProofs.InstantonKnot

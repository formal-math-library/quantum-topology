/-
Solutions of small energy on a sum along a thin circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.UniqueLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.InnerCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.StaticSide

/-!
# Solutions of small energy on a sum along a thin circle

The cylinder over a three-manifold is joined to a closed four-manifold along a thin circle.  A
solution whose energy is at most the charge on the closed four-manifold is constant on the side of
the cylinder, and the given solution on the other side.

## Main result

* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.exists_isJoined`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- The density of the energy vanishes where the curvature does. -/
private theorem QuaternionBundle.energyDensity_eq_zero_iff {F : QuaternionBundle T}
    {A : M → FormSpace} {x : M} : F.energyDensity A x = 0 ↔ ∀ i j, F.curvature A i j x = 0 := by
  have h := F.two_mul_energyDensity A x
  refine ⟨fun h0 i j => ?_, fun h0 => by simpa [h0] using h⟩
  rw [h0, mul_zero, eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _] at h
  have h1 := h i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _] at h1
  simpa using h1 j (Finset.mem_univ j)

/-- Flatness does not depend on the metric. -/
private theorem QuaternionBundle.curvature_eq_zero_of_stretch {F : QuaternionBundle T}
    {A : M → FormSpace} {x : M} (G : T.Stretch) (hA : F.forms.IsSmoothAt A x)
    (h : ∀ i j, (F.stretch G).curvature (G.components A) i j x = 0) (i j : Fin 4) :
    F.curvature A i j x = 0 := by
  have h1 : PropertyP.rotated (G.toFun x) (fun a b => F.curvature A a b x) = 0 :=
    funext fun i => funext fun j => (F.curvature_stretch G hA i j).symm.trans (h i j)
  have h2 := congrArg (PropertyP.rotated (G.toFun x)⁻¹) h1
  rw [PropertyP.rotated_rotated, Matrix.nonsing_inv_mul _ (G.det_pos x).ne'.isUnit,
    PropertyP.rotated_one] at h2
  exact (congrFun (congrFun h2 i) j).trans (by simp [PropertyP.rotated])

end Flat

/-- The slices of a connection which is constant up to a gauge transformation. -/
private theorem QuaternionBundle.IsGaugeEquivalentOn.isGaugeEquivalent_timeSlice {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] {T : MetricFrame I Y 3} {F : QuaternionBundle T} {s : Set (ℝ × Y)}
    {A : ℝ × Y → FormSpace} {B : Y → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : F.cylinder.IsGaugeEquivalentOn s A fun q => liftForm (B q.2)) {t : ℝ}
    (ht : ∀ y, (t, y) ∈ s) : F.IsGaugeEquivalent (timeSlice A t) B := by
  obtain ⟨u, hu, huB⟩ := h
  refine ⟨fun y => u (t, y), ⟨MetricBundle.isSmooth_iff.2 fun y => ?_, fun y => (hu _ (ht y)).2⟩,
    funext fun y => PiLp.ext fun i => ?_⟩
  · exact (MetricBundle.isSmoothAt_iff (F := F.toMetricBundle)
      (T.cylinder.mem_source_index (t, y))).2 (ContMDiffAt.comp (f := fun y => (t, y)) y
        (hu _ (ht y)).1 (contMDiffAt_const.prodMk contMDiffAt_id))
  · refine Eq.trans ?_ (congrArg (fun v : FormSpace => v i.succ) (huB _ (ht y)))
    exact congrArg (fun v => (u (t, y))⁻¹ * A (t, y) i.succ * u (t, y) + (u (t, y))⁻¹ * v)
      (MetricBundle.cylinder_deriv_succ (hu _ (ht y)).1.isDiffAt i).symm

namespace CircleSum

variable {N : SliceDatum (𝓡 3)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {L : Type*} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L]
  [IsManifold (𝓡 4) ∞ L] [MeasurableSpace L] [BorelSpace L] [CompactSpace L] [T2Space L]
  {T' : MetricFrame (𝓡 4) L 4} {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ c ρ r₀ r η C : ℝ}
  {S : CircleSum N.Slice L M u ℓ} {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}
  {G : T.Stretch} {Q : (M → FormSpace) → M → FormSpace} {F' : QuaternionBundle T'}
  {Q' : (L → FormSpace) → L → FormSpace} {A : M → FormSpace} {B' : L → FormSpace}
  {U : FlatTube T' ℓ c (-1) ρ}

omit [MeasurableSpace L] [BorelSpace L] [CompactSpace L] [T2Space L] in
/-- If the energy vanishes off the inner side, then the connection is static on the side of the
cylinder, and flat near the tube. -/
private theorem IsSplit.exists_static (h : S.IsSplit W G Q F' Q') (hA : F.IsConnection A)
    {V : Set M} (hVo : IsOpen V)
    (hV : ∀ x ∈ V, x ∈ S.outer.target → ∀ i j, F.curvature A i j x = 0)
    (hZ : ∫ x in (S.cylinderPart ∪ V)ᶜ, (F.stretch G).energyDensity (G.components A) x
      ∂(T.stretch G).volume = 0)
    (hP : ∀ R > 0, ∫ x in {x | W.time x ≤ R} ∩ S.cylinderPart,
      ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 ∂T.volume = 0) :
    ∃ B, N.bundle.cylinder.IsConnection B ∧
      (∀ q ∉ tubeBox S.tube (S.size 1), B =ᶠ[𝓝 q] A ∘ S.outer) ∧
      (∀ q ∉ tubeBox S.tube (S.size 1), ∀ i : Fin 3,
        N.bundle.cylinder.curvature B 0 i.succ q = 0) ∧
      ∀ q ∉ tubeBox S.tube (S.size 1), q ∈ interior (tubeBox S.tube (S.size 2)) → ∀ i j,
        N.bundle.cylinder.curvature B i j q = 0 := by
  obtain ⟨B, a, hB, ha, hBA, h1⟩ := h.exists_cylinder hA
  have h12 : tubeBox S.tube (S.size 1) ⊆ tubeBox S.tube (S.size 2) :=
    (S.isTube.tubeBox_subset_interior (S.strictMono_size (by decide))).trans interior_subset
  have h01 : (tubeBox S.tube (S.size 1))ᶜ ⊆ S.outer.source := by
    rw [S.source_outer, compl_subset_compl]
    exact (S.isTube.tubeBox_subset_interior (S.strictMono_size (by decide))).trans interior_subset
  have hcurv {q : ℝ × N.Slice} (hq : q ∉ tubeBox S.tube (S.size 1)) (i j : Fin 4) :
      N.bundle.cylinder.curvature B i j q = F.curvature A i j (S.outer q) :=
    (QuaternionBundle.curvature_congr (hBA q hq) i j).trans (QuaternionBundle.curvature_comp
      h.isIdentification_outer (h01 hq) (hA.1.isDiffAt _) i j)
  have hc1 := (S.isTube.isCompact_tubeBox (S.size 1)).isClosed
  have hc2 := (S.isTube.isCompact_tubeBox (S.size 2)).isClosed
  -- off the larger neighbourhood
  have h2 : ∀ᵐ q ∂N.frame.cylinder.volume, q ∉ tubeBox S.tube (S.size 2) →
      ∑ i : Fin 3, ‖N.bundle.cylinder.curvature B 0 i.succ q‖ ^ 2 = 0 := by
    have h4 (n : ℕ) : ∀ᵐ q ∂N.frame.cylinder.volume,
        q ∈ Icc (-(a + (n + 1))) (a + (n + 1)) ×ˢ univ \ tubeBox S.tube (S.size 2) →
          ∑ i : Fin 3, ‖N.bundle.cylinder.curvature B 0 i.succ q‖ ^ 2 = 0 := by
      have hD : MeasurableSet (Icc (-(a + (n + 1))) (a + (n + 1)) ×ˢ univ \
          tubeBox S.tube (S.size 2) : Set (ℝ × N.Slice)) :=
        (measurableSet_Icc.prod .univ).diff hc2.measurableSet
      have h5 : ∫ q in Icc (-(a + (n + 1))) (a + (n + 1)) ×ˢ univ \ tubeBox S.tube (S.size 2),
          ∑ i : Fin 3, ‖N.bundle.cylinder.curvature B 0 i.succ q‖ ^ 2
            ∂N.frame.cylinder.volume = 0 := by
        rw [← hP (n + 1) (by positivity), (h1 (n + 1) (by positivity)).1]
        exact setIntegral_congr_fun hD fun q hq => by simp only [hcurv fun h => hq.2 (h12 h)]
      exact (ae_restrict_iff' hD).1 ((setIntegral_eq_zero_iff_of_nonneg_ae
        (.of_forall fun q => Finset.sum_nonneg fun i _ => sq_nonneg _)
        ((hB.continuous_sum_sq_curvature_zero.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_univ)).mono_set sdiff_subset)).1 h5)
    filter_upwards [ae_all_iff.2 h4] with q hq hq2
    obtain ⟨n, hn⟩ := exists_nat_ge |q.1|
    exact hq n ⟨⟨abs_le.1 (by linarith), mem_univ _⟩, hq2⟩
  -- between the neighbourhoods
  have h3 : ∀ᵐ q ∂N.frame.cylinder.volume, q ∉ tubeBox S.tube (S.size 1) →
      q ∈ tubeBox S.tube (S.size 2) → N.bundle.cylinder.energyDensity B q = 0 := by
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    have : SigmaCompactSpace M := ⟨⟨fun m => {x | W.time x ≤ m}, fun m =>
      W.isEndSystem.isCompact_le m, eq_univ_of_forall fun x =>
        mem_iUnion.2 (exists_nat_ge (W.time x))⟩⟩
    have hZm : MeasurableSet (S.cylinderPart ∪ V)ᶜ :=
      (S.isOpen_cylinderPart.union hVo).measurableSet.compl
    have hg := QuaternionBundle.continuous_energyDensity ((F.isConnection_components G).2 hA)
    have hZ0 : (S.cylinderPart ∪ V)ᶜ ⊆ {x | W.time x ≤ 0} :=
      fun x hx => not_lt.1 fun h' => hx (.inl (h.mem_cylinderPart h'))
    have h4 : ∀ᵐ x ∂T.volume, x ∈ (S.cylinderPart ∪ V)ᶜ →
        (F.stretch G).energyDensity (G.components A) x = 0 := by
      have h5 := (ae_restrict_iff' hZm).1 ((setIntegral_eq_zero_iff_of_nonneg_ae
        (.of_forall fun x => (F.stretch G).energyDensity_nonneg _ x)
        ((hg.continuousOn.integrableOn_compact (W.isEndSystem.isCompact_le 0)).mono_set hZ0)).1 hZ)
      have hm : Measurable fun x => ENNReal.ofReal (G.toFun x).det⁻¹ :=
        G.continuous_det.measurable.inv.ennreal_ofReal
      rw [G.volume_stretch, ae_withDensity_iff hm] at h5
      filter_upwards [h5] with x hx
      exact hx (ENNReal.ofReal_pos.2 (inv_pos.2 (G.det_pos x))).ne'
    filter_upwards [h.isIdentification_outer.toIsIdentification.ae_comp h4] with q hq hq1 hq2
    rw [QuaternionBundle.energyDensity_eq_zero_iff]
    intro i j
    rw [hcurv hq1]
    by_cases hqV : S.outer q ∈ V
    · exact hV _ hqV (S.outer.map_source (h01 hq1)) i j
    · refine F.curvature_eq_zero_of_stretch G (hA.1.isSmoothAt _)
        (QuaternionBundle.energyDensity_eq_zero_iff.1 (hq (h01 hq1) fun h => h.elim ?_ hqV)) i j
      rintro ⟨q', hq', hqq⟩
      exact hq' (S.outer.injOn (S.compl_tubeBox_subset hq') (h01 hq1) hqq ▸ hq2)
  refine ⟨B, hB, hBA, fun q hq i => ?_, fun q hq hq' => ?_⟩
  · have h4 : (fun q => ∑ i : Fin 3, ‖N.bundle.cylinder.curvature B 0 i.succ q‖ ^ 2)
        =ᵐ[N.frame.cylinder.volume.restrict (tubeBox S.tube (S.size 1))ᶜ] fun _ => 0 := by
      refine (ae_restrict_iff' hc1.isOpen_compl.measurableSet).2 ?_
      filter_upwards [h2, h3] with q hq2 hq3 hq
      by_cases hq' : q ∈ tubeBox S.tube (S.size 2)
      · simp [QuaternionBundle.energyDensity_eq_zero_iff.1 (hq3 hq hq')]
      · exact hq2 hq'
    have h5 := Measure.eqOn_open_of_ae_eq h4 hc1.isOpen_compl
      hB.continuous_sum_sq_curvature_zero.continuousOn continuousOn_const hq
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h5 i (Finset.mem_univ i)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6)
  · have h4 : N.bundle.cylinder.energyDensity B =ᵐ[N.frame.cylinder.volume.restrict
        ((tubeBox S.tube (S.size 1))ᶜ ∩ interior (tubeBox S.tube (S.size 2)))] fun _ => 0 := by
      refine (ae_restrict_iff' (hc1.isOpen_compl.inter isOpen_interior).measurableSet).2 ?_
      filter_upwards [h3] with q hq3 hq using hq3 hq.1 (interior_subset hq.2)
    exact QuaternionBundle.energyDensity_eq_zero_iff.1 (Measure.eqOn_open_of_ae_eq h4
      (hc1.isOpen_compl.inter isOpen_interior)
      (QuaternionBundle.continuous_energyDensity hB).continuousOn continuousOn_const ⟨hq, hq'⟩)

/-- **Solutions of small energy.**  A solution on the sum whose energy is at most that of `B'` is
joined from a critical connection and `B'`. -/
theorem IsSplit.exists_isJoined (h : S.IsSplit W G Q F' Q') (hu : U.map = u) (hℓ : 0 < ℓ)
    (hc : 0 < c) (hB' : U.IsRigid F' Q' B' r₀ η C) (hr : S.radius 0 < r)
    (hr' : 16 * r < S.radius 1) (hr₀ : S.radius 2 ≤ r₀) (hρ : r₀ < ρ)
    (hdet : U.IsDetermined F' Q' B' r₀ r) (hA : F.IsConnection A)
    (hsol : ∀ x (i : Fin 3),
      (F.stretch G).selfDualCurvature (G.components A) i x + Q A x i.succ = 0)
    {x y : N.CriticalClass} (hxy : A ∈ W.between (fun _ => x) fun _ => y)
    (hE : ∀ᶠ R in atTop, W.energy A R ≤ ∫ p, F'.chargeDensity B' p ∂T'.volume) :
    x = y ∧ ∃ B : {B // N.term.IsCritical B}, (⟦B⟧ : N.CriticalClass) = x ∧
      S.IsJoined G F' A B B' (16 * r) := by
  subst hu
  have hr0 : 0 < r := S.radius_pos.trans hr
  have hr12 : S.radius 1 < S.radius 2 := S.strictMono_radius (by decide)
  have hr2 : r ≤ S.radius 2 := by linarith
  -- the inner side
  obtain ⟨A₂, hA₂, h2⟩ := h.exists_inner rfl hc.ne' hr (by linarith) hA
  have hterm (p : L) (hp : p ∈ S.inner.source) : Q A (S.inner p) = Q' A₂ p :=
    h.term_inner hA hA₂ (fun p hp => (h2 p fun hp' =>
      hp (U.core_mono hr2 hp')).self_of_nhds.symm) hp
  have hin : (U.core r)ᶜ ⊆ S.inner.source := by
    rw [S.source_inner, compl_subset_compl]
    exact U.core_mono hr.le
  have hcomp (p : L) (hp : p ∉ U.core r) (i j : Fin 4) : F'.curvature A₂ i j p =
      (F.stretch G).curvature (G.components A) i j (S.inner p) :=
    (QuaternionBundle.curvature_congr (h2 p hp) i j).trans (QuaternionBundle.curvature_comp
      (F := F.stretch G) (F' := F') h.isIdentification_inner (hin hp)
        (((F.isConnection_components G).2 hA).1.isDiffAt _) i j)
  have heq (p : L) (hp : p ∉ U.core r) (i : Fin 3) :
      F'.selfDualCurvature A₂ i p + Q' A₂ p i.succ = 0 := by
    rw [← hterm p (hin hp), ← hsol (S.inner p) i]
    simp only [QuaternionBundle.selfDualCurvature, PropertyP.selfDual, hcomp p hp]
  -- the energy
  have hq : ∫ p, F'.chargeDensity A₂ p ∂T'.volume = ∫ p, F'.chargeDensity B' p ∂T'.volume := by
    have hi {B : L → FormSpace} (hB : F'.IsConnection B) :
        Integrable (F'.chargeDensity B) T'.volume :=
      (QuaternionBundle.continuous_chargeDensity hB).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← sub_eq_zero, ← integral_sub (hi hA₂) (hi hB'.isConnection)]
    exact (QuaternionBundle.integral_chargeDensity_sub_eq_zero hB'.isConnection hA₂
      (HasCompactSupport.of_compactSpace _)).2
  have h3 {R : ℝ} (hR : 0 < R) := h.integral_add_le (ε := 0) rfl hℓ hr.le hr2 (by linarith)
    (fun p hp => hB'.term_eq_zero hA₂ (U.core_mono (by linarith) hp)) hA hA₂
    (fun p hp => (h2 p hp).self_of_nhds) (by simp [hsol]) (by simp [hsol])
    (by simpa only [hq, add_zero] using hE) hR
  simp only [mul_zero, add_zero] at h3
  have hpos1 (R : ℝ) : 0 ≤ ∫ x in {x | W.time x ≤ R} ∩ S.cylinderPart,
      ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 ∂T.volume :=
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hpos2 : 0 ≤ ∫ x in (S.cylinderPart ∪ S.inner '' (U.core r)ᶜ)ᶜ,
      (F.stretch G).energyDensity (G.components A) x ∂(T.stretch G).volume :=
    integral_nonneg fun x => (F.stretch G).energyDensity_nonneg _ x
  obtain ⟨h4, h5, w, hw, hwB⟩ := hdet A₂ hA₂ heq (by linarith [h3 one_pos, hpos1 1])
  rw [h4] at h3
  -- the side of the cylinder
  obtain ⟨A₁, hA₁, h6, h7, h8⟩ := h.exists_static hA
    (S.inner.isOpen_image_of_subset_source
      (U.isCompact_core hℓ (by norm_num) (by linarith)).isClosed.isOpen_compl hin) (by
    rintro _ ⟨p, hp, rfl⟩ hp'
    have hp2 : p ∈ U.core r₀ := U.core_mono hr₀ (not_not.1 fun h => S.inner_notMem h hp')
    exact F.curvature_eq_zero_of_stretch G (hA.1.isSmoothAt _) fun i j =>
      (hcomp p hp i j).symm.trans (h5 p hp2 hp i j))
    (by linarith [h3 one_pos, hpos1 1]) fun R hR => by linarith [h3 hR, hpos1 R]
  obtain ⟨B, hB, hAB⟩ := QuaternionBundle.exists_isGaugeEquivalentOn_constant S.isTube
    (S.size_pos.trans (S.strictMono_size (by decide))) (S.strictMono_size (by decide)) hA₁ h7
    fun t ht p hp hq => h8 _ hq (S.isTube.tubeBox_subset_interior (max_lt ht hp)
      ⟨le_max_left _ _, p, le_max_right _ _, rfl⟩)
  -- the limits
  obtain ⟨A₀, R, -, hn, hx⟩ := hxy
  obtain ⟨a, ha, h9, h10⟩ := h.exists_endAt_eq
  have hs12 : S.size 1 < S.size 2 := S.strictMono_size (by decide)
  have hs0 : 0 < S.size 1 := S.size_pos.trans (S.strictMono_size (by decide))
  have hq1 {t : ℝ} (ht : a < |t|) (y : N.Slice) : (t, y) ∉ tubeBox S.tube (S.size 1) :=
    fun h => (hs12.trans (ha.trans ht)).not_ge h.1
  have hslice {t : ℝ} (ht : a < |t|) :
      N.bundle.IsGaugeEquivalent B (timeSlice (A ∘ S.outer) t) := by
    have h11 : timeSlice A₁ t = timeSlice (A ∘ S.outer) t := funext fun y =>
      congrArg (fun v : FormSpace => WithLp.toLp 2 fun i : Fin 3 => v i.succ)
        (h6 _ (hq1 ht y)).self_of_nhds
    exact h11 ▸ (hAB.isGaugeEquivalent_timeSlice fun y => hq1 ht y).symm
  obtain ⟨B₁, hB₁, h11⟩ : ∃ B₁ : {B // N.term.IsCritical B}, (⟦B₁⟧ : N.CriticalClass) = x ∧
      N.bundle.IsGaugeEquivalent B B₁.1 :=
    (hx (.inl 0)).exists_isGaugeEquivalent hn hB.1 (R' := 0) fun s hs => by
      have hs' : s < 0 := by linarith [show 0 < (-1 : ℝ) * s from hs]
      have h12 : (W.toEnd (.inl 0)).slice A s = timeSlice (A ∘ S.outer) (s - a) := funext fun y =>
        congrArg (fun x => WithLp.toLp 2 fun i : Fin 3 => A x i.succ) (h9 s hs' y)
      rw [h12]
      exact hslice (by rw [abs_of_neg] <;> linarith)
  obtain ⟨B₂, hB₂, h12⟩ : ∃ B₂ : {B // N.term.IsCritical B}, (⟦B₂⟧ : N.CriticalClass) = y ∧
      N.bundle.IsGaugeEquivalent B B₂.1 :=
    (hx (.inr 0)).exists_isGaugeEquivalent hn hB.1 (R' := 0) fun s hs => by
      have hs' : 0 < s := by linarith [show 0 < (1 : ℝ) * s from hs]
      have h12 : (W.toEnd (.inr 0)).slice A s = timeSlice (A ∘ S.outer) (s + a) := funext fun y =>
        congrArg (fun x => WithLp.toLp 2 fun i : Fin 3 => A x i.succ) (h10 s hs' y)
      rw [h12]
      exact hslice (by rw [abs_of_pos] <;> linarith)
  have hxy : x = y := by
    rw [← hB₁, ← hB₂]
    exact Quotient.sound (h11.symm.trans h12)
  obtain ⟨v, hv, rfl⟩ := h11.symm
  refine ⟨hxy, ⟨_, B₁.2.gaugeTransform hv⟩, ?_, ?_, ?_⟩
  · rw [← hB₁]
    exact Quotient.sound h11
  · have hout : S.outerPart ⊆ (tubeBox S.tube (S.size 1))ᶜ := by
      rintro q ⟨hq, hq'⟩
      rcases S.exists_eq (S.outer q) with ⟨q', hq1, hqq⟩ | ⟨p, hp, hpq⟩
      · have hq1' : q' ∈ S.outer.source := by
          rw [S.source_outer]
          exact fun h => hq1 (interior_subset (S.isTube.tubeBox_subset_interior
            (S.strictMono_size (by decide)) h))
        exact S.outer.injOn hq1' hq hqq ▸ hq1
      · have hp1 : p ∈ S.inner.source := by
          rw [S.source_inner]
          exact fun h => hp (U.core_mono (S.strictMono_radius.monotone (by decide)) h)
        obtain ⟨v, hv, rfl⟩ := hq' p hp1 hpq
        have hv1 : ‖v.2‖ < S.radius 1 := hv
        exact absurd ⟨v, hv1.le, rfl⟩ hp
    obtain ⟨w, hw, hwA⟩ := hAB.mono hout
    refine ⟨w, hw, fun q hq => (QuaternionBundle.gaugeTransform_apply_congr w
      (h6 q (hout hq)).self_of_nhds.symm).trans (hwA q hq)⟩
  · refine ⟨w, fun p _ => ⟨hw.1.isSmoothAt p, hw.2 p⟩, fun p hp => ?_⟩
    rw [← hwB p hp]
    exact QuaternionBundle.gaugeTransform_apply_congr w (h2 p fun hp' => hp
      (U.core_mono (by linarith) hp')).self_of_nhds.symm

end CircleSum

end FurtherProofs.InstantonKnot

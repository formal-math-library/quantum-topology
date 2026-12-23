/-
The curvature of an anti-self-dual connection on a shell about a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.TubeForm
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.PointBound

/-!
# The curvature on a shell about a circle

An anti-self-dual connection of small energy on a shell about a circle has small curvature inside
the shell.  The bound is the energy of a short piece of the shell, so its mean along the circle is
bounded by the energy of the shell.

## Main results

* `FurtherProofs.InstantonKnot.FlatTube.exists_integral_slices`: integrals over a tube by slices.
* `FurtherProofs.InstantonKnot.FlatTube.exists_energyDensity_le`: the curvature on a shell.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Metric

noncomputable section

namespace FurtherProofs.InstantonKnot

section Window

variable {g : ℝ → ℝ} {ℓ : ℝ}

theorem integral_window (hg : Continuous g) (r s : ℝ) :
    ∫ t in (s - r)..(s + r), g t = (∫ t in (0)..(s + r), g t) - ∫ t in (0)..(s - r), g t :=
  (intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)).symm

theorem continuous_integral_window (hg : Continuous g) (r : ℝ) :
    Continuous fun s => ∫ t in (s - r)..(s + r), g t := by
  simp only [integral_window hg]
  fun_prop

/-- The integral of a periodic function over the short intervals, along one period. -/
theorem integral_integral_window (hg : Continuous g) (hp : Function.Periodic g ℓ) (r : ℝ) :
    ∫ s in (0)..ℓ, ∫ t in (s - r)..(s + r), g t = 2 * r * ∫ t in (0)..ℓ, g t := by
  let G (t : ℝ) := ∫ u in (0)..t, g u
  have hG : Continuous G := by fun_prop
  have hi (a b : ℝ) : IntervalIntegrable G volume a b := hG.intervalIntegrable a b
  have h1 (s : ℝ) : G (s + ℓ) = G s + ∫ t in (0)..ℓ, g t := by
    simpa [G] using hp.intervalIntegral_add_eq_add 0 s fun _ _ => hg.intervalIntegrable _ _
  have h2 : ∫ t in (ℓ + r)..(ℓ - r), G t = ∫ t in r..(-r), G (t + ℓ) := by
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> ring
  simp only [integral_window hg]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_comp_add_right G,
    intervalIntegral.integral_comp_sub_right G,
    intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _), zero_add,
    zero_sub, h2]
  · simp only [h1]
    rw [intervalIntegral.integral_add (hi _ _) (by simp), intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  · exact (hG.comp (by fun_prop)).intervalIntegrable _ _
  · exact (hG.comp (by fun_prop)).intervalIntegrable _ _

/-- The integral of a periodic function over a short interval. -/
theorem integral_window_le (hg : Continuous g) (hp : Function.Periodic g ℓ) (h0 : ∀ s, 0 ≤ g s)
    {r : ℝ} (hr : 0 ≤ r) (hrℓ : 2 * r ≤ ℓ) (s : ℝ) :
    ∫ t in (s - r)..(s + r), g t ≤ ∫ t in (0)..ℓ, g t := by
  rw [← zero_add ℓ, ← hp.intervalIntegral_add_eq (s - r) 0]
  exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
    (.of_forall h0) (hg.intervalIntegrable _ _)

end Window

/-- The integral over the slice depends continuously on the slice. -/
theorem continuous_setIntegral_slice {f : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 3))} {K : ℝ} (hS : MeasurableSet S) (hSv : volume S ≠ ⊤)
    (hf : ContinuousOn f {v | v.2 ∈ S}) (hK : ∀ v, v.2 ∈ S → ‖f v‖ ≤ K) :
    Continuous fun s => ∫ y in S, f (s, y) :=
  continuous_of_dominated (bound := fun _ => K)
    (fun s => (hf.comp (s := S) (by fun_prop) fun y hy => hy).aestronglyMeasurable hS)
    (fun s => ae_restrict_of_forall_mem hS fun y hy => hK (s, y) hy) (integrableOn_const hSv)
    (ae_restrict_of_forall_mem hS fun y hy => hf.comp_continuous (by fun_prop) fun s => hy)

/-- The coordinates of a tube preserve the volume. -/
theorem measurePreserving_tubePoint : MeasurePreserving tubePoint := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have h3 := ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 3))).comp
    (h2.comp h1)
  rw [← Measure.volume_eq_prod] at h3
  exact h3

theorem dist_tubePoint_le (x y : EuclideanSpace ℝ (Fin 4)) :
    dist (tubePoint x) (tubePoint y) ≤ dist x y := by
  have h : dist x y ^ 2 = dist (tubePoint x).1 (tubePoint y).1 ^ 2 +
      dist (tubePoint x).2 (tubePoint y).2 ^ 2 := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Fin.sum_univ_succ]
    rfl
  exact max_le (le_of_sq_le_sq (h ▸ le_add_of_nonneg_right (sq_nonneg _)) dist_nonneg)
    (le_of_sq_le_sq (h ▸ le_add_of_nonneg_left (sq_nonneg _)) dist_nonneg)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace FlatTube

variable {T : MetricFrame I M 4} {ℓ c σ ρ r R : ℝ} {f : M → ℝ}

/-- A continuous function is bounded on the shells. -/
theorem exists_norm_map_le (U : FlatTube T ℓ c σ ρ) (hℓ : 0 < ℓ) (hσ : σ < r) (hR : R < ρ)
    (hf : Continuous f) : ∃ K, ∀ v ∈ tubeDomain r R, ‖f (U.map v)‖ ≤ K := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) := {y | r ≤ ‖y‖ ∧ ‖y‖ ≤ R}
  have hS (y) (hy : y ∈ S) : σ < ‖y‖ ∧ ‖y‖ < ρ := ⟨hσ.trans_le hy.1, hy.2.trans_lt hR⟩
  have hc : IsCompact S := (isCompact_closedBall 0 R).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun y hy => by simpa using hy.2
  obtain ⟨K, hK⟩ := ((isCompact_Icc (a := 0) (b := ℓ)).prod hc).exists_bound_of_continuousOn
    (hf.comp_continuousOn (U.contMDiffOn_map.continuousOn.mono fun v hv => hS _ hv.2))
  refine ⟨K, fun v hv => ?_⟩
  obtain ⟨w, hw, h⟩ := (U.image_slices hℓ hS).subset
    (mem_image_of_mem U.map (x := v) ⟨hv.1.le, hv.2.le⟩)
  rw [← h]
  exact hK w ⟨Ico_subset_Icc_self hw.1, hw.2⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M]
  [BorelSpace M]

/-- **Integrals over a tube by slices.** -/
theorem exists_integral_slices (U : FlatTube T ℓ c σ ρ) (hℓ : 0 < ℓ) (hc : 0 < c) (hσ : σ < r)
    (hR : R < ρ) (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) :
    ∃ g : ℝ → ℝ, Continuous g ∧ Function.Periodic g ℓ ∧ (∀ s, 0 ≤ g s) ∧
      ∫ s in (0)..ℓ, g s = ∫ x in U.map '' tubeDomain r R, f x ∂T.volume ∧
      ∀ a b, a ≤ b →
        IntegrableOn (fun v => c ^ 4 * f (U.map v)) (Ioc a b ×ˢ {y | r < ‖y‖ ∧ ‖y‖ < R}) ∧
        ∫ v in Ioc a b ×ˢ {y | r < ‖y‖ ∧ ‖y‖ < R}, c ^ 4 * f (U.map v) = ∫ s in a..b, g s := by
  set S : Set (EuclideanSpace ℝ (Fin 3)) := {y | r < ‖y‖ ∧ ‖y‖ < R}
  have hSσ (y) (hy : y ∈ S) : σ < ‖y‖ ∧ ‖y‖ < ρ := ⟨hσ.trans hy.1, hy.2.trans hR⟩
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  have hSv : volume S ≠ ⊤ := ((measure_mono fun y hy => by simpa using hy.2.le).trans_lt
    (measure_closedBall_lt_top (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := R))).ne
  obtain ⟨K, hK⟩ := U.exists_norm_map_le hℓ hσ hR (hf.const_mul (c ^ 4))
  have hfc : ContinuousOn (fun v => c ^ 4 * f (U.map v)) {v | v.2 ∈ S} :=
    (hf.const_mul (c ^ 4)).comp_continuousOn
      (U.contMDiffOn_map.continuousOn.mono fun v hv => hSσ _ hv)
  have hi {J : Set ℝ} (hJ : MeasurableSet J) (hJv : volume J ≠ ⊤) :
      IntegrableOn (fun v => c ^ 4 * f (U.map v)) (J ×ˢ S) := by
    refine IntegrableOn.of_bound ?_
      ((hfc.mono fun v hv => hv.2).aestronglyMeasurable (hJ.prod hS)) K
      (ae_restrict_of_forall_mem (hJ.prod hS) fun v hv => hK v hv.2)
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hJv.lt_top hSv.lt_top
  have h1 (v) : 0 ≤ c ^ 4 * f (U.map v) := mul_nonneg (by positivity) (h0 _)
  refine ⟨fun s => ∫ y in S, c ^ 4 * f (U.map (s, y)), continuous_setIntegral_slice hS hSv hfc hK,
    fun s => setIntegral_congr_fun hS fun y hy => ?_, fun s => integral_nonneg fun y => h1 _, ?_,
    fun a b hab => ⟨hi measurableSet_Ioc (by simp), ?_⟩⟩
  · have h := U.map_add_period (v := (s, y)) (hSσ y hy) 1
    rw [Int.cast_one, one_mul] at h
    simp only [h]
  · have hi' := hi (J := Ico 0 ℓ) measurableSet_Ico (by simp)
    rw [intervalIntegral.integral_of_le hℓ.le, ← integral_Ico_eq_integral_Ioc,
      integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hf.aestronglyMeasurable]
    refine (setIntegral_prod _ hi').symm.trans
      ((integral_eq_lintegral_of_nonneg_ae (.of_forall h1) hi'.aestronglyMeasurable).trans ?_)
    congr 1
    refine Eq.trans ?_ (U.setLIntegral_slices hℓ hc hS hSσ _).symm
    simp only [ENNReal.ofReal_mul (show 0 ≤ c ^ 4 by positivity)]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  · rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_prod _ (hi measurableSet_Ioc (by simp))

end FlatTube

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

variable (I M) in
/-- **The curvature on a shell.**  An anti-self-dual connection of small energy on a shell about a
circle has small curvature inside the shell: its square is bounded by the energy of a short piece
of the shell. -/
theorem FlatTube.exists_energyDensity_le : ∃ δ > 0, ∃ C : ℝ,
    ∀ {T : MetricFrame I M 4} (F : QuaternionBundle T) {ℓ c σ ρ r : ℝ} (U : FlatTube T ℓ c σ ρ),
      0 < c → 0 < r → r ≤ ℓ → σ < r → 64 * r < ρ → ∀ A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ],
      F.IsConnection A → (∀ v ∈ tubeDomain r (64 * r), ∀ i, F.selfDualCurvature A i (U.map v) = 0) →
      let e := ∫ x in U.map '' tubeDomain r (64 * r), F.energyDensity A x ∂T.volume
      e ≤ δ → ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ s, φ s ≤ C * e) ∧
        (∀ v ∈ tubeDomain (2 * r) (32 * r), (c * r) ^ 4 * F.energyDensity A (U.map v) ≤ φ v.1) ∧
        r⁻¹ * ∫ s in (0)..ℓ, φ s ≤ C * e := by
  obtain ⟨ε, C, hε, hC, h⟩ := PropertyP.exists_curvatureSq_le
  refine ⟨ε / 2, by positivity, 16 * C, fun {T} F {ℓ c σ ρ r} U hc hr hrℓ hσ hρ A hA hsd => ?_⟩
  intro e he
  obtain ⟨g, hg, hp, hg0, hge, hgi⟩ := U.exists_integral_slices (r := r) (R := 64 * r)
    (hr.trans_le hrℓ) hc hσ hρ (QuaternionBundle.continuous_energyDensity hA)
    (F.energyDensity_nonneg A)
  have hge : ∫ s in (0)..ℓ, g s = e := hge
  have hle (s : ℝ) : ∫ t in (s - r / 2)..(s + r / 2), g t ≤ e :=
    hge ▸ integral_window_le hg hp hg0 (by positivity) (by linarith) s
  refine ⟨fun s => 16 * C * ∫ t in (s - r / 2)..(s + r / 2), g t,
    (continuous_integral_window hg _).const_mul _,
    fun s => mul_le_mul_of_nonneg_left (hle s) (by positivity), fun v hv => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, tubePoint x = v := tubeEquiv.surjective v
    have hS : closedBall x (r / 2) ⊆ tubePoint ⁻¹' tubeDomain r (64 * r) := fun z hz => by
      have h1 := (le_max_right _ _).trans ((dist_tubePoint_le z x).trans hz)
      have h2 := abs_le.1 ((abs_norm_sub_norm_le _ _).trans ((dist_eq_norm _ _).symm.trans_le h1))
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hS' (z) (hz : z ∈ closedBall x (r / 2)) : tubePoint z ∈ tubeDomain σ ρ :=
      ⟨hσ.trans (hS hz).1, (hS hz).2.trans hρ⟩
    set s := (tubePoint x).1
    have hE : ∫ z in ball x (r / 2), PropertyP.curvatureSq (U.form F A) z ≤
        2 * ∫ t in (s - r / 2)..(s + r / 2), g t := by
      obtain ⟨hi, h2⟩ := hgi (s - r / 2) (s + r / 2) (by linarith)
      have hm : MeasurableEmbedding tubePoint := tubeEquiv.toHomeomorph.measurableEmbedding
      rw [← h2, ← measurePreserving_tubePoint.setIntegral_preimage_emb hm, ← integral_const_mul]
      refine (setIntegral_congr_fun measurableSet_ball fun z hz => ?_).trans_le
        (setIntegral_mono_set
          (((measurePreserving_tubePoint.integrableOn_comp_preimage hm).2 hi).const_mul 2)
          (.of_forall fun z => ?_) (LE.le.eventuallyLE fun z hz => ?_))
      · rw [U.curvatureSq_form hA (hS' z (ball_subset_closedBall hz)), mul_assoc]
      · exact mul_nonneg zero_le_two (mul_nonneg (by positivity) (F.energyDensity_nonneg A _))
      · have h1 := abs_lt.1 ((le_max_left _ _).trans_lt ((dist_tubePoint_le z x).trans_lt hz))
        exact ⟨⟨by linarith, by linarith⟩, hS (ball_subset_closedBall hz)⟩
    have h1 := h (A := U.form F A) (c := x) (R := r / 2) (by positivity)
      ((U.isConnectionOn_form hA).contDiffOn.mono hS')
      (fun z hz v => (U.isConnectionOn_form hA).re z v (hS' z hz)) (fun z hz => by
        rw [U.selfDualSq_form hA (hS' z (ball_subset_closedBall hz))]
        simp [hsd _ (hS (ball_subset_closedBall hz))]) (hE.trans (by linarith [hle s]))
    rw [U.curvatureSq_form hA (hS' x (mem_closedBall_self (by positivity)))] at h1
    calc _ = 8 * ((r / 2) ^ 4 * (2 * c ^ 4 * F.energyDensity A (U.map (tubePoint x)))) := by ring
      _ ≤ 8 * (C * (2 * ∫ t in (s - r / 2)..(s + r / 2), g t)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hE hC.le)) (by norm_num)
      _ = _ := by ring
  · rw [intervalIntegral.integral_const_mul, integral_integral_window hg hp, hge]
    refine le_of_eq ?_
    field_simp

end FurtherProofs.InstantonKnot

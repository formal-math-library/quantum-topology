/-
The charge of a connection on a four-manifold with torus ends, from its values there.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.EndValue
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Time
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Volume

/-!
# The charge on manifolds with torus ends

Let a connection on a framed four-manifold with ends `T³ × (0, ∞)` have no time component on the
ends and components `β` along the torus which do not depend on the time.  Then its charge is the
sum over the ends of the integrals of `⟨β₀, β₁ β₂⟩` over the torus.  For `β = u⁻¹ du` these are the
degrees of the maps `u`.

## Main results

* `FurtherProofs.PropertyP.IsTorusTime.integral_eq_sum`: integrals over the ends.
* `FurtherProofs.PropertyP.IsEndSystem.charge_eq_sum`: the charge.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The integral of the derivative of a step. -/
theorem setIntegral_deriv_stepCutoff {r : ℝ} (hr : 0 ≤ r) :
    ∫ t in Ioi 0, deriv (stepCutoff r) t = -1 := by
  have h1 : ∫ t in Ioi 0, deriv (stepCutoff r) t = ∫ t in Ioc 0 (r + 1), deriv (stepCutoff r) t :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun t ht => deriv_stepCutoff_eq_zero fun h => ht.2 ⟨ht.1, h.2⟩
  rw [h1, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (contDiff_stepCutoff r).differentiable (by simp) t)
      (((contDiff_stepCutoff r).continuous_deriv (by simp)).intervalIntegrable _ _),
    stepCutoff_eq_one hr, stepCutoff_eq_zero le_rfl]
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {κ : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G}
  {A : Fin 4 → M → ℍ[ℝ]} {β : κ → Fin 3 → (Fin 3 → ℝ) → ℍ[ℝ]}

/-- The three-form at the points of an end. -/
theorem IsTorusTime.sum_frameDeriv_mul_wedgeField (h : IsTorusTime τ Φ) (k : κ)
    (hβ0 : ∀ i y, (β k i y).re = 0) {t : ℝ} (ht : 0 < t) (y : Fin 3 → ℝ)
    (hβ : ∀ j, A j ((Φ k).toFun (t, y)) =
      ∑ i : Fin 3, (Φ k).turn y i.succ j • ((Φ k).length i)⁻¹ • β k i y) :
    (∏ i, (Φ k).length i) * ∑ l, frameDeriv e l τ ((Φ k).toFun (t, y)) *
        wedgeField (fun i => A i ((Φ k).toFun (t, y)))
          (fun i j => ⁅A i ((Φ k).toFun (t, y)), A j ((Φ k).toFun (t, y))⁆) l =
      -6 * inner ℝ (β k 0 y) (β k 1 y * β k 2 y) := by
  have h1 := sum_mul_wedgeField ((Φ k).turn y) (b := fun i => ((Φ k).length i)⁻¹ • β k i y)
    fun i => by simp [hβ0]
  simp only [h.frameDeriv_time k ht, hβ]
  rw [h1, (Matrix.mem_specialOrthogonalGroup_iff.1 ((Φ k).turn_mem y)).2, smul_mul_smul_comm,
    real_inner_smul_left, real_inner_smul_right, Fin.prod_univ_three]
  have h0 := (Φ k).length_pos 0
  have h1 := (Φ k).length_pos 1
  have h2 := (Φ k).length_pos 2
  field_simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [Fintype κ]

/-- The integral of a function which vanishes off the ends. -/
theorem IsTorusTime.integral_eq_sum (h : IsTorusTime τ Φ) (he : IsLocalFrameOn I E ∞ e univ)
    {f : M → ℝ} (hf : Integrable f (frameVolume e)) (h0 : ∀ x, τ x ≤ 0 → f x = 0) :
    ∫ x, f x ∂frameVolume e =
      ∑ k, (∏ i, (Φ k).length i) * ∫ p in endCube, f ((Φ k).toFun p) := by
  have hm : ∀ k, MeasurableSet (Φ k).region := fun k => by
    rw [← (Φ k).image_endCube]
    exact measurableSet_endCube.image_of_continuousOn_injOn
      ((Φ k).contMDiffOn_toFun.continuousOn.mono fun p hp => hp.1) (Φ k).injOn_endCube
  have hd : Pairwise (Function.onFun Disjoint fun k => (Φ k).region) := fun k l hkl =>
    Set.disjoint_left.2 fun x hx hx' => by
      obtain ⟨⟨t, y⟩, ht, rfl⟩ := hx
      obtain ⟨⟨t', y'⟩, ht', hxy⟩ := hx'
      have h1 := h.height l t' y' ht'
      rw [hxy, h.height k t y ht] at h1
      subst h1
      exact hkl (h.disjoint k l t y y' ht hxy.symm)
  have h1 : ∀ x ∉ ⋃ k, (Φ k).region, f x = 0 := fun x hx => h0 x (not_lt.1 fun hx0 => hx <| by
    obtain ⟨k, y, hy⟩ := h.exists_eq x hx0
    exact mem_iUnion.2 ⟨k, (τ x, y), hx0, hy⟩)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h1,
    integral_iUnion_fintype hm hd fun k => hf.integrableOn]
  exact Finset.sum_congr rfl fun k _ => (Φ k).setIntegral_region he hf.aestronglyMeasurable.restrict

namespace IsEndSystem

/-- The shells of unit length have bounded volume. -/
theorem exists_frameVolume_shell_le (h : IsEndSystem τ Φ) (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ V : ℝ, ∀ n : ℕ, frameVolume e {x | τ x ∈ Icc (n : ℝ) (n + 1)} ≤ ENNReal.ofReal V := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hτ : Measurable τ := h.contMDiff.continuous.measurable
  have h0 : frameVolume e {x | τ x ≤ 0} ≠ ⊤ := (h.isCompact_le 0).measure_lt_top.ne
  have hk : ∀ (n : ℕ) k, frameVolume e ({x | τ x ∈ Icc (n : ℝ) (n + 1)} ∩ (Φ k).region) ≤
      ENNReal.ofReal (∏ i, (Φ k).length i) := fun n k => by
    have hS : MeasurableSet {x | τ x ∈ Icc (n : ℝ) (n + 1)} := hτ measurableSet_Icc
    have hs : (Φ k).toFun ⁻¹' {x | τ x ∈ Icc (n : ℝ) (n + 1)} ∩ endCube ⊆
        Icc (n : ℝ) (n + 1) ×ˢ univ.pi fun _ => Ico 0 1 := fun ⟨t, y⟩ hp =>
      ⟨(h.height k t y hp.2.1).symm ▸ hp.1, hp.2.2⟩
    rw [← Measure.restrict_apply hS, ← (Φ k).smul_map_restrict he, Measure.smul_apply,
      Measure.map_apply_of_aemeasurable (Φ k).aemeasurable_toFun hS, smul_eq_mul,
      Measure.restrict_apply' measurableSet_endCube]
    refine mul_le_of_le_one_right' ((measure_mono hs).trans_eq ?_)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, volume_pi_pi]
    simp
  refine ⟨(frameVolume e {x | τ x ≤ 0} + ∑ k, ENNReal.ofReal (∏ i, (Φ k).length i)).toReal,
    fun n => ?_⟩
  rw [ENNReal.ofReal_toReal (ENNReal.add_ne_top.2
    ⟨h0, ENNReal.sum_ne_top.2 fun k _ => ENNReal.ofReal_ne_top⟩)]
  calc _ ≤ frameVolume e ({x | τ x ≤ 0} ∪
        ⋃ k, ({x | τ x ∈ Icc (n : ℝ) (n + 1)} ∩ (Φ k).region)) := measure_mono fun x hx => by
        rcases le_or_gt (τ x) 0 with h' | h'
        · exact Or.inl h'
        · obtain ⟨k, y, hy⟩ := h.exists_eq x h'
          exact Or.inr (mem_iUnion.2 ⟨k, hx, (τ x, y), h', hy⟩)
    _ ≤ _ := (measure_union_le _ _).trans (by
        gcongr
        exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun k _ => hk n k))

variable [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- **The charge is the sum of the values of the ends.** -/
theorem charge_eq_sum (h : IsEndSystem τ Φ) (he : IsLocalFrameOn I E ∞ e univ)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0)
    (hE : Integrable (energyDensity he A) (frameVolume e)) (hβ0 : ∀ k i y, (β k i y).re = 0)
    (hβ : ∀ k t y j, 1 ≤ t → A j ((Φ k).toFun (t, y)) =
      ∑ i : Fin 3, (Φ k).turn y i.succ j • ((Φ k).length i)⁻¹ • β k i y) :
    charge he A = (2 * Real.pi ^ 2)⁻¹ * ∑ k, ∫ y in univ.pi fun _ => Ico 0 1,
      inner ℝ (β k 0 y) (β k 1 y * β k 2 y) := by
  obtain ⟨V, hV⟩ := h.exists_frameVolume_shell_le he
  have hc : ∀ i, Continuous (A i) := fun i => (hA i).continuous
  obtain ⟨K, hK⟩ := ((h.isCompact_le 1).image (continuous_pi hc)).isBounded.exists_norm_le
  have hAK : ∀ i x, ‖A i x‖ ≤ K := fun i x => by
    rcases le_or_gt (τ x) 1 with hx | hx
    · exact (norm_le_pi_norm (fun i => A i x) i).trans (hK _ (mem_image_of_mem _ hx))
    · obtain ⟨k, y, hy⟩ := h.exists_eq x (one_pos.trans hx)
      rw [← hy, hβ k _ y i hx.le, ← hβ k 1 y i le_rfl]
      exact (norm_le_pi_norm (fun i => A i ((Φ k).toFun (1, y))) i).trans
        (hK _ (mem_image_of_mem _ (h.height k 1 y one_pos).le))
  have hfin := isLocallyFiniteMeasure_frameVolume he
  refine congrArg _ (integral_chargeDensity_eq (B := A) he (h.isExhaustion he) hA hA0 hE hV
    (fun i => (hc i).aestronglyMeasurable) hAK (fun i => by simp) (fun i => by simp) fun n hn => ?_)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw : ∀ l, Continuous fun x =>
      wedgeField (fun i => A i x) (fun i j => ⁅A i x, A j x⁆) l := fun l => by
    refine Fin.cases ?_ (fun l => ?_) l <;>
      simp only [wedgeField, Ring.lie_def, Fin.cons_zero, Fin.cons_succ] <;> fun_prop
  have hs : HasCompactSupport fun x => deriv (stepCutoff n) (τ x) :=
    (h.isExhaustion he).hasCompactSupport_comp (ψ := deriv (stepCutoff n)) (r := n + 2) fun t ht =>
      deriv_stepCutoff_eq_zero fun h' => by linarith [h'.2]
  have hd : Continuous fun x => deriv (stepCutoff n) (τ x) :=
    ((contDiff_stepCutoff n).continuous_deriv (by simp)).comp h.contMDiff.continuous
  have hl : Continuous fun x => ∑ l, frameDeriv e l τ x *
      wedgeField (fun i => A i x) (fun i j => ⁅A i x, A j x⁆) l :=
    continuous_finsetSum _ fun l _ => (contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he l) h.contMDiff).continuous.mul (hw l)
  have hf : Integrable (fun x => deriv (stepCutoff n) (τ x) * ∑ l, frameDeriv e l τ x *
      wedgeField (fun i => A i x) (fun i j => ⁅A i x, A j x⁆) l) (frameVolume e) :=
    (hd.mul hl).integrable_of_hasCompactSupport hs.mul_right
  rw [h.integral_eq_sum he hf fun x hx => by
    rw [deriv_stepCutoff_eq_zero fun h' => by linarith [h'.1], zero_mul], Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hS : ∫ p in endCube, deriv (stepCutoff n) p.1 *
      (-6 * inner ℝ (β k 0 p.2) (β k 1 p.2 * β k 2 p.2)) =
      6 * ∫ y in univ.pi fun _ => Ico 0 1, inner ℝ (β k 0 y) (β k 1 y * β k 2 y) := by
    rw [endCube, Measure.volume_eq_prod, setIntegral_prod_mul (fun t => deriv (stepCutoff n) t)
      fun y => -6 * inner ℝ (β k 0 y) (β k 1 y * β k 2 y), setIntegral_deriv_stepCutoff
      (by positivity), integral_const_mul]
    ring
  rw [← hS, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_endCube fun ⟨t, y⟩ hp => ?_
  change _ * (deriv (stepCutoff n) (τ ((Φ k).toFun (t, y))) * _) = deriv (stepCutoff n) t * _
  rw [h.height k t y hp.1]
  rcases lt_or_ge t 1 with ht | ht
  · rw [deriv_stepCutoff_eq_zero fun h' => by linarith [h'.1]]
    simp
  · rw [← h.sum_frameDeriv_mul_wedgeField k (hβ0 k) hp.1 y fun j => hβ k t y j ht]
    ring

end IsEndSystem

end FurtherProofs.PropertyP

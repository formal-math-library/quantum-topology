/-
The elements of a Lie group with small adjoint action.
-/
import Canon.Lemmas.Goldman.Ergodicity.OneParameter
import Canon.Lemmas.Goldman.Symplectic.Slice
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Balls of the adjoint action

The elements whose adjoint action is within `δ` of the identity form a set invariant under the
centre of a compact connected Lie group.  Its Haar measure is at most a multiple of `δ ^ k`, `k`
the dimension of a complement `C` of the centre of the Lie algebra: a grid of `δ ^ (-k)` points of
`C` gives as many disjoint translates of it.

## Main results

* `Goldman.adjointBall`: the set.
* `Goldman.exists_norm_chartAd_le`, `Goldman.mul_mem_adjointBall`: products.
* `Goldman.exists_measure_adjointBall_le`: its measure.
-/

open Filter Function MeasureTheory Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace Goldman

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]

/-- The elements whose adjoint action is within `δ` of the identity. -/
def adjointBall (δ : ℝ) : Set G :=
  {k | ‖chartAd 𝓘(ℝ, E) k - ContinuousLinearMap.id ℝ E‖ ≤ δ}

variable {E}

/-- Membership in a ball of the adjoint action. -/
theorem mem_adjointBall {δ : ℝ} {k : G} :
    k ∈ adjointBall E δ ↔ ‖chartAd 𝓘(ℝ, E) k - ContinuousLinearMap.id ℝ E‖ ≤ δ :=
  Iff.rfl

/-- The balls of the adjoint action grow with the radius. -/
theorem adjointBall_mono {δ δ' : ℝ} (h : δ ≤ δ') :
    adjointBall E δ ⊆ (adjointBall E δ' : Set G) := fun _ hk => le_trans hk h

variable [LieGroup 𝓘(ℝ, E) ∞ G]

/-- The adjoint action of a product is close to the identity if those of the factors are. -/
theorem mul_mem_adjointBall {δ δ' M : ℝ} {a b : G} (hM : ‖chartAd 𝓘(ℝ, E) a‖ ≤ M)
    (ha : a ∈ adjointBall E δ) (hb : b ∈ adjointBall E δ') :
    a * b ∈ adjointBall E (M * δ' + δ) := by
  rw [mem_adjointBall, chartAd_mul,
    show chartAd 𝓘(ℝ, E) a ∘L chartAd 𝓘(ℝ, E) b - ContinuousLinearMap.id ℝ E =
      chartAd 𝓘(ℝ, E) a ∘L (chartAd 𝓘(ℝ, E) b - ContinuousLinearMap.id ℝ E) +
        (chartAd 𝓘(ℝ, E) a - ContinuousLinearMap.id ℝ E) by
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]; abel]
  refine (norm_add_le _ _).trans (add_le_add ?_ ha)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hM hb (norm_nonneg _) ((norm_nonneg _).trans hM))

/-- The inverse of an element with small adjoint action has small adjoint action. -/
theorem inv_mem_adjointBall {δ M : ℝ} {a : G} (hM : ‖chartAd 𝓘(ℝ, E) a⁻¹‖ ≤ M)
    (ha : a ∈ adjointBall E δ) : a⁻¹ ∈ adjointBall E (M * δ) := by
  rw [mem_adjointBall, show chartAd 𝓘(ℝ, E) a⁻¹ - ContinuousLinearMap.id ℝ E =
    -(chartAd 𝓘(ℝ, E) a⁻¹ ∘L (chartAd 𝓘(ℝ, E) a - ContinuousLinearMap.id ℝ E)) by
      rw [ContinuousLinearMap.comp_sub, ← chartAd_mul, inv_mul_cancel, chartAd_one,
        ContinuousLinearMap.comp_id]
      abel, norm_neg]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hM ha (norm_nonneg _) ((norm_nonneg _).trans hM))

/-- A conjugate of an element with small adjoint action has small adjoint action. -/
theorem conj_mem_adjointBall {δ M : ℝ} {a : G} (k : G) (hM : ∀ g : G, ‖chartAd 𝓘(ℝ, E) g‖ ≤ M)
    (ha : a ∈ adjointBall E δ) : k * a * k⁻¹ ∈ adjointBall E (M * δ * M) := by
  rw [mem_adjointBall,
    show chartAd 𝓘(ℝ, E) (k * a * k⁻¹) - ContinuousLinearMap.id ℝ E =
      chartAd 𝓘(ℝ, E) k ∘L (chartAd 𝓘(ℝ, E) a - ContinuousLinearMap.id ℝ E) ∘L
        chartAd 𝓘(ℝ, E) k⁻¹ by
      have h : chartAd 𝓘(ℝ, E) k ∘L chartAd 𝓘(ℝ, E) k⁻¹ = ContinuousLinearMap.id ℝ E := by
        rw [← chartAd_mul, mul_inv_cancel, chartAd_one]
      rw [chartAd_mul, chartAd_mul, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.id_comp, h, ContinuousLinearMap.comp_assoc]]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hM0 := (norm_nonneg _).trans (hM k)
  refine (mul_le_mul (hM k) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul ha (hM k⁻¹) (norm_nonneg _) ((norm_nonneg _).trans ha))) (norm_nonneg _)
      hM0).trans (le_of_eq ?_)
  ring

variable [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G]

/-- The adjoint action is continuous. -/
theorem continuous_chartAd : Continuous fun k : G => chartAd 𝓘(ℝ, E) k := by
  obtain ⟨n, ι, hι, hinj, -⟩ := exists_injective_unitary_representation E G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨L, hL⟩ := (repDeriv (E := E) ι).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (repDeriv_injective hι hinj))
  refine continuous_clm_apply.2 fun v => ?_
  have h : (fun k : G => chartAd 𝓘(ℝ, E) k v) =
      fun k => L (ι k * repDeriv ι v * ι k⁻¹) := funext fun k => by
    rw [← repDeriv_chartAd hι]
    exact (LinearMap.congr_fun hL _).symm
  rw [h]
  exact L.continuous_of_finiteDimensional.comp
    ((hι.mul continuous_const).mul (hι.comp continuous_inv))

/-- The adjoint action of a compact Lie group is bounded. -/
theorem exists_norm_chartAd_le : ∃ M : ℝ, 1 ≤ M ∧ ∀ k : G, ‖chartAd 𝓘(ℝ, E) k‖ ≤ M := by
  obtain ⟨C, hC⟩ :=
    (isCompact_range (continuous_chartAd (E := E) (G := G))).isBounded.exists_norm_le
  exact ⟨max C 1, le_max_right _ _, fun k => (hC _ ⟨k, rfl⟩).trans (le_max_left _ _)⟩

/-- The balls of the adjoint action are closed. -/
theorem isClosed_adjointBall (δ : ℝ) : IsClosed (adjointBall E δ : Set G) :=
  isClosed_le ((continuous_chartAd.sub continuous_const).norm) continuous_const

variable [ConnectedSpace G]

/-- The balls of the adjoint action are invariant under the centre. -/
theorem mul_mem_adjointBall_of_mem_center {δ : ℝ} {a z : G} (hz : z ∈ Subgroup.center G)
    (ha : a ∈ adjointBall E δ) : a * z ∈ adjointBall E δ := by
  rw [mem_adjointBall, chartAd_mul, (mem_center_iff_chartAd_eq_id z).1 hz,
    ContinuousLinearMap.comp_id]
  exact ha

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {C : Submodule ℝ E}

omit [ConnectedSpace G] in
/-- **The measure of a ball of the adjoint action** is at most a multiple of `δ ^ k`, `k` the
dimension of a subspace meeting the centre of the Lie algebra in `0`. -/
theorem exists_measure_adjointBall_le (hC : Disjoint (centerSubmodule 𝓘(ℝ, E) G) C) :
    ∃ K : ℝ≥0, ∀ δ : ℝ, 0 < δ →
      μ (adjointBall E δ) ≤ K * ENNReal.ofReal (δ ^ Module.finrank ℝ C) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨M, hM1, hM⟩ := exists_norm_chartAd_le (E := E) (G := G)
  obtain ⟨hts, ht0, -⟩ := rightLogDeriv_transversal (G := G) C
  set o := origin 𝓘(ℝ, E) G
  let f : C → E →L[ℝ] E := fun c => chartAd 𝓘(ℝ, E) (transversal E (G := G) C c)
  have hf : ContDiffAt ℝ ∞ f 0 := contDiffAt_chartAd 𝓘(ℝ, E) hts.self_of_nhds
  -- the derivative at `0` is injective
  have hinj : Injective (fderiv ℝ f 0) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    refine Subtype.ext (Submodule.disjoint_def.1 hC _ ((mem_centerSubmodule _).2 fun a => ?_) v.2)
    have hs := mem_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G)
    have hp : ∀ᶠ q in 𝓝 o, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun b => (param 𝓘(ℝ, E) G b)⁻¹) q :=
      Eventually.mono ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G)).mem_nhds hs) fun q hq =>
        (contMDiffAt_param _ hq).inv
    have hp0 := contMDiffAt_param 𝓘(ℝ, E) hs
    have hA : HasFDerivAt (fun b => chartAd 𝓘(ℝ, E) (param 𝓘(ℝ, E) G b))
        (fderiv ℝ (fun b => chartAd 𝓘(ℝ, E) (param 𝓘(ℝ, E) G b)) o) o :=
      ((contDiffAt_chartAd 𝓘(ℝ, E) hp0).differentiableAt (by simp)).hasFDerivAt
    have hlin : HasFDerivAt (fun c : C => o + (c : E)) C.subtypeL 0 :=
      C.subtypeL.hasFDerivAt.const_add _
    have hd : fderiv ℝ f 0 = fderiv ℝ (fun b => chartAd 𝓘(ℝ, E) (param 𝓘(ℝ, E) G b)) o ∘L
        C.subtypeL :=
      (HasFDerivAt.comp (g := fun b => chartAd 𝓘(ℝ, E) (param 𝓘(ℝ, E) G b))
        (f := fun c : C => o + (c : E)) (0 : C) (by simpa using hA) hlin).fderiv
    have hlog : logDeriv 𝓘(ℝ, E) (fun b => (param 𝓘(ℝ, E) G b)⁻¹) o (v : E) = -(v : E) := by
      rw [logDeriv_inv _ hp0,
        show logDeriv 𝓘(ℝ, E) (param 𝓘(ℝ, E) G) o = ContinuousLinearMap.id ℝ E from
          chartLogDeriv_origin 𝓘(ℝ, E) (G := G)]
      rw [show param 𝓘(ℝ, E) G o = 1 from param_origin _, chartAd_one]
      simp
    have h := fderiv_chartAd_inv 𝓘(ℝ, E) hp (v : E) a
    simp only [inv_inv] at h
    have h2 := DFunLike.congr_fun (DFunLike.congr_fun hd v) a
    rw [hv] at h2
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, zero_apply] at h2
    rw [← h2, hlog] at h
    rw [structureForm_swap]
    simpa [o] using h.symm
  obtain ⟨a, ha, hanti⟩ : ∃ a > 0, ∀ v, a * ‖v‖ ≤ ‖fderiv ℝ f 0 v‖ := by
    obtain ⟨K, hK, hKv⟩ := (fderiv ℝ f 0).toLinearMap.exists_antilipschitzWith
      (LinearMap.ker_eq_bot.2 hinj)
    refine ⟨(K : ℝ)⁻¹, inv_pos.2 hK, fun v => ?_⟩
    rw [inv_mul_le_iff₀ (NNReal.coe_pos.2 hK)]
    simpa [dist_eq_norm] using hKv.le_mul_dist v 0
  obtain ⟨η, hη, hlow⟩ : ∃ η > 0, ∀ c c' : C, ‖c‖ ≤ η → ‖c'‖ ≤ η →
      a / 2 * ‖c - c'‖ ≤ ‖f c - f c'‖ := by
    have h := ((hf.hasStrictFDerivAt (by simp)).isLittleO.def (half_pos ha))
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
    refine ⟨η / 2, half_pos hη, fun c c' hc hc' => ?_⟩
    have hp : ((c, c') : C × C) ∈ Metric.ball (0, 0) η := by
      rw [← ball_prod_same, Set.mem_prod, mem_ball_zero_iff, mem_ball_zero_iff]
      exact ⟨lt_of_le_of_lt hc (by linarith), lt_of_le_of_lt hc' (by linarith)⟩
    have h1 := hball _ hp
    have h2 := norm_sub_norm_le (fderiv ℝ f 0 (c - c')) (f c - f c')
    rw [norm_sub_rev (fderiv ℝ f 0 (c - c'))] at h2
    have h3 := hanti (c - c')
    simp only at h1
    linarith
  set d := Module.finrank ℝ C
  let J : (Fin d → ℝ) ≃L[ℝ] C := ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  obtain ⟨Λ, hΛ, hJ, hJs⟩ : ∃ Λ > 0, (∀ p, ‖J p‖ ≤ Λ * ‖p‖) ∧ ∀ c, ‖J.symm c‖ ≤ Λ * ‖c‖ := by
    refine ⟨max ‖(J : (Fin d → ℝ) →L[ℝ] C)‖ ‖(J.symm : C →L[ℝ] Fin d → ℝ)‖ + 1,
      by positivity, fun p => ?_, fun c => ?_⟩
    · refine ((J : (Fin d → ℝ) →L[ℝ] C).le_opNorm p).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    · refine ((J.symm : C →L[ℝ] Fin d → ℝ).le_opNorm c).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  -- spacing `t δ`, side `η / Λ`
  set t := 5 * M * Λ / a with htdef
  have ht : 0 < t := by positivity
  refine ⟨((t * Λ / η) ^ d).toNNReal, fun δ hδ => ?_⟩
  set N := ⌊η / Λ / (t * δ)⌋₊ + 1
  let c : (Fin d → Fin N) → C := fun j => J fun i => t * δ * (j i : ℕ)
  have hc : ∀ j, ‖c j‖ ≤ η := fun j => by
    refine (hJ _).trans ?_
    rw [← le_div_iff₀' hΛ]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_of_nonneg (by positivity), ← le_div_iff₀' (by positivity)]
    exact le_trans (Nat.cast_le.2 (Nat.le_of_lt_succ (j i).2))
      (Nat.floor_le (by positivity))
  have hsep : Pairwise (Disjoint on fun j =>
      (fun x => transversal E C (c j) * x) ⁻¹' (adjointBall E δ : Set G)) := fun i j hij => by
    refine Set.disjoint_left.2 fun x hi hj => hij ?_
    rw [Set.mem_preimage, mem_adjointBall, chartAd_mul] at hi hj
    have h1 : ‖f (c i) - f (c j)‖ ≤ 2 * δ * M := by
      rw [show f (c i) - f (c j) = (chartAd 𝓘(ℝ, E) (transversal E C (c i)) ∘L chartAd 𝓘(ℝ, E) x -
          chartAd 𝓘(ℝ, E) (transversal E C (c j)) ∘L chartAd 𝓘(ℝ, E) x) ∘L
            chartAd 𝓘(ℝ, E) x⁻¹ by
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc,
          ContinuousLinearMap.comp_assoc, ← chartAd_mul, mul_inv_cancel, chartAd_one,
          ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_id]]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ?_ (hM _) (norm_nonneg _) (by positivity))
      rw [two_mul, ← sub_sub_sub_cancel_right _ _ (ContinuousLinearMap.id ℝ E)]
      exact (norm_sub_le _ _).trans (add_le_add hi hj)
    have h2 := (hlow _ _ (hc i) (hc j)).trans h1
    funext k
    by_contra hk
    have h3 : t * δ ≤ ‖J.symm (c i - c j)‖ := by
      refine le_trans ?_ (norm_le_pi_norm _ k)
      simp only [c, map_sub, J.symm_apply_apply, Pi.sub_apply, ← mul_sub, Real.norm_eq_abs,
        abs_mul, abs_of_pos ht, abs_of_pos hδ]
      refine le_mul_of_one_le_right (by positivity) ?_
      have hne : ((i k : ℕ) : ℤ) - (j k : ℕ) ≠ 0 := by
        rw [sub_ne_zero]
        exact fun h => hk (Fin.ext (by exact_mod_cast h))
      exact_mod_cast Int.one_le_abs hne
    have h4 := h3.trans (hJs _)
    have h5 : t * δ * a ≤ 4 * M * Λ * δ := by
      nlinarith [mul_le_mul_of_nonneg_left h2 hΛ.le, mul_le_mul_of_nonneg_right h4 ha.le]
    rw [htdef, show 5 * M * Λ / a * δ * a = 5 * M * Λ * δ by field_simp] at h5
    nlinarith [mul_pos (mul_pos (zero_lt_one.trans_le hM1) hΛ) hδ]
  have hsum := measure_iUnion (μ := μ) hsep fun j =>
    (isClosed_adjointBall δ).measurableSet.preimage (measurable_const_mul _)
  simp only [measure_preimage_mul, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at hsum
  have h1 : ((N ^ d : ℕ) : ℝ≥0∞) * μ (adjointBall E δ) ≤ 1 := hsum ▸ prob_le_one
  have hN : η / Λ / (t * δ) ≤ (N : ℝ) := by
    push_cast [N]
    exact (Nat.lt_floor_add_one _).le
  rw [show (((t * Λ / η) ^ d).toNNReal : ℝ≥0∞) = ENNReal.ofReal ((t * Λ / η) ^ d) from rfl,
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  have hNd : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (by positivity) d
  have h2 : μ (adjointBall E δ) ≤ ENNReal.ofReal (((N : ℝ) ^ d)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hNd, ← Nat.cast_pow, ENNReal.ofReal_natCast,
      ← mul_one ((N ^ d : ℕ) : ℝ≥0∞)⁻¹,
      ← ENNReal.mul_le_iff_le_inv (Nat.cast_ne_zero.2 (pow_ne_zero _ (by simp [N])))
        (ENNReal.natCast_ne_top _)]
    exact h1
  refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← inv_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ d
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  calc (1 : ℝ) = t * Λ / η * δ * (η / Λ / (t * δ)) := by field_simp
    _ ≤ t * Λ / η * δ * N := mul_le_mul_of_nonneg_left hN (by positivity)

end Goldman

end

/-
Solutions of the equations of a path of perturbations approximately solve one of them.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ChargeLoss
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.PathEquation
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.SolutionSpace

/-!
# Solutions of nearby equations

The solutions of the equations of a path of perturbations approximately solve the equation at a time
to which their times converge.

## Main results

* `FurtherProofs.PropertyP.isApproximateSolution_of_isSolution`: solutions of nearby equations.
* `FurtherProofs.PropertyP.IsPerturbationPath.isApproximateSolution`: solutions on a path.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {τ : M → ℝ}

/-- Solutions of equations which approach the one of `P`. -/
theorem isApproximateSolution_of_isSolution {κ : Type*} {l : Filter κ}
    {P' : κ → Perturbation (I := I) e q} {A : κ → Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ n, IsSolution he (P' n) (A n)) {C : ℝ≥0}
    (hC : ∀ᶠ n in l, ∫⁻ x, ENNReal.ofReal (energyDensity he (A n) x) ∂frameVolume e ≤ C) {Λ : ℝ}
    (hΛ : ∀ᶠ n in l, ∀ i x, ‖(P' n).toFun (A n) i x‖ ≤ Λ)
    (herr : ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), Tendsto (fun n => eLpNorm
      (selfDualForm (P.toFun (A n) - (P' n).toFun (A n))) p (frameVolume e)) l (𝓝 0)) {R : ℝ}
    (hR : ∀ᶠ n in l, ∀ x, R < τ x → ∀ i, P.toFun (A n) i x = (P' n).toFun (A n) i x) {ε : ℝ}
    (hε : 0 ≤ ε) : IsApproximateSolution he P τ ε l A := by
  have h1 : ∀ n i x, selfDualCurvature he (A n) i x = -(P' n).toFun (A n) i x := fun n i x =>
    eq_neg_of_add_eq_zero_left ((hA n).selfDualCurvature_add i x)
  have h2 : ∀ n, selfDualCurvature he (A n) + P.toFun (A n) =
      P.toFun (A n) - (P' n).toFun (A n) := fun n => by
    funext i x
    rw [Pi.add_apply, Pi.add_apply, h1, neg_add_eq_sub]
    rfl
  refine ⟨fun n => (hA n).isConnection, ⟨C, hC⟩, fun x => ⟨Λ, univ, univ_mem, hΛ.mono
    fun n hn y _ i => ?_⟩, ⟨Λ, fun x _ => ⟨univ, univ_mem, hΛ.mono fun n hn y _ i => ?_,
      fun p hp => ?_⟩⟩, ⟨R, fun t => hR.mono fun n hn x hx _ i => ?_⟩⟩
  · rw [h1, norm_neg]
    exact (hn i y).trans (le_add_of_nonneg_right (by positivity))
  · rw [h1, norm_neg]
    exact hn i y
  · simp only [h2, Measure.restrict_univ]
    exact herr p hp
  · rw [h1, hn x hx, neg_add_cancel]

section Path

variable {κ Λ : Type*} [Fintype κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : Λ → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}

/-- The difference of two perturbations of a path. -/
theorem IsPerturbationPath.sum_norm_sub_le (hP : IsPerturbationPath P Q c)
    {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) (t t' : Λ) (x : M) :
    ∑ i, ‖(P t').toFun A i x - (P t).toFun A i x‖ ≤ (∑ m, |c m t' - c m t|) *
      (⋃ m, (Q m).support).indicator (fun _ => ∑ m, ((Q m).bound : ℝ)) x := by
  have h1 : ∀ i, (P t').toFun A i x - (P t).toFun A i x =
      ∑ m, (c m t' - c m t) • (Q m).toFun A i x := fun i => by
    rw [hP.toFun_eq t t' hA, Pi.add_apply, Pi.add_apply, add_sub_cancel_left]
    simp only [Finset.sum_apply, Pi.smul_apply]
  calc _ ≤ ∑ i, ∑ m, |c m t' - c m t| * ‖(Q m).toFun A i x‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [h1]
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
    _ = ∑ m, |c m t' - c m t| * ∑ i, ‖(Q m).toFun A i x‖ := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        by_cases hx : x ∈ ⋃ m, (Q m).support
        · rw [indicator_of_mem hx]
          exact ((Q m).sum_norm_le hA x).trans (Finset.single_le_sum
            (f := fun m => ((Q m).bound : ℝ)) (fun _ _ => NNReal.coe_nonneg _) (Finset.mem_univ m))
        · rw [indicator_of_notMem hx]
          simp [(Q m).eq_zero _ fun h => hx (mem_iUnion.2 ⟨m, h⟩)]

/-- Far out the perturbation does not change. -/
theorem IsPerturbationPath.toFun_eq_of_lt (hP : IsPerturbationPath P Q c)
    {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) {R : ℝ}
    (hR : ∀ m, (Q m).support ⊆ {x | τ x ≤ R}) (t t' : Λ) {x : M} (hx : R < τ x) (i : Fin 3) :
    (P t').toFun A i x = (P t).toFun A i x := by
  have h1 := hP.sum_norm_sub_le hA t t' x
  rw [indicator_of_notMem fun h => ?_, mul_zero] at h1
  · exact sub_eq_zero.1 (norm_le_zero_iff.1 ((Finset.single_le_sum (f := fun i =>
      ‖(P t').toFun A i x - (P t).toFun A i x‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)).trans h1))
  · obtain ⟨m, hm⟩ := mem_iUnion.1 h
    exact (hR m hm).not_gt hx

/-- The functions of a path are continuous. -/
theorem IsPerturbationPath.tendsto_sum_abs_sub (hP : IsPerturbationPath P Q c) {ν : Type*}
    {l : Filter ν} {s : ν → Λ} {t : Λ} (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun n => ∑ m, |c m (s n) - c m t|) l (𝓝 0) := by
  have h1 : ∀ m, Tendsto (fun n => |c m (s n) - c m t|) l (𝓝 0) := fun m => by
    have h2 := ((((hP.contDiff m).continuous.tendsto t).comp hs).sub_const (c m t)).abs
    rwa [sub_self, abs_zero] at h2
  simpa using tendsto_finsetSum Finset.univ fun m _ => h1 m

/-- The perturbations of a path depend continuously on the time, uniformly in the connection. -/
theorem IsPerturbationPath.tendsto_eLpNorm_sub (hP : IsPerturbationPath P Q c) {ν : Type*}
    {l : Filter ν} {A : ν → Fin 4 → M → ℍ[ℝ]} (hA : ∀ n, IsConnection I q (A n)) {s : ν → Λ} {t : Λ}
    (hs : Tendsto s l (𝓝 t)) (p : ℝ≥0∞) : Tendsto (fun n => eLpNorm
      (selfDualForm ((P t).toFun (A n) - (P (s n)).toFun (A n))) p (frameVolume e)) l (𝓝 0) := by
  set μ := frameVolume e
  set b : ℝ := ∑ m, ((Q m).bound : ℝ)
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  set T := toMeasurable μ (⋃ m, (Q m).support)
  have hT : μ T ≠ ⊤ := by
    rw [measure_toMeasurable]
    exact ((measure_iUnion_fintype_le μ _).trans_lt
      (ENNReal.sum_lt_top.2 fun m _ => (hP.support_ne_top m).lt_top)).ne
  have h1 : ∀ n, eLpNorm (selfDualForm ((P t).toFun (A n) - (P (s n)).toFun (A n))) p μ ≤
      ENNReal.ofReal (∑ m, |c m (s n) - c m t|) * eLpNorm (T.indicator fun _ => b) p μ := by
    intro n
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) p
    have h2 := enorm_selfDualForm_le ((P t).toFun (A n) - (P (s n)).toFun (A n)) x
    simp only [formSize, enorm_eq_nnnorm] at h2
    rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => hb) x)]
    refine le_trans ?_ ((hP.sum_norm_sub_le (hA n) t (s n) x).trans (mul_le_mul_of_nonneg_left
      (indicator_le_indicator_of_subset (subset_toMeasurable μ _) (fun _ => hb) x)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
    simp only [norm_sub_rev ((P (s n)).toFun (A n) _ x)]
    exact_mod_cast h2
  have h2 := ENNReal.Tendsto.mul_const (b := eLpNorm (T.indicator fun _ => b) p μ)
    (ENNReal.tendsto_ofReal (hP.tendsto_sum_abs_sub hs))
    (.inr (memLp_indicator_const p (measurableSet_toMeasurable _ _) b (.inr hT)).2.ne)
  rw [ENNReal.ofReal_zero, zero_mul] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) h1

/-- Solutions of the equations of a path, for convergent times. -/
theorem IsPerturbationPath.isApproximateSolution (hP : IsPerturbationPath P Q c) {ν : Type*}
    {l : Filter ν} {A : ν → Fin 4 → M → ℍ[ℝ]} {s : ν → Λ} {t : Λ} (hs : Tendsto s l (𝓝 t))
    (hA : ∀ n, IsSolution he (P (s n)) (A n)) {a : ℝ} (ha : ∀ n, charge he (A n) ≤ a)
    (hPt : frameVolume e (P t).support ≠ ⊤) {R : ℝ} (hR : ∀ m, (Q m).support ⊆ {x | τ x ≤ R})
    {ε : ℝ} (hε : 0 ≤ ε) : IsApproximateSolution he (P t) τ ε l A := by
  set μ := frameVolume e
  set b : ℝ := ∑ m, ((Q m).bound : ℝ)
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  set U := toMeasurable μ ((⋃ m, (Q m).support) ∪ (P t).support)
  have hUm : MeasurableSet U := measurableSet_toMeasurable _ _
  have hU : μ U ≠ ⊤ := by
    rw [measure_toMeasurable]
    exact (measure_union_lt_top ((measure_iUnion_fintype_le μ _).trans_lt
      (ENNReal.sum_lt_top.2 fun m _ => (hP.support_ne_top m).lt_top)) hPt.lt_top).ne
  have hval : ∀ n x, ∑ m, |c m (s n) - c m t| ≤ 1 → ∑ i, ‖(P (s n)).toFun (A n) i x‖ ≤
      U.indicator (fun _ => b + (P t).bound) x := fun n x hn => by
    have h1 : ∑ i, ‖(P (s n)).toFun (A n) i x‖ ≤
        ∑ i, ‖(P (s n)).toFun (A n) i x - (P t).toFun (A n) i x‖ +
          ∑ i, ‖(P t).toFun (A n) i x‖ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      simpa using norm_add_le ((P (s n)).toFun (A n) i x - (P t).toFun (A n) i x)
        ((P t).toFun (A n) i x)
    refine (h1.trans (add_le_add_left (hP.sum_norm_sub_le (hA n).isConnection t (s n) x)
      _)).trans ?_
    by_cases hx : x ∈ (⋃ m, (Q m).support) ∪ (P t).support
    · rw [indicator_of_mem (subset_toMeasurable μ _ hx)]
      exact add_le_add ((mul_le_of_le_one_left (indicator_nonneg (fun _ _ => hb) x) hn).trans
        (indicator_le_self' (fun _ _ => hb) x)) ((P t).sum_norm_le (hA n).isConnection x)
    · rw [indicator_of_notMem fun h => hx (.inl h)]
      refine le_of_eq_of_le ?_ (indicator_nonneg (fun _ _ => by positivity) x)
      simp [(P t).eq_zero _ fun h => hx (.inr h)]
  have hD1 : ∀ᶠ n in l, ∑ m, |c m (s n) - c m t| ≤ 1 :=
    (hP.tendsto_sum_abs_sub hs).eventually (ge_mem_nhds zero_lt_one)
  refine isApproximateSolution_of_isSolution hA (C := (4 * Real.pi ^ 2 * a +
    (b + (P t).bound) ^ 2 * (μ U).toReal).toNNReal) (hD1.mono fun n hn => ?_)
      (Λ := b + (P t).bound) (hD1.mono fun n hn i x => ?_)
      (fun p _ => hP.tendsto_eLpNorm_sub (fun n => (hA n).isConnection) hs p) (R := R)
      (Eventually.of_forall fun n x hx i =>
        hP.toFun_eq_of_lt (hA n).isConnection hR (s n) t hx i) hε
  · have h1 := (hA n).integral_energyDensity
    have h2 : ∫ x, ∑ i, ‖(P (s n)).toFun (A n) i x‖ ^ 2 ∂μ ≤ (b + (P t).bound) ^ 2 *
        (μ U).toReal := by
      have h3 : Integrable (U.indicator fun _ => (b + (P t).bound) ^ 2) μ :=
        (integrable_indicator_iff hUm).2 (integrableOn_const hU)
      refine (integral_mono_of_nonneg (ae_of_all _ fun x => Finset.sum_nonneg fun _ _ =>
        sq_nonneg _) h3 (ae_of_all _ fun x => ?_)).trans_eq ?_
      · refine (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _).trans ?_
        refine (pow_le_pow_left₀ (by positivity) (hval n x hn) 2).trans_eq ?_
        by_cases hx : x ∈ U <;> simp [hx]
      · rw [integral_indicator_const _ hUm, smul_eq_mul, mul_comm]
        rfl
    rw [← ofReal_integral_eq_lintegral_ofReal (hA n).integrable
      (ae_of_all _ (energyDensity_nonneg he _))]
    refine ENNReal.ofReal_le_ofReal (h1.trans_le (add_le_add ?_ h2))
    exact mul_le_mul_of_nonneg_left (ha n) (by positivity)
  · exact (Finset.single_le_sum (f := fun i => ‖(P (s n)).toFun (A n) i x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans ((hval n x hn).trans
        (indicator_le_self' (fun _ _ => by positivity) x))

end Path

end FurtherProofs.PropertyP

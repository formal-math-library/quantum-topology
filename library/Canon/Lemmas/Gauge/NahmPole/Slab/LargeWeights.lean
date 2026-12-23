/-
The linearised equations on `T³ × [0, 1]` in large weights.
-/
import Canon.Lemmas.Analysis.NahmPole.TwoScales
import Canon.Lemmas.Gauge.NahmPole.Slab.Functional
import Canon.Lemmas.Gauge.NahmPole.WeakerWeight
import Canon.Lemmas.Gauge.NahmPole.WeightInclusion
import Canon.Lemmas.FurtherNotions.NahmPole.CoreDomain

/-!
# Large weights

The linearised equations at the solution on the slab are not Fredholm on `y^λ H¹₀` for `λ > 3/2`, if
they are for `λ = 1`: there are too many functionals.

## Main results

* `KapustinWitten.NahmSlab.not_isFredholm`: this statement.
-/

open Set Filter MeasureTheory Real FurtherTheory.IntervalProduct Polynomial
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.NahmSlab

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸]
  {G : Submonoid 𝔸} {𝒰 : Atlas (bundle G) orientation} {s : ℝ} {t : Fin 3 → 𝔸}
  {F : Fields (bundle G)}

omit [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸] in
/-- A value of the equations on which the covector is one. -/
theorem exists_covector_eq_one {τ : 𝔸 →L[ℝ] ℝ} (ht : t 1 ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hτ : τ (t 1 * t 1) ≠ 0) : ∃ w ∈ equationValues G, covector τ t w = 1 := by
  set r := (τ (t 1 * t 1))⁻¹
  refine ⟨(fun μ ν =>
      if μ = 2 ∧ ν = 0 then r • t 1 else if μ = 0 ∧ ν = 2 then -r • t 1 else 0, 0, 0),
    ⟨fun μ ν => ⟨?_, ?_⟩, zero_mem _, zero_mem _⟩, ?_⟩
  · fin_cases μ <;> fin_cases ν <;> simp
  · dsimp only
    split_ifs
    exacts [Submodule.smul_mem _ _ ht, Submodule.smul_mem _ _ ht, zero_mem _]
  · simp [covector, pairing, r, hτ]

/-- **In large weights the linearised equations are not Fredholm.** -/
theorem not_isFredholm (h𝒰 : ∀ c, ∃ σ, IsFlatChart σ (𝒰.chart c))
    (hF : ∀ c, ∀ z ∈ 𝒰.region c, F.connectionIn (𝒰.chart c) (𝒰.triv c) z = connection t (z 3) ∧
      F.higgsIn (𝒰.chart c) (𝒰.triv c) z = pole t (z 3))
    (ht : t 1 ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) (h01 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h12 : t 1 * t 2 - t 2 * t 1 = t 0) (h20 : t 2 * t 0 - t 0 * t 2 = t 1)
    {τ : 𝔸 →L[ℝ] ℝ} (hτ : ∀ X Y, τ (X * Y) = τ (Y * X)) (hτ1 : τ (t 1 * t 1) ≠ 0) (hs : 3 / 2 < s)
    {T : EdgeSobolev 𝒰 s →L[ℝ] EdgeLebesgue 𝒰 (s - 1)} (hT : IsLinearisationOn flatMetric F T)
    {T₁ : EdgeSobolev 𝒰 1 →L[ℝ] EdgeLebesgue 𝒰 (1 - 1)} (hT₁ : IsLinearisationOn flatMetric F T₁)
    (hF₁ : T₁.IsFredholm) {c : Fin 𝒰.size} {x : Slab} (hx : x ∈ 𝒰.core c)
    (hb : x ∈ (𝓡∂ 4).boundary Slab) : ¬ T.IsFredholm := fun hT' => by
  obtain ⟨ι, κ, hκT, hι, hκ⟩ := IsLinearisationOn.exists_inclusion (by linarith) hT hT₁
  obtain ⟨w, hw, hw1⟩ := exists_covector_eq_one (G := G) ht hτ1
  -- a cut-off near a boundary point of a chart
  obtain ⟨U, hU, hUeq⟩ := FurtherNotions.NahmPole.exists_isOpen_coreDomain 𝒰 c
  obtain ⟨σ, hσ⟩ := h𝒰 c
  have hxs := 𝒰.mem_source_of_mem_core hx
  set z₀ := coords (𝒰.chart c) x
  have h0 : z₀ 3 = 0 := FurtherTheory.NahmPole.coords_normal_eq_zero hσ.mem hxs hb
  have hz₀ : z₀ ∈ U := (hUeq.le ⟨coords_mem_domain hxs, by rwa [mem_preimage, param_coords hxs]⟩).1
  obtain ⟨χ, hχ, hχc, hχs, -, V, hV, hzV, hχ1⟩ := DiracSystem.exists_cutoff
    (isCompact_singleton (x := z₀)) (hU.inter (isOpen_lt (continuous_apply (3 : Fin 4))
      (continuous_const (y := (1 / 4 : ℝ))))) (singleton_subset_iff.2 ⟨hz₀, by
        rw [mem_ofPred_eq, h0]; norm_num⟩)
  -- the functionals
  let ψ : ℝ[X] → Coord → ℝ := fun p z => χ z * p.eval (z 0)
  have hψ : ∀ p, ContDiff ℝ ∞ (ψ p) := fun p => hχ.mul (by
    simpa [Function.comp_def] using
      (p.contDiff_aeval (𝕜 := ℝ) ∞).comp (contDiff_apply ℝ ℝ (0 : Fin 4)))
  have hψs : ∀ p, tsupport (ψ p) ⊆ tsupport χ := fun p => tsupport_mul_subset_left
  have hψ𝒰 : ∀ p, tsupport (ψ p) ∩ {z | 0 < z 3} ⊆ 𝒰.region c := fun p z hz =>
    ⟨hUeq.ge ⟨(hχs (hψs p hz.1)).1, (show 0 < z 3 from hz.2).le⟩, hz.2⟩
  let N : ℝ[X] →ₗ[ℝ] Coord → Target 𝔸 →L[ℝ] ℝ :=
    { toFun p z := (ψ p z * z 3 ^ (s - 2)) • covector τ t
      map_add' p q := by
        funext z
        simp [ψ, mul_add, add_mul, add_smul]
      map_smul' r p := by
        funext z
        simp only [ψ, eval_smul, smul_eq_mul, RingHom.id_apply, Pi.smul_apply, smul_smul]
        congr 1
        ring }
  have hN : ∀ p, MemLp (N p) 2 (volume.restrict (𝒰.region c)) := fun p => by
    have e : N p = fun z => (z 3 ^ (s - 2) • ψ p z) • covector τ t := funext fun z => by
      rw [smul_eq_mul, mul_comm]
      rfl
    rw [e]
    exact (ContinuousLinearMap.toSpanSingleton ℝ (covector τ t)).comp_memLp'
      (BoundaryPower.memLp_rpow_smul (hψ p).continuous hχc.mul_right
        (𝒰.isOpen_region c).measurableSet (fun z hz => hz.2) (by linarith))
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_eq_integral_apply N hN
  let R : (edgeLebesgueSubmodule 𝒰 (s - 1)) →L[ℝ] Lp (Target 𝔸) 2 (volume.restrict (𝒰.region c)) :=
    ContinuousLinearMap.proj c ∘L (edgeLebesgueSubmodule 𝒰 (s - 1)).subtypeL
  let η : ℝ[X] →ₗ[ℝ] EdgeLebesgue 𝒰 (s - 1) →L[ℝ] ℝ :=
    { toFun p := Φ p ∘L R
      map_add' p q := ContinuousLinearMap.ext fun f =>
        DFunLike.congr_fun (map_add Φ p q) (R f)
      map_smul' r p := ContinuousLinearMap.ext fun f =>
        DFunLike.congr_fun (map_smul Φ r p) (R f) }
  have hη : ∀ p f, η p f = ∫ z in 𝒰.region c, ψ p z * z 3 ^ (s - 2) * covector τ t (f.rep c z) :=
    fun p f => hΦ p (R f)
  obtain ⟨p, hp, C, hC⟩ := exists_abs_le_of_isFredholm Polynomial.not_finite hT' hF₁ hκT η
    fun p => by
      simp only [hη]
      exact exists_functional h𝒰 hF h01 h12 h20 hs hT hι (hψ p) hχc.mul_right (hψ𝒰 p)
        (fun z hz => le_of_lt (hχs (hψs p hz)).2) hτ
  have hm := EdgeLebesgue.memLp_div_of_abs_le hκ (hψ p).continuous hχc.mul_right hw hw1
    fun f => hη p f ▸ hC f
  -- one of them is not zero at a boundary point
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV z₀ (hzV rfl)
  obtain ⟨a, ha, hpa⟩ : ∃ a, |a - z₀ 0| < r ∧ p.eval a ≠ 0 := by
    by_contra! h
    exact hp (p.eq_zero_of_infinite_isRoot ((Ioo_infinite
      (show z₀ 0 - r < z₀ 0 + r by linarith)).mono fun a ha =>
        h a (abs_lt.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩)))
  set z₁ := Function.update z₀ 0 a with hz₁
  have hz₁V : z₁ ∈ V := hball (by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro μ
    rcases eq_or_ne μ 0 with rfl | hμ
    · simpa [hz₁, Real.dist_eq] using ha
    · simpa [hz₁, hμ] using hr)
  have hψ1 : 0 < |ψ p z₁| := abs_pos.2 (mul_ne_zero (by rw [hχ1 z₁ hz₁V]; exact one_ne_zero)
    (by simpa [hz₁] using hpa))
  have hO : {z | |ψ p z₁| / 2 < |ψ p z|} ∈ 𝓝 z₁ :=
    (isOpen_lt continuous_const (hψ p).continuous.abs).mem_nhds (half_lt_self hψ1)
  have hS : {z | |ψ p z₁| / 2 < |ψ p z|} ∩ {z | 0 < z 3} ⊆ 𝒰.region c := fun z hz =>
    hψ𝒰 p ⟨subset_tsupport _ (abs_pos.1 ((half_pos hψ1).trans hz.1)), hz.2⟩
  have := BoundaryPower.neg_half_lt_of_memLp (x₀ := z₁) (by simp [hz₁, h0]) hO subset_rfl (p := -1)
    ((hm.mono_measure (Measure.restrict_mono hS le_rfl)).of_le_mul (c := 2 / |ψ p z₁|)
      ((measurable_pi_apply 3).pow_const _).aestronglyMeasurable ?_)
  · norm_num at this
  · filter_upwards [ae_restrict_mem ((isOpen_lt continuous_const (hψ p).continuous.abs).inter
      (isOpen_lt continuous_const (continuous_apply (3 : Fin 4)))).measurableSet] with z hz
    have h3 : 0 < z 3 := hz.2
    have h4 : |ψ p z₁| / 2 < |ψ p z| := hz.1
    rw [rpow_neg_one, norm_inv, norm_div, norm_of_nonneg h3.le, Real.norm_eq_abs,
      div_mul_div_comm, ← one_div, div_le_div_iff₀ h3 (by positivity)]
    nlinarith

end KapustinWitten.NahmSlab

end

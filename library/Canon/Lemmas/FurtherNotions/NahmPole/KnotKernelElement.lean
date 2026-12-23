/-
Solutions of the linearised equations with two weights along a link.
-/
import Canon.Lemmas.Gauge.NahmPole.Overlap
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.LogWeight
import Canon.FurtherNotions.NahmPole.KnotKernelElement

/-!
# The spaces `R^μ s^ν L²` along a link

The normal coordinate `y` of a chart is at most a multiple of the distance `R` to the link.  So with
`s = y / R` the space `R^μ s^ν L²` lies in `y^λ L²` for every `λ` that is at most `μ` and `ν`, and
the solutions of the linearised equations in it are those in `y^λ L²` whose quotient by `R^μ s^ν`
is square integrable.

## Main results

* `KapustinWitten.IsKnotDistance.exists_normal_le`: the bound `y ≤ C R`.
* `FurtherNotions.NahmPole.isKnotKernelElement_iff_isKernelElement`: the solutions in `R^μ s^ν L²`.
-/

open Set MeasureTheory Filter KapustinWitten
open scoped Manifold ContDiff Bundle Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W} {𝒰 : Atlas P o}
  {k : ℕ} {K : Fin k → Set W} {ρ : W → ℝ}

/-- **The normal coordinate is `O(R)`**: on every chart of an atlas it is at most a multiple of the
distance to the link. -/
theorem KapustinWitten.IsKnotDistance.exists_normal_le (hρ : IsKnotDistance K ρ)
    (c : Fin 𝒰.size) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ 𝒰.region c, z 3 ≤ C * ρ (param (𝒰.chart c) z) := by
  have hφ := (𝒰.isOrientedChart c).1
  by_contra! hne
  choose z hz hlt using fun n : ℕ => hne n n.cast_nonneg
  -- the points accumulate at a point of the chart
  have hK : IsCompact (coords (𝒰.chart c) '' closure (𝒰.core c)) :=
    (𝒰.isCompact_closure_core c).image_of_continuousOn
      ((contMDiffOn_coords hφ).continuousOn.mono (𝒰.closure_core_subset c))
  obtain ⟨_, ⟨x, hx, rfl⟩, f, hf, hlim⟩ := hK.tendsto_subseq (x := z) fun n =>
    ⟨_, subset_closure (hz n).1.2, coords_param (hz n).1.1⟩
  have hxd := coords_mem_domain (𝒰.closure_core_subset c hx)
  have hw : Tendsto (z ∘ f) atTop (𝓝[domain (𝒰.chart c)] coords (𝒰.chart c) x) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => (hz (f n)).1.1⟩
  have hρz : Tendsto (fun n => ρ (param (𝒰.chart c) (z (f n)))) atTop
      (𝓝 (ρ (param (𝒰.chart c) (coords (𝒰.chart c) x)))) :=
    (hρ.1.tendsto _).comp (((contMDiffOn_param hφ).continuousOn _ hxd).tendsto.comp hw)
  have hz3 : Tendsto (fun n => z (f n) 3) atTop (𝓝 (coords (𝒰.chart c) x 3)) :=
    ((continuous_apply 3).tendsto _).comp hlim
  -- which lies on the link
  have h0 : ρ (param (𝒰.chart c) (coords (𝒰.chart c) x)) = 0 := by
    by_contra h
    refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono (fun n => (hlt (f n)).le)
      ((tendsto_natCast_atTop_atTop.comp hf.tendsto_atTop).atTop_mul_pos
        ((hρ.2.1 _).lt_of_ne' h) hρz)) _ hz3
  obtain ⟨B, -, hB⟩ := exists_le_knotDistance hρ hφ hxd h0 (h := fun z => z 3)
    (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn fun v hv hv0 => by
      by_contra h
      exact (hρ.pos_of_mem_domain hφ hv ((nonneg_of_mem_domain hv).lt_of_ne' h)).ne' hv0
  obtain ⟨n, hn, hBn⟩ := ((hw.eventually hB).and
    ((tendsto_natCast_atTop_atTop.comp hf.tendsto_atTop).eventually_ge_atTop B)).exists
  exact absurd (hlt (f n)) (not_lt.2 ((le_abs_self _).trans
    (hn.trans (mul_le_mul_of_nonneg_right hBn (hρ.2.1 _)))))

namespace FurtherNotions.NahmPole

variable [CompleteSpace 𝔸]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)} {F : Fields P}
  {mu nu lam : ℝ} {ψ : Fin 𝒰.size → Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}

/-- **The solutions in `R^μ s^ν L²`**, `s = y / R`: for every `λ` that is at most `μ` and `ν` they
are the solutions in `y^λ L²` whose quotient by `R^μ s^ν` is square integrable. -/
theorem isKnotKernelElement_iff_isKernelElement (hρ : IsKnotDistance K ρ) (hmu : lam ≤ mu)
    (hnu : lam ≤ nu) : IsKnotKernelElement g F 𝒰 hρ mu nu ψ ↔ IsKernelElement g F 𝒰 lam ψ ∧
      ∀ c, MemLp (fun z => (ρ (param (𝒰.chart c) z) ^ mu *
        (z 3 / ρ (param (𝒰.chart c) z)) ^ nu)⁻¹ • ψ c z) 2 (volume.restrict (𝒰.region c)) := by
  have hpos : ∀ c, ∀ z ∈ 𝒰.region c, 0 < ρ (param (𝒰.chart c) z) := fun c z hz =>
    hρ.pos_of_mem_interior ((param_mem_interior_iff (𝒰.isOrientedChart c).1 hz.1.1).2 hz.2)
  have hm : ∀ c, MeasurableSet (𝒰.region c) := fun c => (𝒰.isOpen_region c).measurableSet
  -- the weight of the definition is the quotient by `R^μ s^ν`
  have hweight : ∀ c, MemLp (fun z => 𝒰.radialPower ρ (nu - mu) c z • z 3 ^ (-nu) • ψ c z) 2
      (volume.restrict (𝒰.region c)) ↔ MemLp (fun z => (ρ (param (𝒰.chart c) z) ^ mu *
        (z 3 / ρ (param (𝒰.chart c) z)) ^ nu)⁻¹ • ψ c z) 2 (volume.restrict (𝒰.region c)) := by
    refine fun c => memLp_congr_ae ?_
    filter_upwards [ae_restrict_mem (hm c)] with z hz
    have hr := hpos c z hz
    have hy : 0 < z 3 := hz.2
    simp only [Atlas.radialPower, smul_smul]
    rw [Real.div_rpow hy.le hr.le, Real.rpow_sub hr, Real.rpow_neg hy.le, mul_inv, inv_div]
    congr 1
    ring
  refine ⟨fun ⟨⟨_, h⟩, h'⟩ => ⟨⟨fun c => ?_, h.2, h.3, h.4⟩, fun c => (hweight c).1 (h' c)⟩,
    fun ⟨h, h'⟩ => ⟨⟨lam, h⟩, fun c => (hweight c).2 (h' c)⟩⟩
  -- `R^μ s^ν L²` lies in `y^λ L²`
  obtain ⟨C, hC, hle⟩ := hρ.exists_normal_le c
  obtain ⟨D, hD⟩ := (𝒰.isCompact_closure_core c).exists_bound_of_continuousOn hρ.1.continuousOn
  have hcont : ContinuousOn (fun z => z 3 ^ (nu - lam) * ρ (param (𝒰.chart c) z) ^ (mu - nu))
      (𝒰.region c) :=
    ((continuous_apply 3).continuousOn.rpow_const fun z hz => .inl (ne_of_gt hz.2)).mul
      ((hρ.1.comp_continuousOn ((contMDiffOn_param (𝒰.isOrientedChart c).1).continuousOn.mono
        fun z hz => hz.1.1)).rpow_const fun z hz => .inl (hpos c z hz).ne')
  refine (memLp_congr_ae ?_).1 (((h' c).norm.const_mul (C ^ (nu - lam) * D ^ (mu - lam))).mono
    ((hcont.aestronglyMeasurable (hm c)).smul (h' c).1) ?_) <;>
    filter_upwards [ae_restrict_mem (hm c)] with z hz
  · have hr := hpos c z hz
    have hy : 0 < z 3 := hz.2
    rw [Pi.smul_apply', Atlas.radialPower, smul_smul, smul_smul]
    congr 1
    rw [mul_assoc (_ ^ _), ← Real.rpow_add hr, sub_add_sub_cancel, sub_self, Real.rpow_zero,
      mul_one, ← Real.rpow_add hy]
    congr 1
    ring
  · have hr := hpos c z hz
    have hy : 0 ≤ z 3 := le_of_lt hz.2
    have hRD := (le_abs_self _).trans (hD _ (subset_closure hz.1.2))
    have hb : z 3 ^ (nu - lam) * ρ (param (𝒰.chart c) z) ^ (mu - nu) ≤
        C ^ (nu - lam) * D ^ (mu - lam) := by
      calc _ ≤ (C * ρ (param (𝒰.chart c) z)) ^ (nu - lam) * ρ (param (𝒰.chart c) z) ^ (mu - nu) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy (hle z hz) (sub_nonneg.2 hnu))
              (Real.rpow_nonneg hr.le _)
        _ = C ^ (nu - lam) * ρ (param (𝒰.chart c) z) ^ (mu - lam) := by
            rw [Real.mul_rpow hC hr.le, mul_assoc, ← Real.rpow_add hr, sub_add_sub_cancel']
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hRD (sub_nonneg.2 hmu))
            (Real.rpow_nonneg hC _)
    have h0 : 0 ≤ z 3 ^ (nu - lam) * ρ (param (𝒰.chart c) z) ^ (mu - nu) :=
      mul_nonneg (Real.rpow_nonneg hy _) (Real.rpow_nonneg hr.le _)
    rw [Pi.smul_apply', norm_smul, Real.norm_of_nonneg h0, norm_mul, norm_norm,
      Real.norm_of_nonneg (h0.trans hb)]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

end FurtherNotions.NahmPole

end

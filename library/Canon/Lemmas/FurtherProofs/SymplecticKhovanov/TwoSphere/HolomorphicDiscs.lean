/-
Holomorphic discs between the two spheres in a manifold that is embedded onto the fibre.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Charts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.HolomorphicVariation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.AmbientMaps
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Velocity
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.TwoSphere.Kernel

/-!
# Discs in a manifold over the fibre

Let a manifold be embedded onto the fibre over two points, as a complex manifold.  Its holomorphic
discs between the spheres over the two half circles are the discs of the fibre, and the solutions of
the linearised equation along them are fields of the fibre.

## Main results

* `SeidelSmith.isLensDisc_comp`: the discs of the manifold are discs of the fibre.
* `SeidelSmith.exists_isDiscBetween_of_isLensDisc`: all discs of the fibre come from the manifold.
* `SeidelSmith.not_linearIndependent_of_operator_eq_zero`: the linearised equation.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov FloerAnalysis Function HeegaardFloer Metric Set
open SymplecticKhovanov
open scoped ContDiff Manifold

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- A Kähler embedding is holomorphic for multiplication by `i`. -/
theorem isHolomorphicForOn_complexStructurePath {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : M → E} (hι : IsKahlerEmbedding (d := d) ι) :
    IsHolomorphicForOn (complexStructurePath (d := d) M) ι univ := fun p _ =>
  ⟨differentialAt ι p, ((hι.1.contMDiff p).mdifferentiableAt (by simp)).hasMFDerivAt,
    fun _ _ v => hι.2.2 p v⟩

variable {ι : M → Slice 1} (hι : IsKahlerEmbedding (d := d) ι)
  (hr : range ι = fibre 1 fun k => (symmetricPoints 1 k : ℂ)) {x y : M}
  {u : C(closedBall (0 : ℂ) 1, M)}
include hι hr

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- **The discs of the manifold** are discs of the fibre. -/
theorem isLensDisc_comp (hu : IsDiscBetween (ι ⁻¹' (lens (-1) '' hermitianSphere))
    (ι ⁻¹' (lens 1 '' hermitianSphere)) (complexStructurePath (d := d) M) x y u) :
    IsLensDisc (ι ∘ diskExtension u) := by
  have h1 : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), (ι ∘ diskExtension u) z = ι (u ⟨z, hz⟩) :=
    fun z hz => congrArg ι (diskExtension_apply u ⟨z, hz⟩)
  refine ⟨⟨fun z hz => ((isHolomorphicForOn_complexStructurePath hι).differentiableAt_comp
    hu.isHolomorphicDisk hz trivial).differentiableWithinAt, ?_⟩, fun z hz => hr ▸ mem_range_self _,
    fun z hz h0 => ?_, fun z hz h0 => ?_⟩
  · rw [closure_ball _ one_ne_zero]
    exact hι.1.contMDiff.continuous.comp_continuousOn (continuousOn_diskExtension u)
  · rw [h1 z (by simp [hz])]
    exact hu.isWhitneyDisk.2.2.1 _ hz h0
  · rw [h1 z (by simp [hz])]
    exact hu.isWhitneyDisk.2.2.2 _ hz h0

/-- **All discs of the fibre** come from the manifold. -/
theorem exists_isDiscBetween_of_isLensDisc {f : ℂ → Slice 1} (hf : IsLensDisc f)
    (hx : ι x = f (-Complex.I)) (hy : ι y = f Complex.I) :
    ∃ u : C(closedBall (0 : ℂ) 1, M), IsDiscBetween (ι ⁻¹' (lens (-1) '' hermitianSphere))
      (ι ⁻¹' (lens 1 '' hermitianSphere)) (complexStructurePath (d := d) M) x y u ∧
        ∀ z : closedBall (0 : ℂ) 1, ι (u z) = f z := by
  have hinj := hι.1.isEmbedding.injective
  have h1 : ∀ z : closedBall (0 : ℂ) 1, ∃ p, ι p = f z := fun z => by
    have := hf.mem_fibre z z.2
    rwa [← hr] at this
  choose u hu using h1
  have hfc := hf.diffContOnCl.2
  rw [closure_ball _ one_ne_zero] at hfc
  have huc : Continuous u := by
    rw [hι.1.isEmbedding.continuous_iff,
      show ι ∘ u = fun z : closedBall (0 : ℂ) 1 => f z from funext hu]
    exact hfc.domRestrict
  have he : ∀ z ∈ ball (0 : ℂ) 1, ι ∘ diskExtension ⟨u, huc⟩ =ᶠ[nhds z] f := fun z hz => by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have h2 := diskExtension_apply ⟨u, huc⟩ ⟨w, ball_subset_closedBall hw⟩
    exact (congrArg ι h2).trans (hu _)
  have hfs : ∀ z ∈ ball (0 : ℂ) 1, ContDiffAt ℂ ∞ f z := fun z hz =>
    (hf.diffContOnCl.1.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)
  have hus : ∀ z ∈ ball (0 : ℂ) 1,
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension ⟨u, huc⟩) z := fun z hz => by
    refine (ContMDiffAt.iff_comp_isImmersionAt (hι.1.isImmersion.isImmersionAt _)).2 ⟨?_, ?_⟩
    · exact (continuousOn_diskExtension _).continuousAt
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
    · exact ((hfs z hz).restrict_scalars ℝ).contMDiffAt.congr_of_eventuallyEq (he z hz)
  refine ⟨⟨u, huc⟩, ⟨?_, ?_, ⟨fun z hz => ?_, fun z hz => ?_, fun z hz h0 => ?_, fun z hz h0 => ?_⟩,
    fun z hz => (hus z hz).contMDiffWithinAt, fun z hz => ?_⟩, hu⟩
  · exact ⟨mem_preimage.2 (hx ▸ hf.mem_right _ (by simp) (by simp)),
      mem_preimage.2 (hx ▸ hf.mem_left _ (by simp) (by simp))⟩
  · exact ⟨mem_preimage.2 (hy ▸ hf.mem_right _ (by simp) (by simp)),
      mem_preimage.2 (hy ▸ hf.mem_left _ (by simp) (by simp))⟩
  · exact hinj ((hu z).trans (hz ▸ hx.symm))
  · exact hinj ((hu z).trans (hz ▸ hy.symm))
  · exact mem_preimage.2 ((hu z).symm ▸ hf.mem_right z hz h0)
  · exact mem_preimage.2 ((hu z).symm ▸ hf.mem_left z hz h0)
  · set v := diskExtension ⟨u, huc⟩ with hv
    let D : ℂ →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) v z
    have hd : DifferentiableAt ℂ f z := (hfs z hz).differentiableAt (by simp)
    have h3 : ∀ w, differentialAt ι (v z) (D w) = fderiv ℂ f z w := fun w => by
      have h4 := mfderiv_comp z ((hι.1.contMDiff (v z)).mdifferentiableAt (by simp))
        ((hus z hz).mdifferentiableAt (by simp))
      rw [(he z hz).mfderiv_eq, mfderiv_eq_fderiv, hd.fderiv_restrictScalars ℝ] at h4
      exact (DFunLike.congr_fun h4 w).symm
    refine injective_mfderiv_of_isKahlerEmbedding hι _ ?_
    have h4 : differentialAt ι (v z) (D Complex.I) = differentialAt ι (v z) (Complex.I • D 1) := by
      rw [hι.2.2, h3, h3, ← map_smul, smul_eq_mul, mul_one]
    exact h4

variable {r : StripRep d M} {φ : WhitneyClass (ι ⁻¹' (lens (-1) '' hermitianSphere))
  (ι ⁻¹' (lens 1 '' hermitianSphere)) x y} {ξ : ℝ × ℝ → Fin d → ℂ}

/-- **Solutions of the linearised equation** are fields of the fibre. -/
theorem isLensField_variation
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) M))
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) M) u) (hφ : r.IsOver φ)
    (hm : ∀ q ∈ strip, r.map q = diskExtension u (stripPoint q))
    (hl : r.IsLinearization (complexStructurePath (d := d) M)) (hξ : ξ ∈ stripSections d)
    (hk : r.operator (complexStructurePath (d := d) M) ξ = 0) :
    IsLensField (ι ∘ diskExtension u) fun z => variation ι r ξ (z.re, z.im) := by
  have hcl : closure (Complex.re ⁻¹' Ioo (0 : ℝ) 1) = Complex.re ⁻¹' Icc 0 1 := by
    rw [Complex.closure_preimage_re, closure_Ioo zero_ne_one]
  have hιs : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Slice 1) ∞ ι univ := hι.1.contMDiff.contMDiffOn
  have hc : ContinuousOn (variation ι r ξ) strip := fun q hq =>
    continuousWithinAt_variation hφ isOpen_univ hιs hξ.1 hq trivial
  have hz : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 →
      ι (r.map (z.re, z.im)) = (ι ∘ diskExtension u) (stripMap z) := fun z hz => by
    rw [hm _ ⟨hz, trivial⟩, Orientation.stripPoint_eq_stripMap, Complex.re_add_im, comp_apply]
  refine ⟨⟨fun z hz => (differentiableAt_variation hJ hu hφ hm hl isOpen_univ hιs
    (isHolomorphicForOn_complexStructurePath hι) hξ hk hz trivial).differentiableWithinAt, ?_⟩,
    fun z h => ?_, fun z h => ?_, fun z h => ?_, ?_⟩
  · rw [hcl]
    exact hc.comp (f := fun z : ℂ => (z.re, z.im)) (by fun_prop) fun z hz => ⟨hz, trivial⟩
  · rw [← hz z h, ← hr]
    exact differentialAt_mem_tangent_range hι _ _
  · rw [← hz z (by simp [h])]
    refine differentialAt_mem_tangent hι ?_
    rw [h, ← (hφ.2.2.2.2.1 z.im).1]
    exact mem_image_of_mem _ (hξ.2 _).2
  · rw [← hz z (by simp [h])]
    refine differentialAt_mem_tangent hι ?_
    rw [h, ← (hφ.2.2.2.2.1 z.im).2]
    exact mem_image_of_mem _ (hξ.2 _).1
  · obtain ⟨C₀, R₀, h₀⟩ := exists_norm_variation_le isOpen_univ hιs hφ.2.2.2.2.2.1 (mem_univ x)
    obtain ⟨C₁, R₁, h₁⟩ := exists_norm_variation_le isOpen_univ hιs hφ.2.2.2.2.2.2 (mem_univ y)
    obtain ⟨δ, hδ, C, hC⟩ := hξ.1.2.2 0
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hc.mono (prod_mono_right (subset_univ (Icc (-R₀) R₁))))
    simp only [norm_iteratedFDerivWithin_zero] at hC
    have hend : ∀ C' q, q ∈ strip → ‖variation ι r ξ q‖ ≤ C' * ‖ξ q‖ →
        ‖variation ι r ξ q‖ ≤ |C'| * |C| * Real.exp (-δ * |q.2|) := fun C' q hq h => by
      refine h.trans ((mul_le_mul_of_nonneg_right (le_abs_self C') (norm_nonneg _)).trans ?_)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hC q hq).trans ?_) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    refine ⟨|C₀| * |C| + |C₁| * |C| + |B| * Real.exp (δ * (|R₀| + |R₁|)), δ, hδ, fun z hz => ?_⟩
    have hq : (z.re, z.im) ∈ strip := ⟨Ioo_subset_Icc_self hz, trivial⟩
    have hpos := Real.exp_pos (-δ * |z.im|)
    rw [add_mul, add_mul]
    have p₀ : 0 ≤ |C₀| * |C| * Real.exp (-δ * |z.im|) := by positivity
    have p₁ : 0 ≤ |C₁| * |C| * Real.exp (-δ * |z.im|) := by positivity
    have p₂ : 0 ≤ |B| * Real.exp (δ * (|R₀| + |R₁|)) * Real.exp (-δ * |z.im|) := by positivity
    by_cases c₀ : R₀ ≤ -z.im
    · linarith [hend _ _ hq ((h₀ _ hq (by simpa using c₀)).2 ξ)]
    by_cases c₁ : R₁ ≤ z.im
    · linarith [hend _ _ hq ((h₁ _ hq (by simpa using c₁)).2 ξ)]
    have h2 : |z.im| ≤ |R₀| + |R₁| := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self R₀, le_abs_self R₁, abs_nonneg R₀, abs_nonneg R₁]
    have h3 : 1 ≤ Real.exp (δ * (|R₀| + |R₁|)) * Real.exp (-δ * |z.im|) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith
    have h4 := (hB (z.re, z.im) ⟨Ioo_subset_Icc_self hz, by linarith, by linarith⟩).trans
      (le_abs_self B)
    rw [mul_assoc] at p₂
    have h5 := mul_le_mul_of_nonneg_left h3 (abs_nonneg B)
    rw [mul_one, ← mul_assoc] at h5
    linarith

/-- **The linearised equation** has at most two independent solutions along a disc that is not
constant. -/
theorem not_linearIndependent_of_operator_eq_zero
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) M))
    (hu : IsDiscBetween (ι ⁻¹' (lens (-1) '' hermitianSphere))
      (ι ⁻¹' (lens 1 '' hermitianSphere)) (complexStructurePath (d := d) M) x y u)
    (hφ : r.IsOver φ) (hm : ∀ q ∈ strip, r.map q = diskExtension u (stripPoint q))
    (hl : r.IsLinearization (complexStructurePath (d := d) M)) {t : ℝ} (ht : |t| < 1)
    (hut : ∀ z ∈ closedBall (0 : ℂ) 1,
      entry 0 0 (ι (diskExtension u z)) = -Complex.I * diskTranslationFun t z)
    {ξ : Fin 3 → ℝ × ℝ → Fin d → ℂ} (hξ : ∀ i, ξ i ∈ stripSections d ∧
      r.operator (complexStructurePath (d := d) M) (ξ i) = 0) : ¬ LinearIndependent ℝ ξ := by
  obtain ⟨c, hc, h0⟩ := (isLensDisc_comp hι hr hu).exists_sum_smul_eq_zero ht hut fun i =>
    isLensField_variation hι hr hJ hu.isHolomorphicDisk hφ hm hl (hξ i).1 (hξ i).2
  refine Fintype.not_linearIndependent_iff.2 ⟨c, funext fun q => ?_, ne_iff.1 hc⟩
  rw [Finset.sum_apply, Pi.zero_apply]
  by_cases hq : q ∈ strip
  · have h1 : differentialAt ι (r.map q) (r.frame q (∑ i, c i • ξ i q)) = 0 := by
      have h2 := h0 ⟨q.1, q.2⟩ hq.1
      rw [map_sum, map_sum, ← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul]
      rfl
    have h2 : r.frame q (∑ i, c i • ξ i q) = 0 :=
      injective_mfderiv_of_isKahlerEmbedding hι _ (h1.trans (map_zero (differentialAt ι _)).symm)
    have h3 := DFunLike.congr_fun (hφ.2.1 q hq).2 (∑ i, c i • ξ i q)
    rw [ContinuousLinearMap.comp_apply, h2, map_zero] at h3
    exact h3.symm
  · exact Finset.sum_eq_zero fun i _ => by rw [Pi.smul_apply, (hξ i).1.1.1 q hq, smul_zero]

end SeidelSmith

/-
Frames of totally real submanifolds from frames of their images under an immersion.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.TamedSolution
import Canon.Lemmas.FloerAnalysis.CONT.PathCoefficients
import Canon.Lemmas.FloerAnalysis.REG.MapChart
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Frames
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ComplexStructure

/-!
# Frames from an immersion

Let a smooth map of a manifold with charts in `ℂ^d` into a vector space be immersive along a totally
real subset, and let frames `ℝ^d → W` carry `ℝ^d` onto the images of its tangent spaces.  Then the
complex linear extensions of their preimages frame the subset.

## Main results

* `SeidelSmith.derivAt_eq_fderiv_comp`: the derivative of a map by its derivative in a chart.
* `SeidelSmith.exists_isTangentFrame_of_immersion`
-/

open Set Filter Function HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open HeegaardFloer.PathCoefficients (coefficients)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {T : Set X}
  {e : X → W}

/-- In a chart a smooth map is smooth. -/
theorem contDiffOn_comp_chart_symm (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e) (x : X) :
    ContDiffOn ℝ ∞ (e ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x).target :=
  contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))

/-- The derivative of a map by its derivative in a chart. -/
theorem derivAt_eq_fderiv_comp (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e) {x z : X}
    (hz : z ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source) :
    derivAt e z = (fderiv ℝ (e ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x z)).comp (chartDeriv x z) := by
  set c := extChartAt 𝓘(ℝ, Fin d → ℂ) x with hc
  have hz' : z ∈ (chartAt (Fin d → ℂ) x).source := by
    rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]
  have h1 : DifferentiableAt ℝ (e ∘ c.symm) (c z) :=
    ((contDiffOn_comp_chart_symm he x).contDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (c.map_source hz))).differentiableAt (by simp)
  have h3 : e =ᶠ[𝓝 z] (e ∘ c.symm) ∘ c := by
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hz] with q hq
    rw [comp_apply, comp_apply, c.left_inv hq]
  have h4 := mfderiv_comp z h1.mdifferentiableAt (mdifferentiableAt_extChartAt hz')
  rw [mfderiv_eq_fderiv] at h4
  exact h3.mfderiv_eq.trans h4

/-- **Frames from an immersion.** -/
theorem exists_isTangentFrame_of_immersion {f : X → (Fin d → ℝ) →L[ℝ] W}
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e)
    (hf : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, (Fin d → ℝ) →L[ℝ] W) ∞ f)
    (hinj : ∀ x ∈ T, Injective (derivAt (E := Fin d → ℂ) e x))
    (hbij : ∀ x ∈ T, BijOn (f x) univ
      (derivAt (E := Fin d → ℂ) e x '' tangentVectors (d := d) T x))
    (hreal : ∀ x ∈ T, ∀ v ∈ tangentVectors (d := d) T x,
      Complex.I • v ∈ tangentVectors (d := d) T x → v = 0) :
    ∃ a, IsTangentFrame (d := d) T a := by
  have hV : ∀ x (j : Fin d), ∃ v : Fin d → ℂ, x ∈ T → v ∈ tangentVectors (d := d) T x ∧
      derivAt (E := Fin d → ℂ) e x v = f x (Pi.single j 1) := fun x j => by
    by_cases hx : x ∈ T
    · obtain ⟨v, hv, h⟩ := (hbij x hx).mapsTo (mem_univ (Pi.single j 1))
      exact ⟨v, fun _ => ⟨hv, h⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose V hV using hV
  let a : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := fun x =>
    ∑ j, (ContinuousLinearMap.proj j : (Fin d → ℂ) →L[ℂ] ℂ).smulRight (V x j)
  have ha : ∀ x v, a x v = ∑ j, v j • V x j := fun x v => by
    simp [a]
  -- real vectors
  have hderiv : ∀ x ∈ T, ∀ w : Fin d → ℝ,
      derivAt (E := Fin d → ℂ) e x (a x fun j => (w j : ℂ)) = f x w := by
    intro x hx w
    refine (congrArg _ (ha x _)).trans ((map_sum (derivAt (E := Fin d → ℂ) e x) _ _).trans ?_)
    conv_rhs => rw [pi_eq_sum_univ' w, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← (hV x j hx).2]
    exact (congrArg _ (Complex.coe_smul (w j) (V x j))).trans
      (map_smul (derivAt (E := Fin d → ℂ) e x) _ _)
  have himage : ∀ x ∈ T, a x '' realVectors d = tangentVectors T x := by
    intro x hx
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨u, hu, h⟩ := (hbij x hx).mapsTo (mem_univ fun j => (w j).re)
      have h1 : (fun j => ((w j).re : ℂ)) = w := funext fun j => Complex.ext rfl (hw j).symm
      have h2 := h.trans (hderiv x hx _).symm
      rw [h1] at h2
      exact hinj x hx h2 ▸ hu
    · intro hv
      obtain ⟨w, -, h⟩ := (hbij x hx).surjOn (mem_image_of_mem _ hv)
      exact ⟨fun j => (w j : ℂ), fun j => Complex.ofReal_im _,
        hinj x hx ((hderiv x hx w).trans h)⟩
  refine ⟨a, fun x hx => ?_, himage, fun x hx => ?_⟩
  · have hi : Injective (a x) := by
      refine (injective_iff_map_eq_zero (a x)).2 fun v hv => ?_
      have h1 : v = (fun j => ((v j).re : ℂ)) + Complex.I • fun j => ((v j).im : ℂ) :=
        funext fun j => by simp [mul_comm Complex.I, Complex.re_add_im]
      have h2 : ∀ w : Fin d → ℝ, (a x fun j => (w j : ℂ)) ∈ tangentVectors (d := d) T x := fun w =>
        himage x hx ▸ mem_image_of_mem _ fun j => Complex.ofReal_im _
      have h3 : ∀ w : Fin d → ℝ, (a x fun j => (w j : ℂ)) = 0 → w = 0 := fun w hw =>
        (hbij x hx).injOn (mem_univ _) (mem_univ _)
          (((hderiv x hx w).symm.trans (congrArg _ hw)).trans
            ((map_zero (derivAt (E := Fin d → ℂ) e x)).trans (map_zero (f x)).symm))
      rw [h1, map_add, map_smul] at hv
      have h4 : (fun j => (v j).im) = 0 := by
        refine h3 _ (hreal x hx _ (h2 _) ?_)
        rw [← neg_eq_iff_add_eq_zero.2 hv, ← map_neg]
        convert h2 (fun j => -(v j).re) using 2
        exact funext fun j => by simp
      have h5 : (fun j => (v j).re) = 0 := by
        refine h3 _ ?_
        have h6 : (fun j => ((v j).im : ℂ)) = 0 := funext fun j => by
          simpa using congrFun h4 j
        rwa [h6, map_zero, smul_zero, add_zero] at hv
      exact funext fun j => Complex.ext (congrFun h5 j) (congrFun h4 j)
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := (a x : (Fin d → ℂ) →ₗ[ℂ] _))).1 hi⟩
  -- the frame in the chart at `x`
  set c := extChartAt 𝓘(ℝ, Fin d → ℂ) x with hc
  have hxc : x ∈ c.source := mem_extChartAt_source x
  have hê := contDiffOn_comp_chart_symm he x
  have hopen : IsOpen c.target := isOpen_extChartAt_target x
  set D := fderiv ℝ (e ∘ c.symm) with hD
  have hDs : ContDiffOn ℝ ∞ D c.target := hê.fderiv_of_isOpen hopen (by simp)
  have hDx : Injective (D (c x)) := by
    have h1 := hinj x hx
    rw [derivAt_eq_fderiv_comp he hxc] at h1
    have h2 := ((ContinuousLinearMap.isUnit_iff_bijective).1 (isUnit_chartDeriv (d := d) hxc)).2
    intro v w hvw
    obtain ⟨v, rfl⟩ := h2 v
    obtain ⟨w, rfl⟩ := h2 w
    exact congrArg _ (h1 hvw)
  obtain ⟨R, hR⟩ := exists_comp_eq_id hDx
  let h : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun u => R.comp (D u)
  have hh : ContDiffOn ℝ ∞ h c.target := contDiffOn_const.clm_comp hDs
  let U : Set (Fin d → ℂ) := c.target ∩ h ⁻¹' {g | IsUnit g}
  have hU : IsOpen U := hh.continuousOn.isOpen_inter_preimage hopen Units.isOpen
  let G : Fin d → (Fin d → ℂ) → Fin d → ℂ := fun j u =>
    Ring.inverse (h u) (R (f (c.symm u) (Pi.single j 1)))
  let C : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun u =>
    coefficients (complexStructurePath (d := d) X) x (0, u)
  refine ⟨c.source ∩ c ⁻¹' U, (continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) hU, ⟨hxc, c.map_source hxc, ?_⟩, inter_subset_left,
    fun u => ∑ j, ((Complex.reCLM.comp (ContinuousLinearMap.proj j)).smulRight (G j u) +
      (Complex.imCLM.comp (ContinuousLinearMap.proj j)).smulRight (C u (G j u))), ?_, ?_⟩
  · show IsUnit (R.comp (D (c x)))
    rw [hR]
    exact isUnit_one
  · have hinv : ContDiffOn ℝ ∞ (fun u => Ring.inverse (h u)) U := by
      rintro u ⟨hu, g, hg⟩
      have h1 := contDiffAt_ringInverse ℝ g (n := (∞ : ℕ∞ω))
      rw [hg] at h1
      exact (h1.comp u (hh.contDiffAt (hopen.mem_nhds hu))).contDiffWithinAt
    have hfs : ContDiffOn ℝ ∞ (fun u => f (c.symm u)) U :=
      (contDiffOn_comp_chart_symm hf x).mono inter_subset_left
    have hG : ∀ j, ContDiffOn ℝ ∞ (G j) U := fun j =>
      hinv.clm_apply (R.contDiff.comp_contDiffOn (hfs.clm_apply contDiffOn_const))
    have hC : ContDiffOn ℝ ∞ C U :=
      ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hI).2 x).comp
        (contDiffOn_const.prodMk contDiffOn_id) fun u hu => ⟨⟨le_rfl, zero_le_one⟩, hu.1⟩
    refine ContDiffOn.mono ?_ (image_subset_iff.2 inter_subset_right : _ ⊆ U)
    refine ContDiffOn.sum fun j _ => ?_
    exact (contDiffOn_const.smulRight (hG j)).add (contDiffOn_const.smulRight (hC.clm_apply (hG j)))
  · rintro z ⟨hz, hzc, hzU⟩
    have hGz : ∀ j, chartDeriv x z (V z j) = G j (c z) := fun j => by
      have h1 : h (c z) (chartDeriv x z (V z j)) = R (f (c.symm (c z)) (Pi.single j 1)) := by
        rw [c.left_inv hzc, ← (hV z j hz).2, derivAt_eq_fderiv_comp he hzc]
        rfl
      show _ = Ring.inverse (h (c z)) (R (f (c.symm (c z)) (Pi.single j 1)))
      rw [← h1]
      exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ hzU.2) (chartDeriv x z (V z j))).symm
    have hCz : ∀ v : Fin d → ℂ, chartDeriv x z (Complex.I • v) = C (c z) (chartDeriv x z v) :=
      MapChart.coefficients_apply_mfderiv (complexStructurePath (d := d) X) x 0 hzc
    refine ContinuousLinearMap.ext fun v => ?_
    refine (congrArg (chartDeriv x z) (ha z v)).trans ((map_sum (chartDeriv x z) _ _).trans ?_)
    rw [sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : v j • V z j = (v j).re • V z j + (v j).im • Complex.I • V z j := by
      conv_lhs => rw [← Complex.re_add_im (v j), add_smul, mul_smul, Complex.coe_smul,
        Complex.coe_smul]
    rw [h1, map_add, map_smul, map_smul, hCz, hGz]
    rfl

end SeidelSmith

/-
Smoothness and simple zeros of the functions for circles in a row.
-/
import Canon.Lemmas.FurtherProofs.SingularDetection.HopfMapSphere
import Canon.Lemmas.FurtherProofs.SplitCircles.SphereRow

/-!
# Simple zeros of the functions for circles in a row

## Main results

* `FurtherProofs.SplitCircles.contMDiff_rowMap`: the functions are smooth.
* `FurtherProofs.SplitCircles.surjective_rowMap_fst`,
  `FurtherProofs.SplitCircles.surjective_rowMap_snd`,
  `FurtherProofs.SplitCircles.surjective_rowMap_im`: their zeros are simple.
-/

open scoped Manifold ContDiff ComplexOrder
open Set Metric Filter Topology Lasagna.SphereSquare FurtherProofs.InstantonKnot

noncomputable section

namespace FurtherProofs.SplitCircles

/-- The points near the two great circles and the arc between them. -/
def hopfPart (R : ℝ) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | ‖(complexCoords x).2‖ < Real.exp (-R) * ‖(complexCoords x).1‖ ∨
    ‖(complexCoords x).1‖ < Real.exp (-R) * ‖(complexCoords x).2‖ ∨
    (complexCoords x).1 ∈ Complex.slitPlane ∧ |Complex.arg (complexCoords x).1| < R}

/-- The complex coordinates are continuous. -/
theorem continuous_complexCoords_coe :
    Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => complexCoords x :=
  complexCoords.continuous.comp continuous_subtype_val

/-- They form an open set. -/
theorem isOpen_hopfPart (R : ℝ) : IsOpen (hopfPart R) := by
  have h := continuous_complexCoords_coe
  refine (isOpen_lt h.snd.norm (h.fst.norm.const_mul _)).union
    ((isOpen_lt h.fst.norm (h.snd.norm.const_mul _)).union ?_)
  have h1 : ContinuousOn (fun z => |Complex.arg z|) Complex.slitPlane := fun z hz =>
    (Complex.continuousAt_arg hz).abs.continuousWithinAt
  exact (h1.isOpen_inter_preimage Complex.isOpen_slitPlane isOpen_Iio).preimage h.fst

variable {K : Set ℝ} {r R : ℝ} {g : ℝ × ℝ → ℝ} {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- There the functions are the coordinates. -/
theorem rowMap_of_mem_hopfPart (hg : IsRowBump K r R g) (hR : 0 < R) (hK : ∀ c ∈ K, 2 * R ≤ |c|)
    (hx : x ∈ hopfPart R) : rowMap g x = (complexCoords x).swap := by
  have h1 {y z : ℝ} (hy : |y| < R) : g (y, z) = 0 := hg.eq_zero _ fun c hc => by
    have h2 := abs_sub_abs_le_abs_sub c y
    rw [abs_sub_comm] at h2
    exact Or.inl (by linarith [hK c hc])
  have h2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a < Real.exp (-R) * b) :
      R ≤ |Real.log a - Real.log b| := by
    have h3 := Real.log_lt_log ha h
    rw [Real.log_mul (Real.exp_pos _).ne' hb.ne', Real.log_exp] at h3
    rw [abs_sub_comm]
    exact le_abs.2 (Or.inl (by linarith))
  refine Prod.ext (sub_eq_self.2 ?_) rfl
  rcases eq_or_ne (complexCoords x).2 0 with h3 | h3
  · rw [h3, norm_zero, Complex.ofReal_zero, zero_mul]
  have h4 := norm_pos_iff.2 h3
  refine mul_eq_zero_of_right _ (Complex.ofReal_eq_zero.2 ?_)
  rcases hx with h | h | ⟨-, h⟩
  · exact hg.eq_zero _ fun c hc =>
      Or.inr (h2 h4 (pos_of_mul_pos_right (h4.trans h) (Real.exp_pos _).le) h)
  · rcases eq_or_ne (complexCoords x).1 0 with h5 | h5
    · exact h1 (by rwa [h5, Complex.arg_zero, abs_zero])
    · exact hg.eq_zero _ fun c hc => Or.inr (abs_sub_comm (Real.log _) _ ▸
        h2 (norm_pos_iff.2 h5) h4 h)
  · exact h1 h

/-- The points of the two great circles. -/
theorem mem_hopfPart_of_eq_zero (h : (complexCoords x).1 = 0 ∨ (complexCoords x).2 = 0) :
    x ∈ hopfPart R := by
  have h0 : complexCoords (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
    complexCoords.map_ne_zero_iff.2 (ne_zero_of_mem_unit_sphere x)
  rcases h with h | h
  · refine Or.inr (Or.inl ?_)
    rw [h, norm_zero]
    exact mul_pos (Real.exp_pos _) (norm_pos_iff.2 fun h1 => h0 (Prod.ext h h1))
  · refine Or.inl ?_
    rw [h, norm_zero]
    exact mul_pos (Real.exp_pos _) (norm_pos_iff.2 fun h1 => h0 (Prod.ext h1 h))

/-- The coordinates in the opposite order are smooth. -/
theorem contMDiff_swap_complexCoords : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞
    fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (complexCoords x).swap := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  exact (complexCoords.contDiff.snd.prodMk complexCoords.contDiff.fst).contMDiff.comp
    contMDiff_coe_sphere

/-- The complex coordinates of a point with two angles and a height are smooth. -/
theorem contDiff_complexCoords_spherePoint :
    ContDiff ℝ ∞ fun p => complexCoords (spherePoint p) := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  exact contMDiff_iff_contDiff.1 (complexCoords.contDiff.contMDiff.comp
    (contMDiff_coe_sphere.comp contMDiff_spherePoint))

/-- The functions in the coordinates are smooth. -/
theorem contDiff_rowMap_spherePoint (hg : IsRowBump K r R g) :
    ContDiff ℝ ∞ (rowMap g ∘ spherePoint) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Complex.exp (p.1 * Complex.I) - g p.2 :=
    (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
      contDiff_const)).sub (Complex.ofRealCLM.contDiff.comp (hg.contDiff.comp contDiff_snd))
  have h2 := contDiff_complexCoords_spherePoint
  rw [show rowMap g ∘ spherePoint = fun p => ((‖(complexCoords (spherePoint p)).2‖ : ℂ) *
      (Complex.exp (p.1 * Complex.I) - g p.2), (complexCoords (spherePoint p)).1) from
    funext fun p => Prod.ext (rowMap_spherePoint_fst hg.add p) rfl]
  exact ((Complex.ofRealCLM.contDiff.comp (h2.snd.norm ℝ fun p =>
    complexCoords_spherePoint_snd_ne_zero p)).mul h1).prodMk h2.fst

/-- **The functions are smooth.** -/
theorem contMDiff_rowMap (hg : IsRowBump K r R g) (hR : 0 < R) (hK : ∀ c ∈ K, 2 * R ≤ |c|) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ (rowMap g) := fun x => by
  by_cases h : (complexCoords x).1 = 0 ∨ (complexCoords x).2 = 0
  · refine contMDiff_swap_complexCoords.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_hopfPart R).mem_nhds (mem_hopfPart_of_eq_zero h)] with y hy
    exact rowMap_of_mem_hopfPart hg hR hK hy
  · obtain ⟨h1, h2⟩ := not_or.1 h
    obtain ⟨p, rfl⟩ := exists_spherePoint_eq h1 h2
    exact (isLocalDiffeomorph_spherePoint p).contMDiffAt_comp_iff.1
      (contDiff_rowMap_spherePoint hg).contMDiff.contMDiffAt

/-- A linear map has a surjective derivative on the sphere at the points that it kills. -/
theorem surjective_mfderiv_of_linear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] V) (hL : Function.Surjective L) (hx : L x = 0) :
    Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V)
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => L y) x) :=
  surjective_mfderiv_sphere L.hasFDerivAt hx hL

/-- The zeros on the circles of the row are simple. -/
theorem surjective_fderiv_rowMap_spherePoint (hg : IsRowBump K r R g) {p : ℝ × ℝ × ℝ}
    (hp : (rowMap g (spherePoint p)).1 = 0) :
    Function.Surjective (fderiv ℝ (fun p => (rowMap g (spherePoint p)).1) p) := by
  have h0 := complexCoords_spherePoint_snd_ne_zero p
  have h1 : Complex.exp (p.1 * Complex.I) - g p.2 = 0 := by
    rw [rowMap_spherePoint_fst hg.add] at hp
    exact (mul_eq_zero.1 hp).resolve_left (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))
  have h2 : g p.2 = 1 := by
    have h3 := congrArg norm (sub_eq_zero.1 h1)
    rwa [Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg (hg.nonneg _),
      eq_comm] at h3
  let a : ℝ × ℝ × ℝ → ℝ := fun p => ‖(complexCoords (spherePoint p)).2‖
  have ha : HasFDerivAt a (fderiv ℝ a p) p := ((contDiff_complexCoords_spherePoint.snd.norm ℝ
    complexCoords_spherePoint_snd_ne_zero).differentiable (by simp) p).hasFDerivAt
  have hu : HasFDerivAt (fun p : ℝ × ℝ × ℝ => Complex.exp (p.1 * Complex.I) - g p.2) _ p :=
    (((Complex.ofRealCLM.comp (.fst ℝ ℝ (ℝ × ℝ))).hasFDerivAt.mul_const Complex.I).cexp).sub
      (Complex.ofRealCLM.hasFDerivAt.comp p
        ((hg.contDiff.differentiable (by simp) p.2).hasFDerivAt.comp p
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt))
  have h3 := ha.smul hu
  rw [h1] at h3
  have h4 : (fun p => (rowMap g (spherePoint p)).1) =
      a • fun p : ℝ × ℝ × ℝ => Complex.exp (p.1 * Complex.I) - g p.2 := funext fun p =>
    (rowMap_spherePoint_fst hg.add p).trans Complex.real_smul.symm
  rw [h4, h3.fderiv]
  intro w
  obtain ⟨v, hv⟩ := LinearMap.surjective (f := (fderiv ℝ g p.2 : ℝ × ℝ →ₗ[ℝ] ℝ))
    (fun h => hg.fderiv_ne_zero _ h2 (ContinuousLinearMap.coe_injective h)) (-((a p)⁻¹ * w.re))
  refine ⟨((a p)⁻¹ * w.im, v), ?_⟩
  have h5 : Complex.exp (p.1 * Complex.I) = 1 := by rw [sub_eq_zero.1 h1, h2, Complex.ofReal_one]
  have h6 : a p ≠ 0 := norm_ne_zero_iff.2 h0
  have h7 : fderiv ℝ g p.2 v = -((a p)⁻¹ * w.re) := hv
  refine Complex.ext ?_ ?_ <;> simp [h5, h6, h7]

/-- The complex coordinates as linear maps. -/
abbrev coordsCLM : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ := complexCoords

/-- **The zeros of the first function are simple.** -/
theorem surjective_rowMap_fst (hg : IsRowBump K r R g) (hR : 0 < R) (hK : ∀ c ∈ K, 2 * R ≤ |c|)
    (hx : (rowMap g x).1 = 0) : Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ)
      (fun y => (rowMap g y).1) x) := by
  by_cases h : x ∈ hopfPart R
  · have h1 : (fun y => (rowMap g y).1) =ᶠ[𝓝 x] fun y => (complexCoords y).2 := by
      filter_upwards [(isOpen_hopfPart R).mem_nhds h] with y hy
      rw [rowMap_of_mem_hopfPart hg hR hK hy, Prod.fst_swap]
    have h2 : (complexCoords x).2 = 0 := h1.self_of_nhds.symm.trans hx
    rw [h1.mfderiv_eq]
    exact surjective_mfderiv_of_linear ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp coordsCLM)
      (Prod.snd_surjective.comp complexCoords.surjective) h2
  · obtain ⟨h1, h2⟩ := not_or.1 (mt mem_hopfPart_of_eq_zero h)
    obtain ⟨p, rfl⟩ := exists_spherePoint_eq h1 h2
    have h3 := surjective_fderiv_rowMap_spherePoint hg hx
    have h4 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (fun y => (rowMap g y).1) (spherePoint p) :=
      (contDiff_fst.contMDiff.comp (contMDiff_rowMap hg hR hK)).mdifferentiableAt (by simp)
    have h5 := mfderiv_comp p h4 (contMDiff_spherePoint.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h5
    have h6 : Function.Surjective (fderiv ℝ ((fun y => (rowMap g y).1) ∘ spherePoint) p) := h3
    rw [h5] at h6
    exact Function.Surjective.of_comp h6

/-- The zeros of the second function are simple. -/
theorem surjective_rowMap_snd (hx : (rowMap g x).2 = 0) : Function.Surjective
    (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => (rowMap g y).2) x) :=
  surjective_mfderiv_of_linear ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp coordsCLM)
    (Prod.fst_surjective.comp complexCoords.surjective) hx

/-- The points where the first coordinate is real and not negative. -/
theorem mem_hopfPart_of_nonneg (hR : 0 < R) (h : 0 ≤ (complexCoords x).1) : x ∈ hopfPart R := by
  rcases h.eq_or_lt with h1 | h1
  · exact mem_hopfPart_of_eq_zero (Or.inl h1.symm)
  · obtain ⟨h2, h3⟩ := Complex.pos_iff.1 h1
    refine Or.inr (Or.inr ⟨Or.inl h2, ?_⟩)
    rwa [Complex.arg_eq_zero_iff_zero_le.2 h, abs_zero]

/-- The two functions are real and not negative where the two coordinates are. -/
theorem rowMap_nonneg_iff (hg : IsRowBump K r R g) (hR : 0 < R) (hK : ∀ c ∈ K, 2 * R ≤ |c|) :
    0 ≤ (rowMap g x).1 ∧ 0 ≤ (rowMap g x).2 ↔
      0 ≤ (complexCoords x).2 ∧ 0 ≤ (complexCoords x).1 :=
  and_congr_left fun h : 0 ≤ (complexCoords x).1 => by
    rw [rowMap_of_mem_hopfPart hg hR hK (mem_hopfPart_of_nonneg hR h), Prod.fst_swap]

/-- The imaginary parts of the functions are transverse along the arc. -/
theorem surjective_rowMap_im (hg : IsRowBump K r R g) (hR : 0 < R) (hK : ∀ c ∈ K, 2 * R ≤ |c|)
    (h1 : 0 ≤ (complexCoords x).2) (h2 : 0 ≤ (complexCoords x).1) :
    Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((rowMap g y).1.im, (rowMap g y).2.im)) x) := by
  have h3 : (fun y => ((rowMap g y).1.im, (rowMap g y).2.im)) =ᶠ[𝓝 x]
      fun y => ((complexCoords y).2.im, (complexCoords y).1.im) := by
    filter_upwards [(isOpen_hopfPart R).mem_nhds (mem_hopfPart_of_nonneg hR h2)] with y hy
    rw [rowMap_of_mem_hopfPart hg hR hK hy, Prod.fst_swap, Prod.snd_swap]
  rw [h3.mfderiv_eq]
  refine surjective_mfderiv_of_linear
    ((Complex.imCLM.comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp coordsCLM)).prod
      (Complex.imCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp coordsCLM))) (fun w => ?_)
    (Prod.ext (Complex.nonneg_iff.1 h1).2.symm (Complex.nonneg_iff.1 h2).2.symm)
  obtain ⟨p, hp⟩ := complexCoords.surjective (⟨0, w.2⟩, ⟨0, w.1⟩)
  exact ⟨p, Prod.ext (congrArg (fun z : ℂ × ℂ => z.2.im) hp)
    (congrArg (fun z : ℂ × ℂ => z.1.im) hp)⟩

end FurtherProofs.SplitCircles

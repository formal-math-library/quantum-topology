/-
The surface in the 3-sphere on which `z² + w³` is real and not negative.
-/
import Canon.Lemmas.Manifold.SublevelOfLevelSet
import Canon.Lemmas.Manifold.HalfSpaceImmersion
import Canon.Lemmas.Manifold.SaddleFlow
import Canon.Lemmas.Knot.GreatCircleDisc
import Canon.Lemmas.Manifold.OutwardMinimum

/-!
# The fibre of the trefoil

Let `f (z, w) = z² + w³`.  The points of the unit sphere of `ℂ²` at which `f` is real and not
negative form a compact surface with boundary, smoothly embedded in the 3-sphere; its boundary is
the zero set of `f`, a trefoil.

## Main definitions

* `TrefoilFibre.fibre`: the surface.
* `TrefoilFibre.embed`: its embedding in the 3-sphere.
-/

open Set Module Function Metric
open scoped Manifold ContDiff InnerProductSpace ComplexConjugate

noncomputable section

namespace TrefoilFibre

/-- The polynomial `z² + w³`. -/
def poly (p : ℂ × ℂ) : ℂ := p.1 ^ 2 + p.2 ^ 3

/-- The points of the unit sphere at which `z² + w³` is real and not negative. -/
def fibre : Set (ℂ × ℂ) :=
  {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1 ∧ (poly p).im = 0 ∧ 0 ≤ (poly p).re}

/-- The equations of the surface. -/
def equations (p : ℂ × ℂ) : ℝ × ℝ := (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 - 1, (poly p).im)

theorem contDiff_poly : ContDiff ℝ ∞ poly := (contDiff_fst.pow 2).add (contDiff_snd.pow 3)

theorem contDiff_equations : ContDiff ℝ ∞ equations :=
  (((contDiff_fst.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ)).sub contDiff_const).prodMk
    (Complex.imCLM.contDiff.comp contDiff_poly)

/-- The differential of `z² + w³`. -/
def dPoly (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ :=
  (2 * p.1) • ContinuousLinearMap.fst ℝ ℂ ℂ + (3 * p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℂ ℂ

theorem dPoly_apply (p v : ℂ × ℂ) : dPoly p v = 2 * p.1 * v.1 + 3 * p.2 ^ 2 * v.2 := rfl

theorem hasFDerivAt_poly (p : ℂ × ℂ) : HasFDerivAt poly (dPoly p) p := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2 |>.add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 3)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [dPoly_apply]

/-- The differential of the squared norm. -/
def dNorm (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ :=
  2 • (innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    2 • (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

theorem dNorm_apply (p v : ℂ × ℂ) :
    dNorm p v = 2 * (conj p.1 * v.1).re + 2 * (conj p.2 * v.2).re := by
  simp [dNorm, Complex.inner, mul_comm]
  ring

theorem hasFDerivAt_equations (p : ℂ × ℂ) :
    HasFDerivAt equations ((dNorm p).prod (Complex.imCLM.comp (dPoly p))) p :=
  (((hasFDerivAt_fst.norm_sq).add (hasFDerivAt_snd.norm_sq)).sub_const 1).prodMk
    (Complex.imCLM.hasFDerivAt.comp p (hasFDerivAt_poly p))

/-- The velocity of the weighted dilations `(s³ z, s² w)`. -/
def euler (p : ℂ × ℂ) : ℂ × ℂ := (3 * p.1, 2 * p.2)

/-- The gradient of `z² + w³`. -/
def grad (p : ℂ × ℂ) : ℂ × ℂ := (conj (2 * p.1), conj (3 * p.2 ^ 2))

theorem dPoly_euler (p : ℂ × ℂ) : dPoly p (euler p) = 6 * poly p := by
  simp only [dPoly_apply, euler, poly]
  ring

theorem dPoly_I_smul (p v : ℂ × ℂ) : dPoly p (Complex.I • v) = Complex.I * dPoly p v := by
  simp only [dPoly_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The squared length of the gradient. -/
def gradSq (p : ℂ × ℂ) : ℝ := ‖2 * p.1‖ ^ 2 + ‖3 * p.2 ^ 2‖ ^ 2

theorem dPoly_grad (p : ℂ × ℂ) : dPoly p (grad p) = gradSq p := by
  rw [dPoly_apply, grad, gradSq, Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, Complex.ofReal_add]

theorem dNorm_euler_pos {p : ℂ × ℂ} (hp : p ≠ 0) : 0 < dNorm p (euler p) := by
  have h : dNorm p (euler p) = 6 * ‖p.1‖ ^ 2 + 4 * ‖p.2‖ ^ 2 := by
    rw [dNorm_apply, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [euler, Complex.normSq_apply]
    ring
  rw [h]
  by_contra hn
  refine hp (Prod.ext ?_ ?_) <;> refine norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_) <;>
    nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]

theorem gradSq_pos {p : ℂ × ℂ} (hp : p ≠ 0) : 0 < gradSq p := by
  by_contra hn
  rw [gradSq] at hn
  have h1 : ‖2 * p.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖2 * p.1‖, sq_nonneg ‖3 * p.2 ^ 2‖]
  have h2 : ‖3 * p.2 ^ 2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖2 * p.1‖, sq_nonneg ‖3 * p.2 ^ 2‖]
  exact hp (Prod.ext (by simpa using h1) (by simpa using h2))

theorem ne_zero_of_equations {p : ℂ × ℂ} (hp : equations p = 0) : p ≠ 0 := by
  rintro rfl
  simpa [equations] using congrArg Prod.fst hp

/-- The equations are independent. -/
theorem surjective_fderiv_equations (p : ℂ × ℂ) (hp : equations p = 0) :
    Surjective (fderiv ℝ equations p) := by
  rw [(hasFDerivAt_equations p).fderiv]
  have h0 := ne_zero_of_equations hp
  have him : (poly p).im = 0 := congrArg Prod.snd hp
  have hn := (gradSq_pos h0).ne'
  have hE := (dNorm_euler_pos h0).ne'
  rintro ⟨a, b⟩
  refine ⟨((a - b / gradSq p * dNorm p (Complex.I • grad p)) / dNorm p (euler p)) • euler p +
    (b / gradSq p) • (Complex.I • grad p), ?_⟩
  simp only [map_add, map_smul, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    dPoly_euler, dPoly_I_smul, dPoly_grad]
  exact Prod.ext (by simp [div_mul_cancel₀ _ hE]) (by simp [him, div_mul_cancel₀ _ hn])

/-- Where `z² + w³` vanishes, it is independent of the equations. -/
theorem surjective_fderiv_boundary (p : ℂ × ℂ) (hp : equations p = 0) (hr : (poly p).re = 0) :
    Surjective (fderiv ℝ (fun q => (equations q, (poly q).re)) p) := by
  have hd : HasFDerivAt (fun q => (equations q, (poly q).re)) (((dNorm p).prod
      (Complex.imCLM.comp (dPoly p))).prod (Complex.reCLM.comp (dPoly p))) p :=
    (hasFDerivAt_equations p).prodMk (Complex.reCLM.hasFDerivAt.comp p (hasFDerivAt_poly p))
  rw [hd.fderiv]
  have h0 := ne_zero_of_equations hp
  have him : (poly p).im = 0 := congrArg Prod.snd hp
  have hn := (gradSq_pos h0).ne'
  have hE := (dNorm_euler_pos h0).ne'
  rintro ⟨⟨a, b⟩, c⟩
  refine ⟨((a - b / gradSq p * dNorm p (Complex.I • grad p) - c / gradSq p * dNorm p (grad p)) /
    dNorm p (euler p)) • euler p + (b / gradSq p) • (Complex.I • grad p) +
      (c / gradSq p) • grad p, ?_⟩
  simp only [map_add, map_smul, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    dPoly_euler, dPoly_I_smul, dPoly_grad]
  exact Prod.ext (Prod.ext (by simp [div_mul_cancel₀ _ hE]; ring)
    (by simp [him, div_mul_cancel₀ _ hn])) (by simp [hr, div_mul_cancel₀ _ hn])

theorem mem_fibre_iff (p : ℂ × ℂ) : p ∈ fibre ↔ equations p = 0 ∧ 0 ≤ (poly p).re := by
  simp only [fibre, equations, mem_ofPred_eq, Prod.mk_eq_zero, sub_eq_zero, and_assoc]

/-! ### The manifold -/

theorem exists_chart (x : fibre) : ∃ c : Manifold.DomainChart (𝓡∂ 2) fibre, (x : ℂ × ℂ) ∈ c.source ∧
    (0 < c.coord x 0 ↔ 0 < (poly x).re) :=
  Manifold.exists_domainChart_sublevel contDiff_equations surjective_fderiv_equations
    (Complex.reCLM.contDiff.comp contDiff_poly) mem_fibre_iff surjective_fderiv_boundary
    (by simp) x

theorem charts (x : fibre) : ∃ c : Manifold.DomainChart (𝓡∂ 2) fibre, (x : ℂ × ℂ) ∈ c.source :=
  ⟨_, (exists_chart x).choose_spec.1⟩

instance : ChartedSpace (EuclideanHalfSpace 2) fibre := Manifold.DomainChart.chartedSpace charts

instance : IsManifold (𝓡∂ 2) ∞ fibre := Manifold.DomainChart.isManifold charts

instance : IsManifold (𝓡∂ 2) 1 fibre := IsManifold.of_le (m := 1) (n := ∞) (by simp)

theorem isCompact_fibre : IsCompact fibre := by
  have hp : Continuous poly := contDiff_poly.continuous
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (Complex.continuous_im.comp hp) continuous_const).inter
        (isClosed_le continuous_const (Complex.continuous_re.comp hp)))
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ × ℂ)) (r := 1)).subset fun p hp => ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    have := hp.1
    constructor <;> nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖, norm_nonneg p.1, norm_nonneg p.2]

instance : CompactSpace fibre := isCompact_iff_compactSpace.1 isCompact_fibre

theorem isInteriorPoint_iff (x : fibre) : (𝓡∂ 2).IsInteriorPoint x ↔ 0 < (poly x).re := by
  obtain ⟨c, hc, hcx⟩ := exists_chart x
  rw [Manifold.DomainChart.isInteriorPoint_iff charts c x hc,
    interior_range_modelWithCornersEuclideanHalfSpace]
  exact hcx

/-! ### The embedding -/

open SeifertSurface.Hemisphere SeifertSurface.GreatCircleDisc
open Manifold.SaddleFlow (coord)

local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

theorem norm_sq_coord (p : ℂ × ℂ) : ‖coord p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [norm_sq_E4, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

/-- The point of the 3-sphere with two given complex coordinates. -/
def toSphere (p : ℂ × ℂ) (hp : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1) : S3 :=
  ⟨coord p, by
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_sq_coord p, norm_nonneg (coord p)]⟩

/-- The surface in the 3-sphere. -/
def embed (x : fibre) : S3 := toSphere x x.2.1

theorem contMDiff_embed : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ embed :=
  ((coord.contDiff.contMDiff).comp (Manifold.DomainChart.contMDiff_val charts)).codRestrict_sphere _

theorem embed_injective : Injective embed := fun _ _ h =>
  Subtype.ext (coord.injective (congrArg Subtype.val h))

/-- The differential of the inclusion of the surface in `ℂ²`. -/
def dVal (x : fibre) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × ℂ :=
  mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) (Subtype.val : fibre → ℂ × ℂ) x

theorem dVal_injective (x : fibre) : Injective (dVal x) :=
  Manifold.DomainChart.injective_mfderiv_val charts x

theorem mfderiv_coe_embed (x : fibre) (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) (embed x) (mfderiv (𝓡∂ 2) (𝓡 3) embed x v) : E4) =
      coord (dVal x v) := by
  have h := mfderiv_comp x ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) (embed x))
    ((contMDiff_embed x).mdifferentiableAt (by simp))
  have h' := mfderiv_comp (I'' := 𝓘(ℝ, E4)) x
    (coord.toContinuousLinearMap.mdifferentiableAt (x := (x : ℂ × ℂ)))
    ((Manifold.DomainChart.contMDiff_val charts x).mdifferentiableAt (by simp))
  rw [ContinuousLinearMap.mfderiv_eq] at h'
  exact DFunLike.congr_fun (h.symm.trans h') v

theorem isSmoothEmbedding_embed : Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ embed := by
  refine Manifold.HalfSpace.isSmoothEmbedding_of_injective_mfderiv (by simp) contMDiff_embed
    embed_injective fun x u v huv => dVal_injective x (coord.injective ?_)
  exact (mfderiv_coe_embed x u).symm.trans ((congrArg
    (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) (embed x)) huv).trans (mfderiv_coe_embed x v))

/-- The tangent plane of the surface is the kernel of the differential of the equations. -/
theorem range_dVal (x : fibre) :
    LinearMap.range (dVal x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ × ℂ) =
      LinearMap.ker (fderiv ℝ equations x : ℂ × ℂ →ₗ[ℝ] ℝ × ℝ) := by
  have hx := ((mem_fibre_iff x).1 x.2).1
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, rfl⟩
    have hc : equations ∘ (Subtype.val : fibre → ℂ × ℂ) = fun _ => 0 :=
      funext fun y => ((mem_fibre_iff y).1 y.2).1
    have h := mfderiv_comp (I'' := 𝓘(ℝ, ℝ × ℝ)) x
      ((contDiff_equations.differentiable (by simp) (x : ℂ × ℂ)).mdifferentiableAt)
      ((Manifold.DomainChart.contMDiff_val charts x).mdifferentiableAt (by simp))
    rw [hc, mfderiv_const, mfderiv_eq_fderiv] at h
    exact (DFunLike.congr_fun h v).symm
  · rw [LinearMap.finrank_range_of_inj (dVal_injective x)]
    have h := LinearMap.finrank_range_add_finrank_ker
      (fderiv ℝ equations x : ℂ × ℂ →ₗ[ℝ] ℝ × ℝ)
    rw [LinearMap.range_eq_top.2 (surjective_fderiv_equations x hx), finrank_top] at h
    simp at h ⊢
    omega

/-- Outward vectors decrease `z² + w³`. -/
theorem re_dPoly_neg {x : fibre} (hx : poly x = 0) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : Manifold.IsOutwardPointing (𝓡∂ 2) x v) : (dPoly x (dVal x v)).re < 0 := by
  have hd : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun y : fibre => (poly y).re) x
      ((Complex.reCLM.comp (dPoly x)).comp (dVal x)) :=
    HasMFDerivAt.comp (I' := 𝓘(ℝ, ℂ × ℂ)) (g := fun p : ℂ × ℂ => (poly p).re) x
      (Complex.reCLM.hasFDerivAt.comp (x : ℂ × ℂ) (hasFDerivAt_poly x)).hasMFDerivAt
      ((Manifold.DomainChart.contMDiff_val charts x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h := hv.mfderiv_neg hd.mdifferentiableAt (fun y => ?_) ?_
  · rw [hd.mfderiv] at h
    exact h
  · rw [hx]
    exact ((mem_fibre_iff y).1 y.2).2
  · rw [hd.mfderiv]
    intro h0
    obtain ⟨u, hu⟩ := surjective_fderiv_boundary x ((mem_fibre_iff x).1 x.2).1
      (by rw [hx, Complex.zero_re]) (0, 1)
    have hf : HasFDerivAt (fun q => (equations q, (poly q).re))
        ((fderiv ℝ equations x).prod (Complex.reCLM.comp (dPoly x))) x :=
      ((hasFDerivAt_equations x).differentiableAt.hasFDerivAt).prodMk
        (Complex.reCLM.hasFDerivAt.comp (x : ℂ × ℂ) (hasFDerivAt_poly x))
    rw [hf.fderiv] at hu
    obtain ⟨w, rfl⟩ : u ∈ LinearMap.range (dVal x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ × ℂ) := by
      rw [range_dVal]
      exact congrArg Prod.fst hu
    have h1 : (dPoly x (dVal x w)).re = 0 := DFunLike.congr_fun h0 w
    exact zero_ne_one (h1.symm.trans (congrArg Prod.snd hu))

end TrefoilFibre

end

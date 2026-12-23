/-
The exterior of a tube of a knot as a sutured manifold with two meridional sutures.
-/
import Canon.Lemmas.GaugeAnalysis.KnotExterior.Shell
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Manifold3.SlamDunk.HasMeridian
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Canon.Manifold3.OrientedSurgery
import Canon.Manifold.Orientation.Sphere
import Canon.Sutured.Basic

/-!
# The exterior of a knot with two meridional sutures

On the boundary torus of an oriented tube the annuli about the meridians over the parameters `0`
and `π` are the collars `(z, t) ↦ T (± arctan t + 0 or π, z̄ or z)`; the part where the sine of
the parameter is at least `sin (π / 4)` is `R₊` and that where it is at most `- sin (π / 4)` is
`R₋`.  So the exterior of every knot of a closed oriented 3-manifold is a sutured manifold with two
meridional sutures.

## Main definitions and results

* `GaugeAnalysis.KnotExterior.meridianSutures`: the sutured manifold.
* `GaugeAnalysis.KnotExterior.image_suture`: its sutures are meridians.
-/

open Set Filter Topology Function Module
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.KnotExterior

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}

/-- The sign of the annulus `i`: `1` for the first and `-1` for the second. -/
def sideSign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- The square of a sign is `1`. -/
theorem sideSign_mul_self (i : Fin 2) : sideSign i * sideSign i = 1 := by
  unfold sideSign; split_ifs <;> norm_num

/-- The parameter of the core under the suture `i`. -/
def sutureParam (i : Fin 2) : ℝ := if i = 0 then 0 else Real.pi

/-- The parameter of the core under the point at height `t` of the annulus `i`. -/
def annulusParam (i : Fin 2) (t : ℝ) : ℝ := sutureParam i + sideSign i * Real.arctan t

/-- The cosine of the parameter of an annulus point. -/
theorem cos_annulusParam (i : Fin 2) (t : ℝ) :
    Real.cos (annulusParam i t) = sideSign i * Real.cos (Real.arctan t) := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    simp [annulusParam, sutureParam, sideSign, Real.cos_add]

/-- The sine of the parameter of an annulus point. -/
theorem sin_annulusParam (i : Fin 2) (t : ℝ) :
    Real.sin (annulusParam i t) = Real.sin (Real.arctan t) := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    simp [annulusParam, sutureParam, sideSign, Real.sin_add]

/-- The point of the unit circle of the disc over `z` in the annulus `i`: `z̄` or `z`. -/
def discPoint (i : Fin 2) (z : ℂ) : ℂ := ⟨z.re, -(sideSign i * z.im)⟩

/-- The map `discPoint` is an involution. -/
theorem discPoint_discPoint (i : Fin 2) (z : ℂ) : discPoint i (discPoint i z) = z := by
  apply Complex.ext <;> simp [discPoint, ← mul_assoc, sideSign_mul_self]

/-- The map `discPoint` preserves the norm. -/
theorem norm_discPoint (i : Fin 2) (z : ℂ) : ‖discPoint i z‖ = ‖z‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
  congr 1
  simp only [discPoint, neg_sq, mul_pow, sq (sideSign i), sideSign_mul_self, one_mul]

/-- The map `discPoint` is smooth. -/
theorem contDiff_discPoint (i : Fin 2) : ContDiff ℝ ∞ (discPoint i) :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    (Complex.reCLM.contDiff.prodMk (contDiff_const.mul Complex.imCLM.contDiff).neg)

/-- The parameters of the point of height `t` over `z` in the annulus `i`. -/
def collarParam (i : Fin 2) (p : Circle × ℝ) : ℝ × ℂ := (annulusParam i p.2, discPoint i p.1)

/-- The annuli lie over the unit circle of the disc. -/
theorem norm_collarParam (i : Fin 2) (p : Circle × ℝ) : ‖(collarParam i p).2‖ = 1 :=
  (norm_discPoint i _).trans (Circle.norm_coe _)

/-- The parameters of the collar depend smoothly on the point. -/
theorem contMDiff_collarParam (i : Fin 2) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℂ) ∞ (collarParam i) :=
  ((contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)).contMDiff.comp
      contMDiff_snd).prodMk_space
    ((contDiff_discPoint i).contMDiff.comp (contMDiff_coe_sphere.comp contMDiff_fst))

/-- The collar of the annulus `i`. -/
def collar (i : Fin 2) (p : Circle × ℝ) : Shell T :=
  (⟨T 0 (collarParam i p), (mem_exterior_iff T _).2
    ((levelFn_eq_zero_iff T _).2 ⟨_, _, norm_collarParam i p, rfl⟩).ge⟩ : ↥T.exterior)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A collar point in the ambient manifold. -/
theorem val_collar (i : Fin 2) (p : Circle × ℝ) :
    (collar (T := T) i p).val = T 0 (annulusParam i p.2, discPoint i p.1) := rfl

/-- The collars lie in the boundary. -/
theorem collar_mem_boundary (i : Fin 2) (p : Circle × ℝ) :
    collar i p ∈ (𝓡∂ 3).boundary (Shell T) :=
  (Shell.mem_boundary_iff _).2 ((levelFn_eq_zero_iff T _).2 ⟨_, _, norm_collarParam i p, rfl⟩)

/-- The collars are smooth. -/
theorem contMDiff_collar (i : Fin 2) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (collar (T := T) i) :=
  Shell.contMDiff_of_val ((T.contMDiff_self 0).comp (contMDiff_collarParam i))

/-- The sine of the core parameter at a point of the exterior. -/
def heightFn (x : Shell T) : ℝ := ((angleCoord T x.val : Circle) : ℂ).im

/-- The cosine of the core parameter at a point of the exterior. -/
def sideFn (x : Shell T) : ℝ := ((angleCoord T x.val : Circle) : ℂ).re

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The height along a collar. -/
theorem heightFn_collar (i : Fin 2) (p : Circle × ℝ) :
    heightFn (collar (T := T) i p) = Real.sin (Real.arctan p.2) := by
  rw [heightFn, val_collar, angleCoord_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
    sin_annulusParam]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The side function along a collar. -/
theorem sideFn_collar (i : Fin 2) (p : Circle × ℝ) :
    sideFn (collar (T := T) i p) = sideSign i * Real.cos (Real.arctan p.2) := by
  rw [sideFn, val_collar, angleCoord_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    cos_annulusParam]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Each collar lies on its own side. -/
theorem sideSign_mul_sideFn_collar_pos (i : Fin 2) (p : Circle × ℝ) :
    0 < sideSign i * sideFn (collar (T := T) i p) := by
  rw [sideFn_collar, ← mul_assoc, sideSign_mul_self, one_mul]
  exact Real.cos_arctan_pos _

/-- The boundary of the exterior lies in the tube. -/
theorem mem_range_of_boundary {x : Shell T} (hx : x ∈ (𝓡∂ 3).boundary (Shell T)) :
    x.val ∈ range (T 0) := by
  obtain ⟨t, w, -, h⟩ := (levelFn_eq_zero_iff T _).1 ((Shell.mem_boundary_iff x).1 hx)
  exact ⟨(t, w), h⟩

/-- The circle coordinate is continuous at boundary points. -/
theorem continuousAt_angle {x : Shell T} (hx : x ∈ (𝓡∂ 3).boundary (Shell T)) :
    ContinuousAt (fun y : Shell T => ((angleCoord T y.val : Circle) : ℂ)) x :=
  continuous_subtype_val.continuousAt.comp
    ((contMDiffAt_angleCoord T (mem_range_of_boundary hx)).continuousAt.comp
      Shell.contMDiff_val.continuous.continuousAt)

/-- A point of the boundary on the side of the annulus `i` lies on it, at the height given by
the tangent of its parameter. -/
theorem exists_collar_eq {x : Shell T} (hx : x ∈ (𝓡∂ 3).boundary (Shell T)) {i : Fin 2}
    (hi : 0 < sideSign i * sideFn x) : ∃ p, collar i p = x := by
  obtain ⟨θ, w, hw, h⟩ := (levelFn_eq_zero_iff T _).1 ((Shell.mem_boundary_iff x).1 hx)
  have hc : sideFn x = Real.cos θ := by
    rw [sideFn, ← h, angleCoord_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rw [hc] at hi
  set φ := Real.arcsin (Real.sin θ)
  have hcos : Real.cos φ = sideSign i * Real.cos θ := by
    rw [Real.cos_arcsin, ← Real.cos_sq', Real.sqrt_sq_eq_abs,
      show Real.cos θ = sideSign i * (sideSign i * Real.cos θ) by
        rw [← mul_assoc, sideSign_mul_self, one_mul], abs_mul]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      simp [sideSign] at hi ⊢ <;>
      exact hi.le
  have hsin : Real.sin φ = Real.sin θ :=
    Real.sin_arcsin (Real.neg_one_le_sin θ) (Real.sin_le_one θ)
  have hmem : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    refine ⟨lt_of_le_of_ne (Real.neg_pi_div_two_le_arcsin _) fun e => ?_,
      lt_of_le_of_ne (Real.arcsin_le_pi_div_two _) fun e => ?_⟩
    · rw [← show (-(Real.pi / 2)) = φ from e] at hcos
      simp only [Real.cos_neg, Real.cos_pi_div_two] at hcos
      linarith
    · rw [show φ = Real.pi / 2 from e] at hcos
      simp only [Real.cos_pi_div_two] at hcos
      linarith
  obtain ⟨z, hz⟩ : ∃ z : Circle, (z : ℂ) = discPoint i w :=
    ⟨⟨discPoint i w, by simp [Submonoid.unitSphere, norm_discPoint, hw]⟩, rfl⟩
  refine ⟨(z, Real.tan φ), Subtype.ext ?_⟩
  show T 0 (annulusParam i (Real.tan φ), discPoint i z) = x.val
  rw [← h, hz, discPoint_discPoint, T.apply_eq_iff]
  have hat : Real.arctan (Real.tan φ) = φ := Real.arctan_tan hmem.1 hmem.2
  have hexp : Circle.exp (annulusParam i (Real.tan φ)) = Circle.exp θ := by
    refine Circle.ext (Complex.ext ?_ ?_)
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_annulusParam, hat, hcos, ← mul_assoc,
        sideSign_mul_self, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_annulusParam, hat, hsin, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_im]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
  exact ⟨rfl, rfl, m, by linarith⟩

/-- The collars are embeddings. -/
theorem isEmbedding_collar (i : Fin 2) : IsEmbedding (collar (T := T) i) := by
  let U : Set (Shell T) :=
    {x | x ∈ (𝓡∂ 3).boundary (Shell T) ∧ ‖discCoord T x.val‖ = 1 ∧ 0 < sideSign i * sideFn x}
  have hmem : ∀ p, collar i p ∈ U := fun p => ⟨collar_mem_boundary i p,
    by rw [val_collar, discCoord_apply]; exact norm_collarParam i p,
    sideSign_mul_sideFn_collar_pos i p⟩
  let f : Circle × ℝ → U := fun p => ⟨collar i p, hmem p⟩
  let g : U → Circle × ℝ := fun x =>
    (⟨discPoint i (discCoord T x.1.val), by
        simp [Submonoid.unitSphere, norm_discPoint, x.2.2.1]⟩,
      sideSign i * (heightFn x.1 / sideFn x.1))
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have ha : ContinuousAt (fun y : U => ((angleCoord T y.1.val : Circle) : ℂ)) x :=
      (continuousAt_angle x.2.1).comp continuous_subtype_val.continuousAt
    have hv : ContinuousAt (fun y : U => y.1.val) x :=
      (Shell.contMDiff_val.continuous.comp continuous_subtype_val).continuousAt
    have hd : ContinuousAt (fun y : U => discCoord T y.1.val) x :=
      (contMDiffAt_discCoord T (mem_range_of_boundary x.2.1)).continuousAt.comp
        (f := fun y : U => y.1.val) hv
    refine ContinuousAt.prodMk ?_ ?_
    · exact IsInducing.subtypeVal.continuousAt_iff.2
        ((contDiff_discPoint i).continuous.continuousAt.comp hd)
    · exact continuousAt_const.mul ((Complex.continuous_im.continuousAt.comp ha).div
        (Complex.continuous_re.continuousAt.comp ha)
        fun e => absurd x.2.2.2 (by rw [show sideFn x.1 = 0 from e]; simp))
  have hgf : LeftInverse g f := fun p => by
    refine Prod.ext (Circle.ext ?_) ?_
    · show discPoint i (discCoord T (collar (T := T) i p).val) = p.1
      rw [val_collar, discCoord_apply, discPoint_discPoint]
    · show sideSign i * (heightFn (collar (T := T) i p) / sideFn (collar (T := T) i p)) = p.2
      rw [heightFn_collar, sideFn_collar]
      have h0 := (Real.cos_arctan_pos p.2).ne'
      have e : Real.sin (Real.arctan p.2) = p.2 * Real.cos (Real.arctan p.2) := by
        rw [Real.sin_arctan, Real.cos_arctan]; ring
      rw [e]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
        simp [sideSign, h0, div_neg]
  exact IsEmbedding.subtypeVal.comp
    (IsEmbedding.of_leftInverse hgf hg ((contMDiff_collar i).continuous.subtype_mk hmem))

/-- The sine of `arctan t` is at least `sin (π / 4)` exactly for `1 ≤ t`. -/
theorem sin_pi_div_four_le_iff (t : ℝ) :
    Real.sin (Real.pi / 4) ≤ Real.sin (Real.arctan t) ↔ 1 ≤ t := by
  rw [← Real.arctan_one]
  have h := Real.strictMonoOn_sin.le_iff_le (a := Real.arctan 1) (b := Real.arctan t)
    (Ioo_subset_Icc_self (Real.arctan_mem_Ioo 1)) (Ioo_subset_Icc_self (Real.arctan_mem_Ioo t))
  exact h.trans Real.arctan_strictMono.le_iff_le

/-- The sine of `arctan t` is at most `-sin (π / 4)` exactly for `t ≤ -1`. -/
theorem le_neg_sin_pi_div_four_iff (t : ℝ) :
    Real.sin (Real.arctan t) ≤ -Real.sin (Real.pi / 4) ↔ t ≤ -1 := by
  have h := sin_pi_div_four_le_iff (-t)
  rw [Real.arctan_neg, Real.sin_neg] at h
  constructor
  · intro h'; have := h.1 (by linarith); linarith
  · intro h'; have := h.2 (by linarith); linarith

/-- The boundary of the exterior is closed. -/
theorem isClosed_boundary : IsClosed ((𝓡∂ 3).boundary (Shell T)) := by
  rw [show (𝓡∂ 3).boundary (Shell T) = {x | levelFn T x.val = 0} from
    ext Shell.mem_boundary_iff]
  exact isClosed_eq ((contMDiff_levelFn T).continuous.comp Shell.contMDiff_val.continuous)
    continuous_const

variable [CompactSpace M] {oM : Manifold.Orientation (𝓡 3) M}

variable (T oM) in
/-- The orientation of the exterior. -/
def shellOrientation : Manifold.Orientation (𝓡∂ 3) (Shell T) :=
  oM.comap Shell.val (Shell.contMDiff_val.of_le (by simp)) Shell.bijective_mfderiv_val

omit [CompactSpace M] in
/-- The inclusion preserves orientation. -/
theorem preserves_val : (shellOrientation T oM).Preserves oM Shell.val :=
  Manifold.Orientation.preserves_comap _ _ _ _

omit [CompactSpace M] in
/-- The annuli are positive when the tube preserves orientation. -/
theorem positive_collar (hT : T.PreservesOrientation oM) (i : Fin 2) (z : Circle) (t : ℝ)
    (ν : TangentSpace (𝓡∂ 3) (collar (T := T) i (z, t)))
    (hν : Manifold.IsOutwardPointing (𝓡∂ 3) (collar (T := T) i (z, t)) ν) :
    Sutured.IsPositiveFrame (shellOrientation T oM) (collar i (z, t))
      ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar (T := T) i (z * Circle.exp s, t)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar (T := T) i (z, s)) t (1 : ℝ)] := by
  set θ := annulusParam i t with hθ
  set w := discPoint i (z : ℂ) with hwdef
  have hw : ‖w‖ = 1 := norm_collarParam i (z, t)
  obtain ⟨A, hA, hAo⟩ := hT 0 (θ, w)
  let B := LinearEquiv.ofBijective
    (mfderiv (𝓡∂ 3) (𝓡 3) (Shell.val : Shell T → M) (collar i (z, t))).toLinearMap
    (Shell.bijective_mfderiv_val (collar i (z, t)))
  have hvel : ∀ (c : ℝ → Circle × ℝ) (s₀ : ℝ),
      ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ c → c s₀ = (z, t) → ∀ v : ℝ × ℂ,
      HasDerivAt (fun s => collarParam i (c s)) v s₀ →
      mfderiv (𝓡∂ 3) (𝓡 3) (Shell.val : Shell T → M) (collar i (z, t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s => collar (T := T) i (c s)) s₀ (1 : ℝ)) = A v := by
    intro c s₀ hc h0 v hv
    have h1 := mfderiv_comp (I' := 𝓡∂ 3) (g := (Shell.val : Shell T → M))
      (f := fun s => collar (T := T) i (c s)) s₀
      ((Shell.contMDiff_val _).mdifferentiableAt (by simp))
      ((((contMDiff_collar i).comp hc) _).mdifferentiableAt (by simp))
    have h2 := mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℂ)) (g := T 0) (f := fun s => collarParam i (c s)) s₀
      ((T.contMDiff_self 0 _).mdifferentiableAt (by simp))
      ((((contMDiff_collarParam i).comp hc) _).mdifferentiableAt (by simp))
    have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) (fun s => collarParam i (c s)) s₀ (1 : ℝ) = v := by
      rw [mfderiv_eq_fderiv, hv.hasFDerivAt.fderiv]
      exact one_smul ℝ v
    have hxs : collar (T := T) i (c s₀) = collar i (z, t) := by rw [h0]
    have hps : collarParam i (c s₀) = (θ, w) := by rw [h0]; rfl
    refine Eq.trans ?_ (hA v).symm
    rw [← h3, ← hxs, ← hps]
    exact (DFunLike.congr_fun h1 (1 : ℝ)).symm.trans (DFunLike.congr_fun h2 (1 : ℝ))
  obtain ⟨p₀, hp₀⟩ : ∃ p : ℝ × ℂ, A p = B ν := A.surjective (B ν)
  set p₁ : ℝ × ℂ := (0, -(sideSign i : ℂ) * Complex.I * w)
  set p₂ : ℝ × ℂ := (sideSign i * (1 / (1 + t ^ 2)), 0)
  have hd₁ : HasDerivAt (fun s : ℝ => collarParam i (z * Circle.exp s, t)) p₁ 0 := by
    refine (hasDerivAt_const (0 : ℝ) θ).prodMk ?_
    have e : (fun s : ℝ => discPoint i ((z * Circle.exp s : Circle) : ℂ)) =
        fun s : ℝ => Real.cos s • w + Real.sin s • (-(sideSign i : ℂ) * Complex.I * w) := by
      funext s
      have hz := sideSign_mul_self i
      apply Complex.ext <;>
        simp [discPoint, hwdef, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      · linear_combination (Real.sin s * (z : ℂ).im) * hz
      · ring
    rw [e]
    exact (((Real.hasDerivAt_cos 0).smul_const w).add
      ((Real.hasDerivAt_sin 0).smul_const (-(sideSign i : ℂ) * Complex.I * w))).congr_deriv
        (by simp)
  have hd₂ : HasDerivAt (fun s : ℝ => collarParam i (z, s)) p₂ t :=
    (((Real.hasDerivAt_arctan t).const_mul (sideSign i)).const_add (sutureParam i)).prodMk
      (hasDerivAt_const t w)
  have hu₁ := hvel (fun s => (z * Circle.exp s, t)) 0
    ((contMDiff_const.mul contMDiff_circleExp).prodMk contMDiff_const) (by simp) p₁ hd₁
  have hu₂ := hvel (fun s => (z, s)) t (contMDiff_const.prodMk contMDiff_id) rfl p₂ hd₂
  have hout : w.re * p₀.2.re + w.im * p₀.2.im < 0 :=
    Shell.outward hw (val_collar i (z, t)) hν ((hA p₀).symm.trans hp₀)
  have hdet : 0 < Manifold3.realComplexBasis.det ![p₀, p₁, p₂] := by
    have e : Manifold3.realComplexBasis.det ![p₀, p₁, p₂] =
        (1 / (1 + t ^ 2)) * -(w.re * p₀.2.re + w.im * p₀.2.im) := by
      rw [Basis.det_apply, Matrix.det_fin_three]
      simp [Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
        Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two, p₁, p₂]
      linear_combination (-(w.re * p₀.2.re + w.im * p₀.2.im) * (1 + t ^ 2)⁻¹) *
        sideSign_mul_self i
    rw [e]
    exact mul_pos (by positivity) (neg_pos.2 hout)
  have hli := Manifold3.realComplexBasis.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 hdet.ne')
  let bp : Basis (Fin 3) ℝ (ℝ × ℂ) := Basis.mk hli.1 hli.2.ge
  have hbp : bp.orientation = Manifold3.realComplexBasis.orientation :=
    ((Manifold3.realComplexBasis.orientation_eq_iff_det_pos bp).2
      (by rw [Basis.coe_mk]; exact hdet)).symm
  let bp' := bp.reindex (finCongr Manifold3.finrank_real_prod_complex.symm)
  have hbp' : bp'.orientation = Manifold3.stdOrientationRealComplex := by
    rw [Manifold3.stdOrientationRealComplex_eq, Basis.orientation_reindex,
      Basis.orientation_reindex, hbp]
  let A' : (ℝ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A
  let B' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := B
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ((bp'.map A').reindex (finCongr A'.finrank_eq)).map B'.symm
  refine ⟨b, fun j => ?_, ?_⟩
  · apply B'.injective
    show B' (B'.symm (((bp'.map A').reindex (finCongr A'.finrank_eq)) j)) = _
    rw [LinearEquiv.apply_symm_apply, Basis.reindex_apply, Basis.map_apply, Basis.reindex_apply]
    generalize hk : Fin.cast finrank_euclideanSpace_fin j = k
    have hk' : (finCongr Manifold3.finrank_real_prod_complex.symm).symm
        ((finCongr A'.finrank_eq).symm j) = k := by
      rw [← hk]; rfl
    rw [hk', show bp k = ![p₀, p₁, p₂] k from Basis.mk_apply _ _ _]
    fin_cases k
    · exact hp₀
    · exact hu₁.symm
    · exact hu₂.symm
  · have hb : b.orientation = _root_.Orientation.map _ B'.symm (_root_.Orientation.reindex ℝ
        (EuclideanSpace ℝ (Fin 3)) (finCongr A'.finrank_eq)
          (_root_.Orientation.map _ A' Manifold3.stdOrientationRealComplex)) := by
      rw [Basis.orientation_map, Basis.orientation_reindex, Basis.orientation_map, hbp']
    refine hb.trans ?_
    rw [shellOrientation, Manifold.Orientation.comap_toFun]
    refine congrArg (_root_.Orientation.map _ B'.symm) (hAo.trans ?_)
    show oM.toFun (T 0 (θ, w)) = _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
      (Equiv.refl _) (oM.toFun (T 0 (θ, w)))
    rw [_root_.Orientation.reindex_refl]
    rfl

variable (T oM) in
/-- The exterior of an oriented tube with two meridional sutures. -/
def meridianSutures (hT : T.PreservesOrientation oM) :
    Sutured.SuturedManifold (shellOrientation T oM) where
  numAnnuli := 2
  collar i := ⟨collar i, contMDiff_collar i⟩
  collar_isEmbedding := isEmbedding_collar
  collar_subset i := range_subset_iff.2 (collar_mem_boundary i)
  collar_disjoint := by
    intro i j hij
    refine disjoint_left.2 ?_
    rintro x ⟨p, rfl⟩ ⟨q, hq⟩
    have hp := sideSign_mul_sideFn_collar_pos (T := T) i p
    have hq' := sideSign_mul_sideFn_collar_pos (T := T) j q
    rw [show collar (T := T) j q = collar i p from hq] at hq'
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      first | exact hij rfl | (simp [sideSign] at hp hq'; linarith)
  tori := ∅
  rPlus := (𝓡∂ 3).boundary (Shell T) ∩ heightFn ⁻¹' Ici (Real.sin (Real.pi / 4))
  rMinus := (𝓡∂ 3).boundary (Shell T) ∩ heightFn ⁻¹' Iic (-Real.sin (Real.pi / 4))
  isClosed_tori := isClosed_empty
  isClosed_rPlus := ContinuousOn.preimage_isClosed_of_isClosed
    (fun x hx =>
      (Complex.continuous_im.continuousAt.comp (continuousAt_angle hx)).continuousWithinAt)
    isClosed_boundary isClosed_Ici
  isClosed_rMinus := ContinuousOn.preimage_isClosed_of_isClosed
    (fun x hx =>
      (Complex.continuous_im.continuousAt.comp (continuousAt_angle hx)).continuousWithinAt)
    isClosed_boundary isClosed_Iic
  disjoint_rPlus_rMinus := by
    rw [disjoint_left]
    rintro x ⟨-, h1⟩ ⟨-, h2⟩
    have h := Real.sin_pos_of_pos_of_lt_pi (show 0 < Real.pi / 4 by positivity)
      (by linarith [Real.pi_pos])
    simp only [mem_preimage, mem_Ici, mem_Iic] at h1 h2
    linarith
  disjoint_tori := empty_disjoint _
  disjoint_tori_collar _ := empty_disjoint _
  tori_torus _ h := h.elim
  boundary_eq := by
    ext x
    constructor
    · intro hx
      rcases le_or_gt (Real.sin (Real.pi / 4)) (heightFn x) with h | h
      · exact Or.inl (Or.inl (Or.inl ⟨hx, h⟩))
      rcases le_or_gt (heightFn x) (-Real.sin (Real.pi / 4)) with h' | h'
      · exact Or.inl (Or.inl (Or.inr ⟨hx, h'⟩))
      have hne : sideFn x ≠ 0 := fun e => by
        have h1 := Complex.sq_norm_sub_sq_re ((angleCoord T x.val : Circle) : ℂ)
        rw [Circle.norm_coe, show ((angleCoord T x.val : Circle) : ℂ).re = 0 from e] at h1
        have h2 : heightFn x ^ 2 = 1 := by unfold heightFn; linarith
        have h3 : Real.sin (Real.pi / 4) ≤ 1 := Real.sin_le_one _
        nlinarith
      obtain ⟨i, hi⟩ : ∃ i, 0 < sideSign i * sideFn x := by
        rcases hne.lt_or_gt with e | e
        exacts [⟨1, by simp [sideSign, e]⟩, ⟨0, by simp [sideSign, e]⟩]
      obtain ⟨p, rfl⟩ := exists_collar_eq hx hi
      rw [heightFn_collar] at h h'
      exact Or.inr (mem_iUnion.2 ⟨i, p,
        ⟨not_le.1 fun e => h'.not_ge ((le_neg_sin_pi_div_four_iff _).2 e),
          not_le.1 fun e => h.not_ge ((sin_pi_div_four_le_iff _).2 e)⟩, rfl⟩)
    · rintro (((h | h) | h) | h)
      exacts [h.1, h.1, h.elim, by
        obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
        exact collar_mem_boundary i p]
  mem_rPlus_iff i p := by
    show collar i p ∈ (𝓡∂ 3).boundary (Shell T) ∧ _ ≤ heightFn (collar (T := T) i p) ↔ _
    rw [and_iff_right (collar_mem_boundary i p), heightFn_collar, sin_pi_div_four_le_iff]
  mem_rMinus_iff i p := by
    show collar i p ∈ (𝓡∂ 3).boundary (Shell T) ∧ heightFn (collar (T := T) i p) ≤ _ ↔ _
    rw [and_iff_right (collar_mem_boundary i p), heightFn_collar, le_neg_sin_pi_div_four_iff]
  positive := positive_collar hT

/-- The suture `i` is the meridian over its parameter of the core. -/
theorem image_suture (hT : T.PreservesOrientation oM) (i : Fin 2) :
    Shell.val '' range ((meridianSutures T oM hT).suture i) =
      T 0 '' ({sutureParam i} ×ˢ Metric.sphere (0 : ℂ) 1) := by
  have h0 : ∀ z : Circle, (collar (T := T) i (z, 0)).val = T 0 (sutureParam i, discPoint i z) :=
    fun z => by simp [val_collar, annulusParam]
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨(sutureParam i, discPoint i z),
      ⟨mem_singleton _, mem_sphere_zero_iff_norm.2 (norm_collarParam i (z, 0))⟩, (h0 z).symm⟩
  · rintro _ ⟨⟨a, w⟩, ⟨rfl, hw⟩, rfl⟩
    refine ⟨_, ⟨⟨discPoint i w, ?_⟩, rfl⟩, ?_⟩
    · simp [Submonoid.unitSphere, norm_discPoint, mem_sphere_zero_iff_norm.1 hw]
    · exact (h0 _).trans (by simp [discPoint_discPoint])

/-- Every knot of the 3-sphere has an oriented tube. -/
theorem exists_orientedTube
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ T : Knot.Tube K, T.PreservesOrientation (Manifold.sphereOrientation 3) := by
  obtain ⟨T⟩ := Knot.Tube.nonempty_sphere K
  obtain ⟨T', h, -⟩ := T.exists_preservesOrientation_eq
  exact ⟨T', h⟩

end GaugeAnalysis.KnotExterior

end

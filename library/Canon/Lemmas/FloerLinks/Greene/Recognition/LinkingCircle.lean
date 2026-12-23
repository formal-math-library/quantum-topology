/-
Linking numbers with knots from windings around another knot, and around great circles.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.LinkingGauss
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Winding
import Canon.Lemmas.Knot.SphereTubeOrientation
import Canon.Lemmas.Knot.StereographicParallel

/-!
# Linking with great circles

The linking number is symmetric, so the winding of a knot around another knot gives the linking
of the second with the first.  The great circle `z = A w` of `ℂ²` has the tube
`(t, v) ↦ (A e^{it} + v, e^{it})`, normalised, on which `z - A w` turns once along the meridian,
so the phase of `z - A w` reads the linking with it.

## Main results

* `FloerLinks.Greene.hasLinking_of_hasWinding`: the symmetry.
* `FloerLinks.Greene.lineCircle`, `FloerLinks.Greene.lineAngle`: the circle and the phase.
* `FloerLinks.Greene.hasLinking_lineCircle`: linking with it from the winding of the phase.
* `FloerLinks.Greene.ne_spherePole_of_mem_sides`: knots of the surface miss the pole.
-/

open Metric Set Manifold3 Manifold3.TunnelFilling Manifold3.TunnelOne
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerLinks.Greene

open Knot.SphereTunnel (S3)

/-- **Linking is symmetric.** If a circle map of the complement of `j` which winds once on the
meridian of a positive tube winds `d` times on `k`, then `j` links `k` as often. -/
theorem hasLinking_of_hasWinding {k j : Knot.Link (𝓡 3) S3 1}
    (hk : ∀ t, k 0 t ≠ Knot.spherePole) (hj : ∀ t, j 0 t ≠ Knot.spherePole)
    (hkj : ∀ s, k 0 s ∉ j.carrier) {U : Knot.Tube j}
    (hU : U.PreservesOrientation (Manifold.sphereOrientation 3)) {Θ : C(j.complement, Circle)}
    (hΘ : ∀ μ : ℝ → j.complement,
      (∀ t, (μ t : S3) = U 0 (0, Complex.exp ((t : ℂ) * Complex.I))) →
        HasWinding (fun t => Θ (μ t)) 1)
    {d : ℤ} (hd : HasWinding (fun s => Θ ⟨k 0 s, hkj s⟩) d) :
    HasLinking k (j 0) d := by
  obtain ⟨k', hk', -⟩ := Knot.Link.exists_toSphere_eq k fun i t => by
    rw [Subsingleton.elim i 0]; exact hk t
  obtain ⟨j', hj', -⟩ := Knot.Link.exists_toSphere_eq j fun i t => by
    rw [Subsingleton.elim i 0]; exact hj t
  subst hk' hj'
  have hne : ∀ s t, k' 0 s ≠ j' 0 t := fun s t h => hkj s (mem_iUnion.2 ⟨0, t, by
    rw [Knot.Link.toSphere_apply, Knot.Link.toSphere_apply, h]⟩)
  set ℓj := Knot.curveLoop (j' 0) (j'.contDiff 0).continuous (j'.periodic 0)
  set ℓk := Knot.curveLoop (k' 0) (k'.contDiff 0).continuous (k'.periodic 0)
  have hℓj : ∀ z, ℓj z ∉ range (k' 0) := fun z ⟨s, hs⟩ => by
    obtain ⟨t, rfl⟩ := Knot.exists_exp_eq z
    rw [Knot.curveLoop_exp] at hs
    exact hne s t hs
  have hℓk : ∀ z, ℓk z ∉ range (j' 0) := fun z ⟨t, ht⟩ => by
    obtain ⟨s, rfl⟩ := Knot.exists_exp_eq z
    rw [Knot.curveLoop_exp] at ht
    exact hne s t ht.symm
  have h1 := hasLinking_linkingWith ℓk hℓk U hU Θ hΘ (fun s => ⟨_, hkj s⟩) fun s => by
    simp [ℓk, Knot.curveLoop_exp]
  have h2 := hasLinking_linkingWith ℓj hℓj
  rw [hd.unique h1, ← Knot.linkingWith_symm _ (k'.periodic 0)
    ((j'.contDiff 0).of_le (by simp)) (j'.periodic 0) ℓk ℓj hℓj hℓk
    (Knot.curveLoop_exp _ _ _) (Knot.curveLoop_exp _ _ _)]
  have e : j'.toSphere 0 = fun t => Knot.stereoInv (ℓj (Circle.exp t)) := funext fun t => by
    simp [ℓj, Knot.curveLoop_exp]
  rw [e]
  exact h2

/-! ### The great circle `z = A w` -/

/-- The plane vector of the tube of the circle. -/
def lineVec (A : ℂ) (p : ℝ × ℂ) : ℝ × ℝ :=
  Complex.equivRealProd (A * Complex.exp (p.1 * Complex.I) + p.2)

/-- The tube of the circle, in the ambient space. -/
def linePoint (A : ℂ) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  windingPoint 1 (lineVec A p) p.1

/-- The coordinate `z - A w`. -/
def lineCoord (A : ℂ) (y : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  Knot.SphereTube.zCoord y - A * Knot.SphereTube.wCoord y

/-- The tube is smooth. -/
theorem contDiff_linePoint (A : ℂ) : ContDiff ℝ ∞ (linePoint A) := by
  refine contDiff_windingPoint 1 (Complex.equivRealProdCLM.contDiff.comp ?_) contDiff_fst
  exact (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
    contDiff_const).cexp).add contDiff_snd

/-- The two complex coordinates of the tube. -/
theorem coords_linePoint (A : ℂ) (p : ℝ × ℂ) : ∃ c : ℝ, 0 < c ∧
    Knot.SphereTube.wCoord (linePoint A p) = c • Complex.exp (p.1 * Complex.I) ∧
    lineCoord A (linePoint A p) = c • p.2 := by
  refine ⟨(√((lineVec A p).1 ^ 2 + (lineVec A p).2 ^ 2 + 1))⁻¹,
    inv_pos.2 (Real.sqrt_pos.2 (by positivity)), ?_, ?_⟩ <;>
  · apply Complex.ext <;>
      simp [lineCoord, linePoint, windingPoint, doubledPoint, doubledVec, lineVec,
        Knot.SphereTube.zCoord, Knot.SphereTube.wCoord,
        show (2 : ℝ) * (p.1 / 2) = p.1 by ring] <;> ring

/-- The tube lies on the sphere. -/
theorem linePoint_mem (A : ℂ) (p : ℝ × ℂ) :
    linePoint A p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  windingPoint_mem _ _ _

/-- The tube is injective up to the period. -/
theorem linePoint_injective (A : ℂ) {p q : ℝ × ℂ} (h : linePoint A p = linePoint A q) :
    p.2 = q.2 ∧ ∃ m : ℤ, p.1 - q.1 = m * (2 * π) := by
  obtain ⟨hW, hc, hs⟩ := doubledPoint_eq h
  have e : ∀ t : ℝ, 2 * (((1 : ℕ) : ℝ) * t / 2) = t := fun t => by push_cast; ring
  simp only [e] at hc hs
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  have hexp : Complex.exp (p.1 * Complex.I) = Complex.exp (q.1 * Complex.I) :=
    Complex.ext (by simpa [Complex.exp_ofReal_mul_I_re] using hc)
      (by simpa [Complex.exp_ofReal_mul_I_im] using hs)
  have hz := Complex.equivRealProd.injective hW
  rw [hexp] at hz
  exact ⟨add_left_cancel hz, m, by rw [hm]; ring⟩

/-- The tube has period `2π`. -/
theorem periodic_linePoint (A : ℂ) (t : ℝ) (v : ℂ) :
    linePoint A (t + 2 * π, v) = linePoint A (t, v) := by
  have h : 2 * ((t + 2 * π) / 2) = 2 * (t / 2) + 2 * π := by ring
  have he : Complex.exp ((t + 2 * π : ℝ) * Complex.I) = Complex.exp (t * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    simp [Complex.exp_two_pi_mul_I]
  simp only [linePoint, lineVec, windingPoint, doubledPoint, doubledVec, he, Nat.cast_one,
    one_mul, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The tube is an immersion. -/
theorem fderiv_linePoint_injective (A : ℂ) (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (linePoint A) p) := by
  let Φ : EuclideanSpace ℝ (Fin 4) → ℝ × ℂ := fun y =>
    ((y 3 * Real.cos p.1 - y 2 * Real.sin p.1) / ‖Knot.SphereTube.wCoord y‖,
      (‖Knot.SphereTube.wCoord y‖)⁻¹ • lineCoord A y)
  have hcomp : Φ ∘ linePoint A = fun q : ℝ × ℂ => (Real.sin (q.1 - p.1), q.2) := by
    funext q
    obtain ⟨c, hc, hw, hz⟩ := coords_linePoint A q
    have hn : ‖Knot.SphereTube.wCoord (linePoint A q)‖ = c := by
      rw [hw, norm_smul, Real.norm_of_nonneg hc.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h2 := congrArg Complex.re hw
    have h3 := congrArg Complex.im hw
    simp [Knot.SphereTube.wCoord, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] at h2 h3
    refine Prod.ext ?_ ?_
    · simp only [Function.comp_apply, Φ, hn, h2, h3, Real.sin_sub]
      field_simp
    · simp only [Function.comp_apply, Φ, hn, hz]
      rw [inv_smul_smul₀ hc.ne']
  obtain ⟨c, hc, hw, -⟩ := coords_linePoint A p
  have hw0 : Knot.SphereTube.wCoord (linePoint A p) ≠ 0 := by
    rw [hw]
    exact smul_ne_zero hc.ne' (Complex.exp_ne_zero _)
  have hn := (Knot.SphereTube.differentiable_wCoord (linePoint A p)).norm ℝ hw0
  have hΦ : DifferentiableAt ℝ Φ (linePoint A p) := by
    refine DifferentiableAt.prodMk ?_ ((hn.inv (norm_ne_zero_iff.2 hw0)).smul ?_)
    · simp only [div_eq_mul_inv]
      exact (((Knot.SphereTube.differentiable_coord 3 _).mul_const _).sub
        ((Knot.SphereTube.differentiable_coord 2 _).mul_const _)).mul
          (hn.inv (norm_ne_zero_iff.2 hw0))
    · exact (Knot.SphereTube.differentiable_zCoord _).sub
        ((Knot.SphereTube.differentiable_wCoord _).const_mul A)
  have hchain := fderiv_comp p hΦ ((contDiff_linePoint A).differentiable (by simp) p)
  rw [hcomp, (Knot.SphereTube.hasFDerivAt_sin_sub p).fderiv] at hchain
  intro v₁ v₂ h
  have := congrArg (fun φ : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) => φ v₁ - φ v₂) hchain
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, h, sub_self] at this
  exact sub_eq_zero.1 this

/-- The tube in the sphere. -/
def lineMap (A : ℂ) : ℝ × ℂ → S3 :=
  Set.codRestrict (linePoint A) _ (linePoint_mem A)

/-- The tube is smooth as a map to the sphere. -/
theorem contMDiff_lineMap (A : ℂ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (lineMap A) :=
  Knot.SphereTube.contMDiff_codRestrict (contDiff_linePoint A) _

/-- The great circle `z = A w`, run once along the angle of `w`. -/
def lineCircle (A : ℂ) : Knot.Link (𝓡 3) S3 1 where
  toFun _ t := lineMap A (t, 0)
  contMDiff' _ := Knot.Tube.contMDiff_comp_curve (contMDiff_lineMap A) contDiff_id contDiff_const
  periodic' _ t := Subtype.ext (periodic_linePoint A t 0)
  mfderiv_ne_zero' _ t :=
    Knot.Tube.mfderiv_comp_ne_zero (contMDiff_lineMap A) (hasDerivAt_id t)
      (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero)
      (Knot.SphereTube.mfderiv_codRestrict_injective (contDiff_linePoint A) _ _
        (fderiv_linePoint_injective A _))
  injective' _ _ _ _ h :=
    ⟨Subsingleton.elim _ _, (linePoint_injective A (congrArg Subtype.val h)).2⟩

/-- Its tube. -/
def lineTube (A : ℂ) : Knot.Tube (lineCircle A) where
  toFun _ p := lineMap A p
  contMDiff' _ := contMDiff_lineMap A
  periodic' _ t v := Subtype.ext (periodic_linePoint A t v)
  mfderiv_injective' _ p :=
    Knot.SphereTube.mfderiv_codRestrict_injective (contDiff_linePoint A) _ _
      (fderiv_linePoint_injective A p)
  injective' i j _ _ _ _ h :=
    ⟨Subsingleton.elim i j, linePoint_injective A (congrArg Subtype.val h)⟩
  core' _ _ := rfl

/-- A point is on the circle exactly where `z = A w`. -/
theorem mem_carrier_lineCircle_iff (A : ℂ) (y : S3) :
    y ∈ (lineCircle A).carrier ↔ lineCoord A y.1 = 0 := by
  constructor
  · intro h
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    obtain ⟨c, -, -, hz⟩ := coords_linePoint A (t, 0)
    exact hz.trans (smul_zero c)
  · intro h
    have hw0 : Knot.SphereTube.wCoord y.1 ≠ 0 := fun hw => by
      rw [lineCoord, hw, mul_zero, sub_zero] at h
      have hs := EuclideanSpace.real_norm_sq_eq y.1
      have a := congrArg Complex.re h
      have b := congrArg Complex.im h
      have c := congrArg Complex.re hw
      have d := congrArg Complex.im hw
      simp [Knot.SphereTube.zCoord, Knot.SphereTube.wCoord] at a b c d
      rw [norm_eq_of_mem_sphere, Fin.sum_univ_four, a, b, c, d] at hs
      norm_num at hs
    set t := Complex.arg (Knot.SphereTube.wCoord y.1)
    refine mem_iUnion.2 ⟨0, t, ?_⟩
    obtain ⟨c, hc, hw, hz⟩ := coords_linePoint A (t, 0)
    rw [smul_zero] at hz
    set r := ‖Knot.SphereTube.wCoord y.1‖ with hr
    have hr0 : 0 < r := norm_pos_iff.2 hw0
    have hy : y.1 = (r / c) • linePoint A (t, 0) := by
      have e1 : Knot.SphereTube.wCoord y.1 =
          (r / c) • Knot.SphereTube.wCoord (linePoint A (t, 0)) := by
        rw [hw, smul_smul, div_mul_cancel₀ _ hc.ne', Complex.real_smul]
        exact (Complex.norm_mul_exp_arg_mul_I _).symm
      have e2 : Knot.SphereTube.zCoord y.1 =
          (r / c) • Knot.SphereTube.zCoord (linePoint A (t, 0)) := by
        rw [sub_eq_zero.1 h, sub_eq_zero.1 hz, e1, mul_smul_comm]
      have a := congrArg Complex.re e2
      have b := congrArg Complex.im e2
      have p := congrArg Complex.re e1
      have q := congrArg Complex.im e1
      simp [Knot.SphereTube.zCoord, Knot.SphereTube.wCoord] at a b p q
      ext i
      fin_cases i <;> simp [a, b, p, q]
    have h1 : r / c = 1 := by
      have := congrArg norm hy
      rw [norm_eq_of_mem_sphere, norm_smul, norm_eq_of_mem_sphere ⟨_, linePoint_mem A _⟩,
        mul_one, Real.norm_of_nonneg (div_pos hr0 hc).le] at this
      exact this.symm
    exact Subtype.ext ((hy.trans (by rw [h1, one_smul]; rfl)).symm)

/-- The phase of `z - A w` off the circle. -/
def lineAngle (A : ℂ) : C((lineCircle A).complement, Circle) where
  toFun y := ⟨(‖lineCoord A y.1.1‖ : ℂ)⁻¹ * lineCoord A y.1.1, mem_sphere_zero_iff_norm.2 <| by
    rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀]
    exact norm_ne_zero_iff.2 fun h => y.2 ((mem_carrier_lineCircle_iff A _).2 h)⟩
  continuous_toFun := by
    have hc : Continuous fun y : (lineCircle A).complement => lineCoord A y.1.1 :=
      ((Knot.SphereTube.differentiable_zCoord.continuous.sub
        (continuous_const.mul Knot.SphereTube.differentiable_wCoord.continuous)).comp
          (continuous_subtype_val.comp continuous_subtype_val))
    exact Continuous.subtype_mk (((Complex.continuous_ofReal.comp hc.norm).inv₀ fun y =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h =>
        y.2 ((mem_carrier_lineCircle_iff A _).2 h))).mul hc) _

/-- The tube is positive. -/
theorem preservesOrientation_lineTube (A : ℂ) :
    (lineTube A).PreservesOrientation (Manifold.sphereOrientation 3) := by
  refine (Knot.Tube.preservesOrientation_sphere_iff_forall_exists _).2 fun i => ⟨(0, 0), ?_⟩
  show 0 < (Matrix.of fun (a b : Fin 4) => (![linePoint A (0, 0),
    fderiv ℝ (linePoint A) (0, 0) (1, 0), fderiv ℝ (linePoint A) (0, 0) (0, 1),
    fderiv ℝ (linePoint A) (0, 0) (0, Complex.I)] a) b).det
  set N : ℝ × ℂ → ℝ := fun p => (√((lineVec A p).1 ^ 2 + (lineVec A p).2 ^ 2 + 1))⁻¹ with hN
  let f : ℝ × ℂ → Fin 4 → ℝ := fun p => ![(A * Complex.exp (p.1 * Complex.I) + p.2).re,
    (A * Complex.exp (p.1 * Complex.I) + p.2).im, Real.cos p.1, Real.sin p.1]
  have hpt : ∀ p i, linePoint A p i = N p * f p i := fun p i => by
    fin_cases i <;> simp [linePoint, windingPoint, doubledPoint, doubledVec, lineVec, N, f,
      show (2 : ℝ) * (p.1 / 2) = p.1 by ring]
  have hNd : DifferentiableAt ℝ N (0, 0) := by
    have h1 : Differentiable ℝ (lineVec A) :=
      Complex.equivRealProdCLM.differentiable.comp (((differentiable_const A).mul
        ((Complex.ofRealCLM.differentiable.comp differentiable_fst).mul_const _).cexp).add
          differentiable_snd)
    exact (DifferentiableAt.sqrt (f := fun p => (lineVec A p).1 ^ 2 + (lineVec A p).2 ^ 2 + 1)
      (by fun_prop) (by positivity)).inv (Real.sqrt_pos.2 (by positivity)).ne'
  have hd : ∀ (v : ℝ × ℂ) (g : Fin 4 → ℝ), (∀ i, HasDerivAt (fun s : ℝ => f (s • v) i) (g i) 0) →
      ∃ c : ℝ, ∀ i, fderiv ℝ (linePoint A) (0, 0) v i = c * f (0, 0) i + N (0, 0) * g i := by
    intro v g hg
    have hNl : HasDerivAt (fun s : ℝ => N (s • v)) (fderiv ℝ N (0, 0) v) 0 := by
      have hl : HasDerivAt (fun s : ℝ => s • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      exact (show HasFDerivAt N (fderiv ℝ N (0, 0)) ((0 : ℝ) • v) by
        rw [zero_smul]; exact hNd.hasFDerivAt).comp_hasDerivAt 0 hl
    refine ⟨fderiv ℝ N (0, 0) v, fun i => ?_⟩
    have h := Knot.SphereTube.hasDerivAt_line
      ((contDiff_linePoint A).differentiable (by simp) ((0 : ℝ), (0 : ℂ))) v i
    simp only [show ((0 : ℝ), (0 : ℂ)) = (0 : ℝ × ℂ) from rfl, zero_add, hpt] at h
    have h' := hNl.mul (hg i)
    rw [zero_smul] at h'
    exact h.unique h'
  have hexp : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
  obtain ⟨c₁, h₁⟩ := hd (1, 0) ![-A.im, A.re, 0, 1] fun i => by
    have h := hexp.const_mul A
    fin_cases i
    · simpa [f, Function.comp_def, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
    · simpa [f, Function.comp_def, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h
    · simpa [f] using (hasDerivAt_id (0 : ℝ)).cos
    · simpa [f] using (hasDerivAt_id (0 : ℝ)).sin
  obtain ⟨c₂, h₂⟩ := hd (0, 1) ![1, 0, 0, 0] fun i => by
    fin_cases i
    · simpa [f] using (hasDerivAt_id (0 : ℝ)).const_add A.re
    all_goals simpa [f] using hasDerivAt_const (0 : ℝ) _
  obtain ⟨c₃, h₃⟩ := hd (0, Complex.I) ![0, 1, 0, 0] fun i => by
    fin_cases i
    · simpa [f] using hasDerivAt_const (0 : ℝ) _
    · simpa [f] using (hasDerivAt_id (0 : ℝ)).const_add A.im
    all_goals simpa [f] using hasDerivAt_const (0 : ℝ) _
  rw [Knot.Tube.det_rows]
  simp only [h₁, h₂, h₃, hpt]
  simp [f]
  have : 0 < N (0, 0) := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  nlinarith [pow_pos this 4]

/-- The phase winds once on the meridian. -/
theorem lineAngle_meridian (A : ℂ) (μ : ℝ → (lineCircle A).complement)
    (hμ : ∀ t, (μ t : S3) = lineTube A 0 (0, Complex.exp ((t : ℂ) * Complex.I))) :
    HasWinding (fun t => lineAngle A (μ t)) 1 := by
  refine ⟨id, continuous_id, fun t => Subtype.ext ?_, by simp⟩
  obtain ⟨c, hc, -, hz⟩ := coords_linePoint A (0, Complex.exp ((t : ℂ) * Complex.I))
  have h : lineCoord A (μ t).1.1 = c • Complex.exp ((t : ℂ) * Complex.I) := by rw [hμ t]; exact hz
  show (Circle.exp t : ℂ) = (‖lineCoord A (μ t).1.1‖ : ℂ)⁻¹ * _
  rw [h, norm_smul, Real.norm_of_nonneg hc.le, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.real_smul, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hc.ne'), one_mul,
    Circle.coe_exp]

/-- The circle misses the pole. -/
theorem lineCircle_ne_spherePole {A : ℂ} (hA : A ≠ 0) (t : ℝ) :
    lineCircle A 0 t ≠ Knot.spherePole := fun h => by
  have h' := (mem_carrier_lineCircle_iff A Knot.spherePole).1 (mem_iUnion.2 ⟨0, t, h⟩)
  have e : Knot.SphereTube.zCoord Knot.spherePole.1 = 0 :=
    Complex.ext (by simp [Knot.SphereTube.zCoord, Knot.spherePole])
      (by simp [Knot.SphereTube.zCoord, Knot.spherePole])
  have e' : Knot.SphereTube.wCoord Knot.spherePole.1 = Complex.I :=
    Complex.ext (by simp [Knot.SphereTube.wCoord, Knot.spherePole])
      (by simp [Knot.SphereTube.wCoord, Knot.spherePole])
  rw [lineCoord, e, e', zero_sub, neg_eq_zero] at h'
  exact hA ((mul_eq_zero.1 h').resolve_right Complex.I_ne_zero)

/-- **Linking with a great circle**: the winding of `z - A w` along the knot. -/
theorem hasLinking_lineCircle {k : Knot.Link (𝓡 3) S3 1} {A : ℂ} (hA : A ≠ 0)
    (hk : ∀ t, k 0 t ≠ Knot.spherePole) (hoff : ∀ s, k 0 s ∉ (lineCircle A).carrier) {d : ℤ}
    (hd : HasWinding (fun s => lineAngle A ⟨k 0 s, hoff s⟩) d) :
    HasLinking k (lineCircle A 0) d :=
  hasLinking_of_hasWinding hk (lineCircle_ne_spherePole hA) hoff
    (preservesOrientation_lineTube A) (lineAngle_meridian A) hd

/-- The pole is not on the surface of genus two. -/
theorem ne_spherePole_of_mem_sides {y : S3} (h1 : y ∈ sideOne) : y ≠ Knot.spherePole := by
  rintro rfl
  have hp : Knot.spherePole.1 = doubledPoint (0, 0) (π / 4) := by
    ext i
    fin_cases i <;>
      simp [Knot.spherePole, doubledPoint, doubledVec, show 2 * (π / 4) = π / 2 by ring]
  refine (doubledPoint_mem_compl_sideOne_iff (W := (0, 0)) (by norm_num) hp).2 ⟨by norm_num, ?_⟩ h1
  rw [surfaceHeightSq_eq]
  · norm_num
  · rw [show 2 * (π / 4) = π / 2 by ring, holeDist]
    obtain ⟨hr, hr2, -⟩ := chartRadius_spec
    rw [le_div_iff₀ (pow_pos hr 2), one_mul, Complex.normSq_apply]
    obtain ⟨hc, -⟩ := holeCentre_bounds
    have : (unradial (planeHeight 0 (π / 2))).re = 0 := by
      simp [unradial, planeHeight, Complex.real_smul, Complex.mul_re, Complex.mul_im]
    simp [this]
    nlinarith [mul_self_nonneg (unradial (planeHeight 0 (π / 2))).im]

end FloerLinks.Greene

end

/-
The three-torus as a branched double cover.
-/
import Canon.Lemmas.Manifold.EquationSystem
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Roots
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Pillow

/-!
# The equation of the four fixed circles

## Main definitions

* `FurtherProofs.SkeinTriangle.torusEquation`: an equation of the images of the fixed circles of
  the half turn.
* `FurtherProofs.SkeinTriangle.torusRoot`: its square root on the torus.

## Main results

* `FurtherProofs.SkeinTriangle.isEquation_torusEquation`
* `FurtherProofs.SkeinTriangle.isRootAt_torusFold`: the torus is the branched double cover.
-/

open scoped Manifold ContDiff
open Set Function Manifold Metric

noncomputable section

namespace FurtherProofs.SkeinTriangle

open Orbifold

theorem contMDiff_coe_fst : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y : CircleSphere => (y.1 : ℂ) :=
  contMDiff_circle_coe.comp (contMDiff_fst.comp (Remodel.diffeomorph productChange _).contMDiff)

theorem contMDiff_coe_snd :
    ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : CircleSphere => (y.2 : EuclideanSpace ℝ (Fin 3)) :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  contMDiff_coe_sphere.comp (contMDiff_snd.comp (Remodel.diffeomorph productChange _).contMDiff)

/-- An equation of the images of the four fixed circles. -/
def torusEquation (y : CircleSphere) : ℂ :=
  ((y.2.1 0 : ℂ) + y.2.1 2 * Complex.I) ^ 2 - (y.2.1 1 : ℂ) ^ 2

/-- The vector (cos y sin z, sin y), as a complex number. -/
def rootVector (a b : Circle) : ℂ :=
  ⟨(b : ℂ).im * (a : ℂ).re, (a : ℂ).im⟩

/-- The square root of the equation on the torus. -/
def torusRoot (x : FlatTorus 3) : ℂ :=
  ‖pillowVector (FlatTorus.toPiCircle x 1) (FlatTorus.toPiCircle x 2)‖⁻¹ •
    rootVector (FlatTorus.toPiCircle x 1) (FlatTorus.toPiCircle x 2)

theorem torusRoot_sq (x : FlatTorus 3) : torusRoot x ^ 2 = torusEquation (torusFold x) := by
  have h := coe_direction (pillowVector_ne_zero (FlatTorus.toPiCircle x 1)
    (FlatTorus.toPiCircle x 2))
  have h1 := re_sq_add_im_sq (FlatTorus.toPiCircle x 1)
  have h2 := re_sq_add_im_sq (FlatTorus.toPiCircle x 2)
  simp only [torusEquation, torusFold, pillow, h, torusRoot]
  generalize ‖pillowVector (FlatTorus.toPiCircle x 1) (FlatTorus.toPiCircle x 2)‖⁻¹ = c
  generalize FlatTorus.toPiCircle x 1 = a at *
  generalize FlatTorus.toPiCircle x 2 = b at *
  apply Complex.ext
  · simp [rootVector, pillowVector, sq]
    linear_combination c ^ 2 * (((b : ℂ).im ^ 2 - 1) * h1 + h2)
  · simp [rootVector, pillowVector, sq]
    ring

theorem contMDiff_torusRoot : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ torusRoot := by
  have h (i : Fin 3) := contMDiff_circle_coe.comp (contMDiff_toPiCircle_apply i)
  have hr (i : Fin 3) := Complex.reCLM.contMDiff.comp (h i)
  have hi (i : Fin 3) := Complex.imCLM.contMDiff.comp (h i)
  have h1 (x : FlatTorus 3) := ContMDiffAt.comp x ((contDiffAt_norm ℝ (pillowVector_ne_zero
    (FlatTorus.toPiCircle x 1) (FlatTorus.toPiCircle x 2))).inv
      (norm_ne_zero_iff.2 (pillowVector_ne_zero _ _))).contMDiffAt (contMDiff_pillowVector x)
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x : FlatTorus 3 =>
      rootVector (FlatTorus.toPiCircle x 1) (FlatTorus.toPiCircle x 2) :=
    Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
      (((hi 2).mul (hr 1)).prodMk_space (hi 1))
  exact fun x => ContMDiffAt.smul (h1 x) (h2 x)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Derivatives of functions on the torus along lines. -/
theorem hasDerivAt_comp_line {g : FlatTorus 3 → V} (z v : EuclideanSpace ℝ (Fin 3))
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) g (FlatTorus.proj z)) :
    HasDerivAt (fun t : ℝ => g (FlatTorus.proj (z + t • v)))
      (mfderiv (𝓡 3) 𝓘(ℝ, V) g (FlatTorus.proj z) v) 0 := by
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, V) (g ∘ FlatTorus.proj) z _ := hg.hasMFDerivAt.comp z
    ((FlatTorus.contMDiff_proj 1).mdifferentiableAt one_ne_zero).hasMFDerivAt
  rw [FlatTorus.mfderiv_proj] at h1
  have h2 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1.hasFDerivAt h2 (by simp)

private theorem hasDerivAt_re_im (z v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => (FlatTorus.toPiCircle (FlatTorus.proj (z + t • v)) i : ℂ).re)
        (-(2 * Real.pi * v i *
          (FlatTorus.toPiCircle (FlatTorus.proj (z + (0 : ℝ) • v)) i : ℂ).im)) 0 ∧
      HasDerivAt (fun t : ℝ => (FlatTorus.toPiCircle (FlatTorus.proj (z + t • v)) i : ℂ).im)
        (2 * Real.pi * v i *
          (FlatTorus.toPiCircle (FlatTorus.proj (z + (0 : ℝ) • v)) i : ℂ).re) 0 := by
  simp only [FlatTorus.toPiCircle_proj, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  have h : HasDerivAt (fun t : ℝ => 2 * Real.pi * (z + t • v) i) (2 * Real.pi * v i) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (z i)).const_mul (2 * Real.pi)
  exact ⟨h.cos.congr_deriv (by ring), h.sin.congr_deriv (by ring)⟩

private theorem eq_zero_of_mul_eq {a a' b b' m u v : ℝ} (ha : a ^ 2 + a' ^ 2 = 1)
    (hb : b ^ 2 + b' ^ 2 = 1) (h0 : -(u * a') = m * a) (h1 : -(v * b') = m * b)
    (h2 : u * a * b' + a' * (v * b) = m * (a' * b'))
    (h3 : v * b * a + b' * -(u * a') = m * (b' * a)) (h4 : u * a = m * a') : u = 0 ∧ v = 0 := by
  have hu : u = 0 := by linear_combination -u * ha + a * h4 - a' * h0
  have hm : m = 0 := by linear_combination -m * ha - a * h0 - a' * h4
  subst hu hm
  exact ⟨rfl, by linear_combination -v * hb - b' * h1 - v * b ^ 2 * ha + a * b * h3 + a' * b * h2⟩

private theorem hasDerivAt_zero {z v : EuclideanSpace ℝ (Fin 3)}
    (hv : mfderiv (𝓡 3) (𝓡 3) torusFold (FlatTorus.proj z) v = 0) {G : CircleSphere → V}
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G) :
    HasDerivAt (fun t : ℝ => G (torusFold (FlatTorus.proj (z + t • v)))) 0 0 := by
  refine (hasDerivAt_comp_line (g := G ∘ torusFold) z v
    ((hG.comp contMDiff_torusFold).mdifferentiable (by simp) _)).congr_deriv ?_
  rw [mfderiv_comp _ (hG.mdifferentiable (by simp) _)
    (contMDiff_torusFold.mdifferentiable (by simp) _)]
  exact (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, V) G (torusFold (FlatTorus.proj z))) hv).trans (map_zero _)

private theorem eq_zero_of_mfderiv {z v : EuclideanSpace ℝ (Fin 3)}
    (hv : mfderiv (𝓡 3) (𝓡 3) torusFold (FlatTorus.proj z) v = 0)
    (hv' : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) torusRoot (FlatTorus.proj z) v = 0) : v = 0 := by
  have h2 := hasDerivAt_zero hv contMDiff_coe_fst
  have h3 := hasDerivAt_zero hv contMDiff_coe_snd
  have h4 : HasDerivAt (fun t : ℝ => torusRoot (FlatTorus.proj (z + t • v))) (0 : ℂ) 0 :=
    (hasDerivAt_comp_line z v (contMDiff_torusRoot.mdifferentiable (by simp) _)).congr_deriv hv'
  have h5 (i : Fin 3) := hasDerivAt_re_im z v i
  let P (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
    pillowVector (FlatTorus.toPiCircle (FlatTorus.proj (z + t • v)) 1)
      (FlatTorus.toPiCircle (FlatTorus.proj (z + t • v)) 2)
  let R (t : ℝ) : ℂ := rootVector (FlatTorus.toPiCircle (FlatTorus.proj (z + t • v)) 1)
      (FlatTorus.toPiCircle (FlatTorus.proj (z + t • v)) 2)
  have hP (t : ℝ) : P t ≠ 0 := pillowVector_ne_zero _ _
  obtain ⟨s, hs⟩ : ∃ s, HasDerivAt (fun t => ‖P t‖) s 0 :=
    ⟨_, ((hasDerivAt_comp_line z v (contMDiff_pillowVector.mdifferentiable (by simp)
      _)).differentiableAt.norm ℝ (hP 0)).hasDerivAt⟩
  have h6 : HasDerivAt P ((s * ‖P 0‖⁻¹) • P 0) 0 := by
    refine ((hs.smul h3).congr_of_eventuallyEq (.of_forall fun t =>
      (SphereCone.norm_smul_radial _ (hP t)).symm)).congr_deriv ?_
    rw [smul_zero, zero_add, mul_smul]
    exact congrArg (s • ·) (coe_direction (hP 0))
  have h7 : HasDerivAt R ((s * ‖P 0‖⁻¹) • R 0) 0 := by
    refine ((hs.smul h4).congr_of_eventuallyEq (.of_forall fun t =>
      (smul_inv_smul₀ (norm_ne_zero_iff.2 (hP t)) _).symm)).congr_deriv ?_
    rw [smul_zero, zero_add, mul_smul]
    rfl
  have h8 (i : Fin 3) : HasDerivAt (fun t => P t i) (s * ‖P 0‖⁻¹ * P 0 i) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h6
  have h9 : HasDerivAt (fun t => (R t).re) (s * ‖P 0‖⁻¹ * (R 0).re) 0 :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h7).congr_deriv (by simp)
  have h10 : HasDerivAt (fun t => (R t).im) (s * ‖P 0‖⁻¹ * (R 0).im) 0 :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h7).congr_deriv (by simp)
  have h11 (i : Fin 3) := re_sq_add_im_sq (FlatTorus.toPiCircle
    (FlatTorus.proj (z + (0 : ℝ) • v)) i)
  obtain ⟨h12, h13⟩ := eq_zero_of_mul_eq (h11 1) (h11 2) ((h5 1).1.unique (h8 0))
    ((h5 2).1.unique (h8 1)) (((h5 1).2.mul (h5 2).2).unique (h8 2))
    (((h5 2).2.mul (h5 1).1).unique h9) ((h5 1).2.unique h10)
  have h14 := (h5 0).1.unique
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2).congr_deriv (map_zero _))
  have h15 := (h5 0).2.unique
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2).congr_deriv (map_zero _))
  have h16 : 2 * Real.pi * v 0 = 0 := by linear_combination -(2 * Real.pi * v 0) * h11 0 +
    (FlatTorus.toPiCircle (FlatTorus.proj (z + (0 : ℝ) • v)) 0 : ℂ).re * h15 -
    (FlatTorus.toPiCircle (FlatTorus.proj (z + (0 : ℝ) • v)) 0 : ℂ).im * h14
  have h17 : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  ext i
  fin_cases i
  · exact (mul_eq_zero.1 h16).resolve_left h17
  · exact (mul_eq_zero.1 h12).resolve_left h17
  · exact (mul_eq_zero.1 h13).resolve_left h17

/-- **The torus is the branched double cover** of the product of a circle and a sphere with the
equation. -/
theorem isRootAt_torusFold (x : FlatTorus 3) :
    IsRootAt (𝓡 3) (𝓡 3) torusFold torusEquation torusRoot x where
  eventually_contMDiffAt_proj := .of_forall fun _ => contMDiff_torusFold _
  eventually_contMDiffAt := .of_forall fun _ => contMDiff_torusRoot _
  eventually_sq := .of_forall torusRoot_sq
  eq_zero v hv hv' := by
    obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective x
    exact eq_zero_of_mfderiv hv hv'

theorem contMDiff_torusEquation : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ torusEquation := by
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
      ((v 0 : ℂ) + v 2 * Complex.I) ^ 2 - (v 1 : ℂ) ^ 2 := by
    have h (i : Fin 3) : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => (v i : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact (((h 0).add ((h 2).mul contDiff_const)).pow 2).sub ((h 1).pow 2)
  exact h.contMDiff.comp contMDiff_coe_snd

/-- The corners of the sphere. -/
def corner : Fin 4 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ![pillow 1 1, pillow (-1) 1, pillow 1 (-1), pillow (-1) (-1)]

private theorem im_eq_zero_iff {a : Circle} : (a : ℂ).im = 0 ↔ a = 1 ∨ a = -1 := by
  constructor
  · intro h
    have h1 := re_sq_add_im_sq a
    rw [h, zero_pow two_ne_zero, add_zero, ← one_pow 2, sq_eq_sq_iff_eq_or_eq_neg] at h1
    exact h1.imp (fun h1 => Circle.ext (Complex.ext h1 h)) fun h1 =>
      Circle.ext (Complex.ext h1 (by simpa using h))
  · rintro (rfl | rfl) <;> simp

private theorem rootVector_eq_zero_iff {a b : Circle} :
    rootVector a b = 0 ↔ (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) := by
  rw [← im_eq_zero_iff, ← im_eq_zero_iff, rootVector, Complex.ext_iff]
  change (b : ℂ).im * (a : ℂ).re = 0 ∧ (a : ℂ).im = 0 ↔ _
  refine ⟨fun ⟨h1, h2⟩ => ⟨h2, (mul_eq_zero.1 h1).resolve_right fun h3 => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨by rw [h2, zero_mul], h1⟩⟩
  simpa [h2, h3] using re_sq_add_im_sq a

private theorem torusRoot_eq_zero_iff (x : FlatTorus 3) : torusRoot x = 0 ↔
    (FlatTorus.toPiCircle x 1 = 1 ∨ FlatTorus.toPiCircle x 1 = -1) ∧
      (FlatTorus.toPiCircle x 2 = 1 ∨ FlatTorus.toPiCircle x 2 = -1) := by
  rw [torusRoot, smul_eq_zero_iff_right
    (inv_ne_zero (norm_ne_zero_iff.2 (pillowVector_ne_zero _ _))), rootVector_eq_zero_iff]

/-- The zeros of the equation are the images of the fixed points. -/
theorem torusEquation_torusFold_eq_zero_iff (x : FlatTorus 3) :
    torusEquation (torusFold x) = 0 ↔ torusTurn x = x := by
  have h (a : Circle) : a⁻¹ = a ↔ a = 1 ∨ a = -1 := by
    rw [← im_eq_zero_iff, Circle.ext_iff, Circle.coe_inv_eq_conj, Complex.conj_eq_iff_im]
  rw [← torusRoot_sq, sq_eq_zero_iff, torusRoot_eq_zero_iff, ← h, ← h,
    ← FlatTorus.bijective_toPiCircle.1.eq_iff, toPiCircle_torusTurn]
  simp [funext_iff, Fin.forall_fin_succ]

theorem torusEquation_eq_zero_iff (y : CircleSphere) :
    torusEquation y = 0 ↔ ∃ i, corner i = y.2 := by
  have h (a b c : Circle) : torusEquation (c, pillow a b) = 0 ↔
      (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) := by
    obtain ⟨x, hx⟩ := FlatTorus.bijective_toPiCircle.2 ![c, a, b]
    have h1 : torusFold x = (c, pillow a b) := by simp only [torusFold, hx]; rfl
    rw [← h1, ← torusRoot_sq, sq_eq_zero_iff, torusRoot_eq_zero_iff, hx]
    exact Iff.rfl
  constructor
  · obtain ⟨a, b, h1⟩ := exists_pillow_eq y.2
    intro h2
    rw [show y = (y.1, pillow a b) from Prod.ext rfl h1.symm] at h2
    rcases (h a b y.1).1 h2 with ⟨rfl | rfl, rfl | rfl⟩
    exacts [⟨0, h1⟩, ⟨2, h1⟩, ⟨1, h1⟩, ⟨3, h1⟩]
  · rintro ⟨i, hi⟩
    rw [show y = (y.1, corner i) from Prod.ext rfl hi.symm]
    fin_cases i <;> exact (h _ _ _).2 (by simp)

private theorem hasDerivAt_torusEquation {y : CircleSphere} (hy : torusEquation y = 0) (c : ℂ) :
    ∃ w : EuclideanSpace ℝ (Fin 3), HasDerivAt
      (fun t : ℝ => torusEquation (y.1, direction (y.2.1 + t • w))) c 0 := by
  obtain ⟨z, p, hp⟩ := y
  have hp1 := mem_sphere_zero_iff_norm.1 hp
  have h0 : p 0 ≠ 0 ∧ p 2 = 0 ∧ p 1 ^ 2 = p 0 ^ 2 := by
    have h1 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := sum_sq_eq_one ⟨p, hp⟩
    have h2 : p 0 * p 0 - p 2 * p 2 - p 1 * p 1 = 0 := by
      simpa [torusEquation, sq] using congrArg Complex.re hy
    have h3 : p 0 * p 2 + p 2 * p 0 = 0 := by
      simpa [torusEquation, sq] using congrArg Complex.im hy
    have h4 : p 0 ≠ 0 := fun h4 => by
      rw [h4] at h1 h2
      linarith
    have h5 : p 2 = 0 := (mul_eq_zero.1 (show p 0 * p 2 = 0 by linarith)).resolve_left h4
    exact ⟨h4, h5, by rw [h5] at h2; linarith⟩
  let w : EuclideanSpace ℝ (Fin 3) := !₂[c.re / (2 * p 0), 0, c.im / (2 * p 0)]
  have hw : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have hn : p + (0 : ℝ) • w ≠ 0 := by
    rw [zero_smul, add_zero, ← norm_ne_zero_iff, hp1]
    exact one_ne_zero
  obtain ⟨n, hn'⟩ : ∃ n, HasDerivAt (fun t : ℝ => ‖p + t • w‖⁻¹) n 0 :=
    ⟨_, ((hw.differentiableAt.norm ℝ hn).inv (norm_ne_zero_iff.2 hn)).hasDerivAt⟩
  have h4 (i : Fin 3) : HasDerivAt (fun t : ℝ => (‖p + t • w‖⁻¹ • (p + t • w)) i)
      (w i + n * p i) 0 := by
    have h5 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hn'.smul hw)
    refine h5.congr_deriv ?_
    simp [hp1]
  have h5 := ((((h4 0).ofReal_comp.add ((h4 2).ofReal_comp.mul_const Complex.I)).pow 2).sub
    ((h4 1).ofReal_comp.pow 2))
  refine ⟨w, (h5.congr_of_eventuallyEq ?_).congr_deriv ?_⟩
  · filter_upwards [hw.continuousAt.eventually_ne hn] with t ht
    simp only [torusEquation, coe_direction ht]
    rfl
  · simp [hp1, h0.2.1, w]
    have h6 : (p 1 : ℂ) ^ 2 = (p 0 : ℂ) ^ 2 := by exact_mod_cast h0.2.2
    have h7 : (p 0 : ℂ) ≠ 0 := by exact_mod_cast h0.1
    have h8 := Complex.re_add_im c
    field_simp
    linear_combination h8 - 2 * n * h6

theorem surjective_mfderiv_torusEquation {y : CircleSphere} (hy : torusEquation y = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) torusEquation y) := fun c => by
  obtain ⟨w, hw⟩ := hasDerivAt_torusEquation hy c
  let g (t : ℝ) : CircleSphere := (y.1, direction (y.2.1 + t • w))
  have hv : y.2.1 + (0 : ℝ) • w = y.2.1 := by rw [zero_smul, add_zero]
  have hg0 : g 0 = y := Prod.ext rfl ((congrArg direction hv).trans (SphereCone.radial_coe _ y.2))
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) g 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t : ℝ => direction (y.2.1 + t • w)) 0 :=
      (contMDiffAt_direction (by rw [hv]; exact ne_zero_of_mem_unit_sphere y.2)).comp (0 : ℝ)
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt
    exact ((Remodel.diffeomorph productChange _).symm.contMDiff.contMDiffAt.comp (0 : ℝ)
      (contMDiffAt_const.prodMk h1)).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp (0 : ℝ) (contMDiff_torusEquation.mdifferentiable (by simp) (g 0)) hg
  have h2 := hw.hasFDerivAt.hasMFDerivAt.mfderiv.symm.trans h1
  have h3 : ∃ v, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) torusEquation (g 0) v = c :=
    ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g 0 (1 : ℝ), (congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h2.symm).trans
      (one_smul ℝ c)⟩
  rw [hg0] at h3
  exact h3

theorem isEquation_torusEquation :
    IsEquation (𝓡 3) {y | ∃ i, corner i = y.2} torusEquation where
  contMDiff := contMDiff_torusEquation
  eq_zero_iff := torusEquation_eq_zero_iff
  surjective y hy := surjective_mfderiv_torusEquation ((torusEquation_eq_zero_iff y).2 hy)

end FurtherProofs.SkeinTriangle

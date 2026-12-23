/-
The band joining the second circle of the complex Hopf link to a parallel of the first one.
-/
import Canon.Lemmas.Kirby.HopfTube
import Canon.Lemmas.Kirby.SlideLink

/-!
# A band in the complex Hopf link

In the 3-sphere, the unit sphere of `ℝ⁴ = ℂ²`, the map
`(x, y) ↦ (x e^{-iπy}, e^{iπy(1 - (k + 1)x)}) / √(1 + x²)` of the plane is a chart of a band: on
the unit square it is an embedding, the side `x = 0` lies on the circle `t ↦ (0, e^{it})`, the
second component of the complex Hopf link, and the side `x = 1` lies on the curve
`t ↦ (e^{it}, e^{ikt}) / √2`, the parallel of the first component with respect to the tube
`Kirby.hopfTube k`.  The band does not meet the first component.

The chart is the tube `Kirby.coTubeFun` of the second component composed with the map
`(x, y) ↦ (πy(1 - (k + 1)x), x e^{-iπy})` of the plane into `ℝ × ℂ`.

## Main definitions and results

* `Kirby.hopfBand k`: the chart of the band, a map of the plane into the 3-sphere.
* `Kirby.isBand_hopfBand`: it is a band between the second component of the complex Hopf link
  and the parallel of the first one.
* `Kirby.hopfBand_notMem_range`: the band misses the first component.
-/

open scoped Manifold ContDiff
open Metric Knot.SphereTube Real

noncomputable section

namespace Kirby

/-- The band of the complex Hopf link in the coordinates of the tube of the second component:
the map `(x, y) ↦ (πy(1 - (k + 1)x), x e^{-iπy})`. -/
def hopfBandParam (k : ℤ) (p : ℝ × ℝ) : ℝ × ℂ :=
  (π * p.2 * (1 - (k + 1) * p.1), (p.1 : ℂ) * Complex.exp ((-(π * p.2) : ℝ) * Complex.I))

/-- The band in tube coordinates is a smooth map. -/
theorem contDiff_hopfBandParam (k : ℤ) : ContDiff ℝ ∞ (hopfBandParam k) := by
  unfold hopfBandParam
  refine ContDiff.prodMk (by fun_prop) ?_
  refine (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul ?_
  refine (Complex.contDiff_exp.restrict_scalars ℝ (𝕜' := ℂ)).comp ?_
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => -(π * p.2) := (contDiff_const.mul contDiff_snd).neg
  exact ContDiff.mul (Complex.ofRealCLM.contDiff.comp h) contDiff_const

/-- The derivative of the band in tube coordinates along the first variable. -/
theorem hasDerivAt_hopfBandParam_fst (k : ℤ) (x y : ℝ) :
    HasDerivAt (fun x : ℝ => hopfBandParam k (x, y))
      (π * y * (-(k + 1)), Complex.exp ((-(π * y) : ℝ) * Complex.I)) x := by
  have h1 : HasDerivAt (fun x : ℝ => π * y * (1 - (k + 1) * x)) (π * y * (-(k + 1))) x := by
    have h := (((hasDerivAt_id x).const_mul ((k : ℝ) + 1)).const_sub 1).const_mul (π * y)
    simpa using h
  have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.exp ((-(π * y) : ℝ) * Complex.I))
      (Complex.exp ((-(π * y) : ℝ) * Complex.I)) x := by
    have h := ((hasDerivAt_id x).ofReal_comp).mul_const
      (Complex.exp ((-(π * y) : ℝ) * Complex.I))
    simpa using h
  exact h1.prodMk h2

/-- The derivative of the band in tube coordinates along the second variable. -/
theorem hasDerivAt_hopfBandParam_snd (k : ℤ) (x y : ℝ) :
    HasDerivAt (fun y : ℝ => hopfBandParam k (x, y))
      (π * (1 - (k + 1) * x),
        (x : ℂ) * ((-π) • (Complex.exp ((-(π * y) : ℝ) * Complex.I) * Complex.I))) y := by
  have h1 : HasDerivAt (fun y : ℝ => π * y * (1 - (k + 1) * x)) (π * (1 - (k + 1) * x)) y := by
    have h := (((hasDerivAt_id y).const_mul π).mul_const (1 - ((k : ℝ) + 1) * x))
    simpa using h
  have h3 : HasDerivAt (fun y : ℝ => -(π * y)) (-π) y := by
    have h := (hasDerivAt_id y).const_mul (-π)
    rw [mul_one] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    simp
  have h4 : HasDerivAt (fun y : ℝ => Complex.exp ((-(π * y) : ℝ) * Complex.I))
      ((-π) • (Complex.exp ((-(π * y) : ℝ) * Complex.I) * Complex.I)) y :=
    HasDerivAt.scomp (g₁ := fun θ : ℝ => Complex.exp (θ * Complex.I)) y
      (Knot.Tube.hasDerivAt_cexp_mul_I (-(π * y))) h3
  exact h1.prodMk (h4.const_mul (x : ℂ))

/-- The differential of the band in tube coordinates is injective at every point. -/
theorem fderiv_hopfBandParam_injective (k : ℤ) (p : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (hopfBandParam k) p) := by
  set L := fderiv ℝ (hopfBandParam k) p with hL
  have hq : HasFDerivAt (hopfBandParam k) L p :=
    (((contDiff_hopfBandParam k).differentiable (by simp)) p).hasFDerivAt
  have hℓ₁ : HasDerivAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hℓ₂ : HasDerivAt (fun y : ℝ => (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hq₁ : HasFDerivAt (hopfBandParam k) L ((fun x : ℝ => (x, p.2)) p.1) := hq
  have hq₂ : HasFDerivAt (hopfBandParam k) L ((fun y : ℝ => (p.1, y)) p.2) := hq
  have c₁ : HasDerivAt (fun x : ℝ => hopfBandParam k (x, p.2)) (L ((1 : ℝ), (0 : ℝ))) p.1 :=
    HasFDerivAt.comp_hasDerivAt (l := hopfBandParam k) p.1 hq₁ hℓ₁
  have c₂ : HasDerivAt (fun y : ℝ => hopfBandParam k (p.1, y)) (L ((0 : ℝ), (1 : ℝ))) p.2 :=
    HasFDerivAt.comp_hasDerivAt (l := hopfBandParam k) p.2 hq₂ hℓ₂
  have e₁ : L ((1 : ℝ), (0 : ℝ)) =
      (π * p.2 * (-(k + 1)), Complex.exp ((-(π * p.2) : ℝ) * Complex.I)) :=
    c₁.unique (hasDerivAt_hopfBandParam_fst k p.1 p.2)
  have e₂ : L ((0 : ℝ), (1 : ℝ)) = (π * (1 - (k + 1) * p.1),
      (p.1 : ℂ) * ((-π) • (Complex.exp ((-(π * p.2) : ℝ) * Complex.I) * Complex.I))) :=
    c₂.unique (hasDerivAt_hopfBandParam_snd k p.1 p.2)
  have key : ∀ v : ℝ × ℝ, L v = 0 → v = 0 := by
    intro v hv
    have hdec : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hdec, map_add, map_smul, map_smul, e₁, e₂] at hv
    have h1 := congrArg Prod.fst hv
    have h2 := congrArg Prod.snd hv
    simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.fst_zero, Prod.snd_zero, smul_eq_mul] at h1 h2
    have hE0 : Complex.exp ((-(π * p.2) : ℝ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have h3 : Complex.exp ((-(π * p.2) : ℝ) * Complex.I) *
        ((v.1 : ℂ) + ((-(π * v.2 * p.1) : ℝ) : ℂ) * Complex.I) = 0 := by
      rw [← h2]
      simp only [Complex.real_smul]
      push_cast
      ring
    have h4 := (mul_eq_zero.1 h3).resolve_left hE0
    have h5 : v.1 = 0 := by simpa using congrArg Complex.re h4
    have h6 : π * v.2 * p.1 = 0 := by simpa using congrArg Complex.im h4
    have h7 : v.2 = 0 := by
      rw [h5] at h1
      have h8 : π * v.2 = 0 := by linear_combination h1 + ((k : ℝ) + 1) * h6
      exact (mul_eq_zero.1 h8).resolve_left Real.pi_ne_zero
    exact Prod.ext h5 h7
  intro a b hab
  have h0 : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
  exact sub_eq_zero.1 (key _ h0)

/-- The modulus of the disc coordinate of a point of the band in tube coordinates. -/
theorem norm_hopfBandParam_snd (k : ℤ) (p : ℝ × ℝ) : ‖(hopfBandParam k p).2‖ = |p.1| := by
  unfold hopfBandParam
  rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]

/-- The side `x = 0` of the band in tube coordinates. -/
theorem hopfBandParam_zero (k : ℤ) (y : ℝ) : hopfBandParam k (0, y) = (π * y, 0) := by
  unfold hopfBandParam
  simp

/-- The normalising factor of the tubes depends only on the modulus of the disc coordinate. -/
theorem rho_eq_of_norm_eq {p q : ℝ × ℂ} (h : ‖p.2‖ = ‖q.2‖) : rho p = rho q := by
  unfold rho
  rw [h]

/-- The band of the complex Hopf link, as a map of the plane into `ℝ⁴`:
`(x, y) ↦ (x e^{-iπy}, e^{iπy(1 - (k + 1)x)}) / √(1 + x²)`. -/
def hopfBandFun (k : ℤ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) := coTubeFun (hopfBandParam k p)

/-- The band is a smooth map into `ℝ⁴`. -/
theorem contDiff_hopfBandFun (k : ℤ) : ContDiff ℝ ∞ (hopfBandFun k) :=
  contDiff_coTubeFun.comp (contDiff_hopfBandParam k)

/-- The band lies on the unit sphere. -/
theorem hopfBandFun_mem_sphere (k : ℤ) (p : ℝ × ℝ) :
    hopfBandFun k p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  coTubeFun_mem_sphere _

/-- The differential of the band, as a map into `ℝ⁴`, is injective at every point. -/
theorem fderiv_hopfBandFun_injective (k : ℤ) (p : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (hopfBandFun k) p) := by
  have h1 : HasFDerivAt coTubeFun (fderiv ℝ coTubeFun (hopfBandParam k p)) (hopfBandParam k p) :=
    ((contDiff_coTubeFun.differentiable (by simp)) _).hasFDerivAt
  have h2 : HasFDerivAt (hopfBandParam k) (fderiv ℝ (hopfBandParam k) p) p :=
    (((contDiff_hopfBandParam k).differentiable (by simp)) p).hasFDerivAt
  have h3 : fderiv ℝ (hopfBandFun k) p =
      (fderiv ℝ coTubeFun (hopfBandParam k p)).comp (fderiv ℝ (hopfBandParam k) p) :=
    (h1.comp p h2).fderiv
  rw [h3, ContinuousLinearMap.coe_comp]
  exact (fderiv_coTubeFun_injective _).comp (fderiv_hopfBandParam_injective k p)

/-- A smooth map of a normed space into `ℝ⁴` with values in the unit sphere is smooth as a map
into the sphere. -/
theorem contMDiff_codRestrict_sphere {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → EuclideanSpace ℝ (Fin 4)} (hF : ContDiff ℝ ∞ F)
    (h : ∀ p, F p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ContMDiff 𝓘(ℝ, V) (𝓡 3) ∞
      (Set.codRestrict F (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) h) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact hF.contMDiff.codRestrict_sphere h

/-- If the differential of a smooth map of a normed space into `ℝ⁴` with values in the unit
sphere is injective at a point, so is the differential of the map into the sphere. -/
theorem mfderiv_codRestrict_sphere_injective {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {F : V → EuclideanSpace ℝ (Fin 4)} (hF : ContDiff ℝ ∞ F)
    (h : ∀ p, F p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (p : V)
    (hinj : Function.Injective (fderiv ℝ F p)) :
    Function.Injective (mfderiv 𝓘(ℝ, V) (𝓡 3)
      (Set.codRestrict F (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) h) p) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set G := Set.codRestrict F (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) h with hG
  have hGs : ContMDiff 𝓘(ℝ, V) (𝓡 3) ∞ G := contMDiff_codRestrict_sphere hF h
  have hGd : MDifferentiableAt 𝓘(ℝ, V) (𝓡 3) G p := (hGs.mdifferentiable (by simp)) p
  have hcoe : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (G p) :=
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) (G p)
  have hcomp : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘ G) p
      = (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (G p)).comp
        (mfderiv 𝓘(ℝ, V) (𝓡 3) G p) :=
    mfderiv_comp p hcoe hGd
  have hFG : ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘ G
      = F := by
    funext q
    rfl
  have hmf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) F p = fderiv ℝ F p :=
    mfderiv_eq_fderiv
  rw [hFG, hmf] at hcomp
  have key : ∀ v : V, fderiv ℝ F p v
      = (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (G p))
        ((mfderiv 𝓘(ℝ, V) (𝓡 3) G p) v) := fun v =>
    DFunLike.congr_fun hcomp v
  intro v₁ v₂ hv
  apply hinj
  rw [key v₁, key v₂, hv]

/-- The chart of the band of the complex Hopf link, as a map of the plane into the 3-sphere:
`(x, y) ↦ (x e^{-iπy}, e^{iπy(1 - (k + 1)x)}) / √(1 + x²)`. -/
def hopfBand (k : ℤ) : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Set.codRestrict (hopfBandFun k) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hopfBandFun_mem_sphere k)

/-- The point of `ℝ⁴` underlying a point of the band. -/
theorem coe_hopfBand (k : ℤ) (p : ℝ × ℝ) :
    ((hopfBand k p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      coTubeFun (hopfBandParam k p) := rfl

/-- The chart of the band is a smooth map into the 3-sphere. -/
theorem contMDiff_hopfBand (k : ℤ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (hopfBand k) :=
  contMDiff_codRestrict_sphere (contDiff_hopfBandFun k) (hopfBandFun_mem_sphere k)

/-- The differential of the chart of the band is injective at every point. -/
theorem mfderiv_hopfBand_injective (k : ℤ) (p : ℝ × ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (hopfBand k) p) :=
  mfderiv_codRestrict_sphere_injective (contDiff_hopfBandFun k) (hopfBandFun_mem_sphere k) p
    (fderiv_hopfBandFun_injective k p)

/-- The side `x = 0` of the band runs along the second component of the complex Hopf link. -/
theorem hopfBand_zero (k : ℤ) (y : ℝ) : hopfBand k (0, y) = complexHopf 1 (π * y) := by
  apply Subtype.ext
  rw [coe_hopfBand, hopfBandParam_zero]
  change _ = hopfTubeFun 0 1 (π * y, 0)
  rw [hopfTubeFun_one]
  simp only [OpenPartialHomeomorph.univBall_apply_zero]

/-- The side `x = 1` of the band runs backwards along the parallel of the first component of the
complex Hopf link with respect to the tube `hopfTube k`. -/
theorem hopfBand_one (k : ℤ) (y : ℝ) : hopfBand k (1, y) = hopfTube k 0 (0 - π * y, 1) := by
  apply Subtype.ext
  have hpar : ((hopfTube k 0 (0 - π * y, 1) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = tubeFun k (0 - π * y, 1) := coe_parallel_hopfTube k (0 - π * y)
  rw [coe_hopfBand, hpar]
  have hn : ‖(hopfBandParam k (1, y)).2‖ = ‖((0 - π * y, 1) : ℝ × ℂ).2‖ := by
    rw [norm_hopfBandParam_snd]
    simp
  have hρ : rho (hopfBandParam k (1, y)) = rho ((0 - π * y, 1) : ℝ × ℂ) := rho_eq_of_norm_eq hn
  apply ext_zCoord_wCoord
  · rw [zCoord_coTubeFun, zCoord_tubeFun, hρ]
    congr 1
    simp [hopfBandParam]
  · rw [wCoord_coTubeFun, wCoord_tubeFun, hρ]
    congr 1
    simp only [hopfBandParam, twist, mul_one]
    congr 1
    push_cast
    ring

/-- The chart of the band is injective on the unit square. -/
theorem hopfBand_injOn (k : ℤ) : Set.InjOn (hopfBand k) (Set.Icc (0 : ℝ × ℝ) 1) := by
  intro p hp p' hp' h
  rw [mem_unitSquare] at hp hp'
  have h' : coTubeFun (hopfBandParam k p) = coTubeFun (hopfBandParam k p') :=
    congrArg Subtype.val h
  obtain ⟨h1, m, hm⟩ := coTubeFun_injective h'
  have hx : p.1 = p'.1 := by
    have h2 := congrArg norm h1
    rw [norm_hopfBandParam_snd, norm_hopfBandParam_snd, abs_of_nonneg hp.1.1,
      abs_of_nonneg hp'.1.1] at h2
    exact h2
  have hpi := Real.pi_pos
  have hy : p.2 = p'.2 := by
    rcases eq_or_lt_of_le hp.1.1 with h0 | h0
    · have h0' : p'.1 = 0 := by rw [← hx, ← h0]
      simp only [hopfBandParam, ← h0, h0'] at hm
      have h3 : π * (p.2 - p'.2) = π * (2 * m) := by linarith
      have h4 : p.2 - p'.2 = 2 * m := mul_left_cancel₀ hpi.ne' h3
      have h5 : (m : ℝ) < 1 := by linarith [hp.2.2, hp'.2.1]
      have h6 : (-1 : ℝ) < m := by linarith [hp.2.1, hp'.2.2]
      have h7 : m = 0 := by
        have h8 : m < 1 := by exact_mod_cast h5
        have h9 : -1 < m := by exact_mod_cast h6
        omega
      rw [h7] at h4
      simp only [Int.cast_zero, mul_zero] at h4
      linarith
    · simp only [hopfBandParam] at h1
      rw [hx] at h1
      have hx0 : ((p'.1 : ℝ) : ℂ) ≠ 0 := by
        rw [← hx]
        exact_mod_cast h0.ne'
      have h2 := mul_left_cancel₀ hx0 h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
      have h3 : ((-(π * p.2) : ℝ) : ℂ) * Complex.I =
          ((-(π * p'.2) + n * (2 * π) : ℝ) : ℂ) * Complex.I := by
        rw [hn]
        push_cast
        ring
      have h4 : -(π * p.2) = -(π * p'.2) + n * (2 * π) := by
        exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h3
      have h4' : π * (p'.2 - p.2) = π * (2 * n) := by linarith
      have h4'' : p'.2 - p.2 = 2 * n := mul_left_cancel₀ hpi.ne' h4'
      have h5 : (n : ℝ) < 1 := by linarith [hp'.2.2, hp.2.1]
      have h6 : (-1 : ℝ) < n := by linarith [hp'.2.1, hp.2.2]
      have h7 : n = 0 := by
        have h8 : n < 1 := by exact_mod_cast h5
        have h9 : -1 < n := by exact_mod_cast h6
        omega
      rw [h7] at h4''
      simp only [Int.cast_zero, mul_zero] at h4''
      linarith
  exact Prod.ext hx hy

/-- A point of the band lies on the second component of the complex Hopf link exactly if it lies
on the side `x = 0`. -/
theorem hopfBand_mem_range_one_iff (k : ℤ) (p : ℝ × ℝ) :
    hopfBand k p ∈ Set.range (complexHopf 1) ↔ p.1 = 0 := by
  constructor
  · rintro ⟨t, ht⟩
    have h1 : ((complexHopf 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = coTubeFun (hopfBandParam k p) := congrArg Subtype.val ht
    have h2 : ((complexHopf 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = coTubeFun (t, 0) := by
      change hopfTubeFun 0 1 (t, 0) = _
      rw [hopfTubeFun_one]
      simp only [OpenPartialHomeomorph.univBall_apply_zero]
    rw [h2] at h1
    have h3 := congrArg norm (coTubeFun_injective h1).1
    rw [norm_hopfBandParam_snd] at h3
    simpa using h3.symm
  · intro h0
    have hp : p = (0, p.2) := Prod.ext h0 rfl
    rw [hp, hopfBand_zero]
    exact Set.mem_range_self _

/-- A point of the band on the unit square lies on the parallel of the first component of the
complex Hopf link exactly if it lies on the side `x = 1`. -/
theorem hopfBand_mem_range_parallel_iff (k : ℤ) {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    hopfBand k p ∈ Set.range ((hopfTube k).parallel 0 0) ↔ p.1 = 1 := by
  rw [mem_unitSquare] at hp
  constructor
  · rintro ⟨t, ht⟩
    have h1 : tubeFun k (t, 1) = coTubeFun (hopfBandParam k p) :=
      (coe_parallel_hopfTube k t).symm.trans (congrArg Subtype.val ht)
    have hz : (rho ((t, 1) : ℝ × ℂ))⁻¹ =
        (rho (hopfBandParam k p))⁻¹ * ‖(hopfBandParam k p).2‖ := by
      rw [← norm_zCoord_tubeFun k (t, 1), ← norm_zCoord_coTubeFun, h1]
    have hw : (rho ((t, 1) : ℝ × ℂ))⁻¹ * ‖((t, 1) : ℝ × ℂ).2‖ = (rho (hopfBandParam k p))⁻¹ := by
      rw [← norm_wCoord_tubeFun k (t, 1), ← norm_wCoord_coTubeFun, h1]
    have hpos : 0 < (rho (hopfBandParam k p))⁻¹ := inv_pos.2 (rho_pos _)
    rw [norm_hopfBandParam_snd, abs_of_nonneg hp.1.1] at hz
    simp only [norm_one, mul_one] at hw
    rw [hw] at hz
    have h2 : (rho (hopfBandParam k p))⁻¹ * 1 = (rho (hopfBandParam k p))⁻¹ * p.1 := by
      rw [mul_one]
      exact hz
    exact (mul_left_cancel₀ hpos.ne' h2).symm
  · intro h1
    have hp' : p = (1, p.2) := Prod.ext h1 rfl
    rw [hp', hopfBand_one]
    exact Set.mem_range_self _

/-- The band does not meet the first component of the complex Hopf link. -/
theorem hopfBand_notMem_range (k : ℤ) (p : ℝ × ℝ) : hopfBand k p ∉ Set.range (complexHopf 0) := by
  rintro ⟨t, ht⟩
  have h1 : (!₂[Real.cos t, Real.sin t, 0, 0] : EuclideanSpace ℝ (Fin 4)) =
      coTubeFun (hopfBandParam k p) :=
    (coe_complexHopf_zero t).symm.trans (congrArg Subtype.val ht)
  have h2 : ‖wCoord (coTubeFun (hopfBandParam k p))‖ = 0 := by
    rw [← h1]
    simp [wCoord]
    rfl
  rw [norm_wCoord_coTubeFun] at h2
  exact (inv_pos.2 (rho_pos _)).ne' h2

/-- The chart `hopfBand k` is a band between the second component of the complex Hopf link and
the parallel of the first component with respect to the tube `hopfTube k`. -/
theorem isBand_hopfBand (k : ℤ) :
    IsBand (hopfBand k) (complexHopf.component 1) ((hopfTube k).parallel 0) := by
  refine ⟨contMDiff_hopfBand k, hopfBand_injOn k, fun p _ => mfderiv_hopfBand_injective k p,
    fun p _ => ?_, fun p hp => ?_⟩
  · rw [carrier_knot]
    exact hopfBand_mem_range_one_iff k p
  · rw [carrier_knot]
    exact hopfBand_mem_range_parallel_iff k hp

end Kirby

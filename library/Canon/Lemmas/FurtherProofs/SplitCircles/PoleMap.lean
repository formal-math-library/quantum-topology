/-
The product of the circle with the 2-sphere, with two fibres and small circles.
-/
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Flat
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Point
import Canon.Lemmas.FurtherProofs.SplitCircles.RowBump
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Circles in a row in the product of the circle with the 2-sphere

Two complex functions on the product of the circle with the 2-sphere.  The second one has no zeros,
and the first one vanishes on the two fibres over the poles and on small circles in a row.

## Main definition

* `FurtherProofs.SplitCircles.poleMap g`

## Main results

* `FurtherProofs.SplitCircles.poleMap_fst_eq_zero_iff`: the zeros.
* `FurtherProofs.SplitCircles.isHopfMap_poleMap`: the zeros are simple.
* `FurtherProofs.SplitCircles.exists_isSplitMap_poleMap`: split coordinates.
-/

open Filter Function Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SplitCircles

open SingularCube

/-- The unit sphere of 3-space. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A function which vanishes on the fibres over the poles, changed by the function `g` of an angle
and a height, and the angle. -/
def poleMap (g : ℝ × ℝ → ℝ) (u : Circle × S2) : ℂ × ℂ :=
  let z : ℂ := ⟨u.2.1 1, u.2.1 2⟩
  (z - ‖z‖ * g (Complex.arg u.1, u.2.1 0), u.1)

variable {K : Set ℝ} {r R : ℝ} {g : ℝ × ℝ → ℝ} {u : Circle × S2} {x : EuclideanSpace ℝ (Fin 3)}

/-- The complex coordinate of the sphere that vanishes at the poles. -/
private def poleCoord (u : Circle × S2) : ℂ := ⟨u.2.1 1, u.2.1 2⟩

private theorem contMDiff_poleCoord : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ poleCoord := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  exact (Complex.equivRealProdCLM.symm.contDiff.comp (f := fun n : EuclideanSpace ℝ (Fin 3) =>
    (n 1, n 2)) (by fun_prop)).contMDiff.comp (contMDiff_coe_sphere.comp contMDiff_snd)

private theorem sq_add_norm_poleCoord_sq (u : Circle × S2) :
    u.2.1 0 ^ 2 + ‖poleCoord u‖ ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq u.2.1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at h
  rw [poleCoord, Complex.sq_norm, Complex.normSq_apply]
  linarith

/-- The function vanishes on the fibres over the poles and where `g` is one, on one half of a great
circle of every fibre. -/
theorem poleMap_fst_eq_zero_iff (hg : IsRowBump K r R g) : (poleMap g u).1 = 0 ↔ |u.2.1 0| = 1 ∨
    0 < u.2.1 1 ∧ u.2.1 2 = 0 ∧ g (Complex.arg u.1, u.2.1 0) = 1 := by
  have h1 := sq_add_norm_poleCoord_sq u
  have h2 : ‖poleCoord u‖ ^ 2 = u.2.1 1 * u.2.1 1 + u.2.1 2 * u.2.1 2 := Complex.sq_norm _
  have h3 : (poleMap g u).1 = 0 ↔ u.2.1 1 = ‖poleCoord u‖ * g (Complex.arg u.1, u.2.1 0) ∧
      u.2.1 2 = 0 := by
    rw [poleMap, sub_eq_zero, ← Complex.ofReal_mul, Complex.ext_iff]
    simp [poleCoord]
  rw [h3]
  constructor
  · rintro ⟨h4, h5⟩
    rcases (norm_nonneg (poleCoord u)).eq_or_lt with h6 | h6
    · refine .inl ?_
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
      nlinarith
    · have h7 : u.2.1 1 = ‖poleCoord u‖ := by
        have h8 : 0 ≤ u.2.1 1 := h4 ▸ mul_nonneg h6.le (hg.nonneg _)
        rw [h5, mul_zero, add_zero, ← sq] at h2
        exact ((sq_eq_sq₀ h6.le h8).1 h2).symm
      exact .inr ⟨h7 ▸ h6, h5, mul_left_cancel₀ h6.ne' (h4.symm.trans (h7.trans (mul_one _).symm))⟩
  · rintro (h4 | ⟨h4, h5, h6⟩)
    · rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs] at h4
      have h7 : poleCoord u = 0 := norm_eq_zero.1 (by nlinarith)
      rw [h7, norm_zero, zero_mul]
      exact ⟨congrArg Complex.re h7, congrArg Complex.im h7⟩
    · rw [h5, mul_zero, add_zero, ← sq] at h2
      exact ⟨by rw [h6, mul_one]; exact ((sq_eq_sq₀ (norm_nonneg _) h4.le).1 h2).symm, h5⟩

/-- The points off the poles have coordinates. -/
private theorem exists_isNeckPoint (h : poleCoord u ≠ 0) : ∃ x, IsNeckPoint 1 x u := by
  refine ⟨!₂[u.2.1 0, Complex.arg u.1, Complex.arg (-poleCoord u)], ?_, ?_, ‖poleCoord u‖,
    norm_pos_iff.2 h, ?_⟩
  · simp
  · simp
  · have h1 := Complex.norm_mul_exp_arg_mul_I (-poleCoord u)
    rw [norm_neg] at h1
    rw [Complex.ofReal_one, one_mul]
    exact (neg_eq_iff_eq_neg.2 h1).symm

/-- The functions in the coordinates. -/
private theorem poleMap_eq (hg : ∀ y z, g (y + 2 * Real.pi, z) = g (y, z))
    (h : IsNeckPoint 1 x u) : poleMap g u =
      (-(‖poleCoord u‖ * (Complex.exp (x 2 * Complex.I) + g (x 1, x 0))),
        Complex.exp (x 1 * Complex.I)) := by
  obtain ⟨h1, h2, r, hr, h3⟩ := h
  rw [one_mul] at h1 h2
  rw [Complex.ofReal_one, one_mul] at h3
  have h4 : ‖poleCoord u‖ = r := by
    rw [poleCoord, h3, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hr.le]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (x 1)))
  have h5 : Function.Periodic (fun y => g (y, x 0)) (2 * Real.pi) := fun y => hg y (x 0)
  have h6 : g (Complex.arg u.1, x 0) = g (x 1, x 0) := by
    rw [h1, hm]
    exact h5.int_mul m (x 1)
  refine Prod.ext ?_ (by rw [poleMap, h1, Circle.coe_exp])
  show poleCoord u - ‖poleCoord u‖ * g (Complex.arg u.1, u.2.1 0) = _
  rw [h2, h6, h4, poleCoord, h3]
  ring

/-- Near the poles the functions are the coordinates. -/
private theorem poleMap_eventuallyEq (hg : IsRowBump K r R g) (hR : R < 1) (h : poleCoord u = 0) :
    poleMap g =ᶠ[𝓝 u] fun u => (poleCoord u, (u.1 : ℂ)) := by
  have h1 := sq_add_norm_poleCoord_sq u
  rw [h, norm_zero, zero_pow two_ne_zero, add_zero, ← sq_abs,
    pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero] at h1
  have h2 : Continuous fun u : Circle × S2 => |u.2.1 0| := by fun_prop
  filter_upwards [h2.continuousAt.eventually_const_lt (hR.trans_eq h1.symm)] with v hv
  refine Prod.ext (sub_eq_self.2 ?_) rfl
  rw [hg.eq_zero _ fun c _ => .inr hv.le, Complex.ofReal_zero, mul_zero]

/-- The functions in the coordinates are smooth. -/
private theorem contDiffAt_poleMap_neckPoint (hg : IsRowBump K r R g) (h : |1 * x 0| < 1) :
    ContDiffAt ℝ ∞ (fun x => ‖poleCoord (neckPoint 1 x)‖) x ∧
      poleMap g ∘ neckPoint 1 =ᶠ[𝓝 x] fun x => (-(‖poleCoord (neckPoint 1 x)‖ *
        (Complex.exp (x 2 * Complex.I) + g (x 1, x 0))), Complex.exp (x 1 * Complex.I)) := by
  constructor
  · refine ContDiffAt.norm ℝ (contMDiffAt_iff_contDiffAt.1
      (contMDiff_poleCoord.contMDiffAt.comp x (contMDiffAt_neckPoint h))) ?_
    obtain ⟨-, -, r, hr, h1⟩ := isNeckPoint_neckPoint h
    show (⟨_, _⟩ : ℂ) ≠ 0
    rw [h1]
    exact neg_ne_zero.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _))
  · have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 3) => |1 * x 0| := by fun_prop
    filter_upwards [h1.continuousAt.eventually_lt_const h] with y hy
    exact poleMap_eq hg.add (isNeckPoint_neckPoint hy)

/-- The functions are smooth. -/
private theorem contMDiff_poleMap (hg : IsRowBump K r R g) (hR : R < 1) :
    ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℂ × ℂ) ∞ (poleMap g) := by
  intro u
  by_cases h : poleCoord u = 0
  · exact (contMDiff_poleCoord.prodMk_space
      (Manifold.contMDiff_circle_coe.comp contMDiff_fst)).contMDiffAt.congr_of_eventuallyEq
        (poleMap_eventuallyEq hg hR h)
  obtain ⟨x, hx⟩ := exists_isNeckPoint h
  obtain ⟨h1, rfl⟩ := hx.eq_neckPoint
  refine (isLocalDiffeomorphAt_neckPoint one_ne_zero h1).contMDiffAt_comp_iff.1 ?_
  obtain ⟨h2, h3⟩ := contDiffAt_poleMap_neckPoint hg h1
  have h4 (i : Fin 3) : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) =>
      Complex.exp (x i * Complex.I) := by
    have : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i := by fun_prop
    exact ((Complex.ofRealCLM.contDiff.comp this).mul contDiff_const).cexp
  have h5 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => (g (x 1, x 0) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hg.contDiff.comp (by fun_prop))
  exact (((Complex.ofRealCLM.contDiff.contDiffAt.comp x h2).mul
    ((h4 2).add h5).contDiffAt).neg.prodMk (h4 1).contDiffAt).contMDiffAt.congr_of_eventuallyEq h3

/-- The complex coordinate is a submersion at the poles. -/
private theorem surjective_mfderiv_poleCoord (h : poleCoord u = 0) :
    Surjective (mfderiv ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℂ) poleCoord u) := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2))
  intro w
  have h1 : u.2.1 1 = 0 := congrArg Complex.re h
  have h2 : u.2.1 2 = 0 := congrArg Complex.im h
  obtain ⟨v, hv⟩ := Manifold.exists_mfderiv_comp_coe_sphere_eq (n := 2) L u.2 L.differentiableAt
    (w := !₂[0, w.re, w.im]) (by simp [PiLp.inner_apply, Fin.sum_univ_three, h1, h2])
  refine ⟨(0, v), ?_⟩
  have h3 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (fun n : S2 => L n) u.2 :=
    ((L.contDiff (n := 1)).contMDiff.comp contMDiff_coe_sphere).mdifferentiableAt one_ne_zero
  have h4 := mfderiv_comp u h3 (mdifferentiableAt_snd (I := 𝓡 1))
  rw [mfderiv_snd] at h4
  refine (DFunLike.congr_fun h4 (0, v)).trans (hv.trans ?_)
  rw [L.fderiv]
  rfl

/-- The zeros of the first function are simple. -/
private theorem surjective_mfderiv_poleMap_fst (hg : IsRowBump K r R g) (hR : R < 1)
    (hu : (poleMap g u).1 = 0) :
    Surjective (mfderiv ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℂ) (fun u => (poleMap g u).1) u) := by
  by_cases h : poleCoord u = 0
  · have h1 : (fun u => (poleMap g u).1) =ᶠ[𝓝 u] poleCoord :=
      (poleMap_eventuallyEq hg hR h).mono fun v hv => congrArg Prod.fst hv
    rw [h1.mfderiv_eq]
    exact surjective_mfderiv_poleCoord h
  obtain ⟨x, hx⟩ := exists_isNeckPoint h
  obtain ⟨h1, rfl⟩ := hx.eq_neckPoint
  obtain ⟨h2, h3⟩ := contDiffAt_poleMap_neckPoint hg h1
  have h4 : Complex.exp (x 2 * Complex.I) + g (x 1, x 0) = 0 := by
    rw [poleMap_eq hg.add hx, neg_eq_zero] at hu
    exact (mul_eq_zero.1 hu).resolve_left (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))
  have h5 : g (x 1, x 0) = 1 := by
    have h6 := congrArg norm (eq_neg_of_add_eq_zero_right h4)
    rwa [norm_neg, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg (hg.nonneg _)] at h6
  let P (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  have h6 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) =>
      Complex.exp (x 2 * Complex.I) + g (x 1, x 0)) _ x :=
    (((Complex.ofRealCLM.comp (P 2)).hasFDerivAt.mul_const Complex.I).cexp).add
      (Complex.ofRealCLM.hasFDerivAt.comp x
        ((hg.contDiff.differentiable (by simp) (x 1, x 0)).hasFDerivAt.comp x
          ((P 1).prod (P 0)).hasFDerivAt))
  have h7 := ((h2.differentiableAt (by simp)).hasFDerivAt.smul h6).neg
  rw [h4] at h7
  have h8 : (fun u => (poleMap g u).1) ∘ neckPoint 1 =ᶠ[𝓝 x] _ :=
    h3.mono fun y hy => congrArg Prod.fst hy
  have h9 : MDifferentiableAt ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℂ) (fun u => (poleMap g u).1)
      (neckPoint 1 x) :=
    (contDiff_fst.contMDiff.comp (contMDiff_poleMap hg hR)).mdifferentiableAt (by simp)
  have h10 := mfderiv_comp x h9 ((contMDiffAt_neckPoint h1).mdifferentiableAt (by simp))
  rw [h8.mfderiv_eq, mfderiv_eq_fderiv] at h10
  refine Surjective.of_comp (g := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 1).prod (𝓡 2))
    (neckPoint 1) x) ?_
  rw [← ContinuousLinearMap.coe_comp, ← h10]
  have h11 : Complex.exp (x 2 * Complex.I) = -1 := by
    rw [h5, Complex.ofReal_one] at h4
    exact eq_neg_of_add_eq_zero_left h4
  set a : ℝ := ‖poleCoord (neckPoint 1 x)‖
  have h12 : a ≠ 0 := norm_ne_zero_iff.2 h
  intro w
  obtain ⟨v, hv⟩ := LinearMap.surjective (f := (fderiv ℝ g (x 1, x 0) : ℝ × ℝ →ₗ[ℝ] ℝ))
    (fun h => hg.fderiv_ne_zero _ h5 (ContinuousLinearMap.coe_injective h)) (-(a⁻¹ * w.re))
  have h13 : fderiv ℝ g (x 1, x 0) v = -(a⁻¹ * w.re) := hv
  refine ⟨!₂[v.2, v.1, a⁻¹ * w.im], (DFunLike.congr_fun h7.fderiv _).trans ?_⟩
  refine Complex.ext ?_ ?_ <;> simp [h11, h13, h12, P]

/-- The zeros are simple. -/
theorem isHopfMap_poleMap (hg : IsRowBump K r R g) (hR : R < 1) :
    Orbifold.IsHopfMap ((𝓡 1).prod (𝓡 2)) (poleMap g) where
  contMDiff := contMDiff_poleMap hg hR
  ne_zero u h := Circle.coe_ne_zero u.1 (congrArg Prod.snd h)
  surjective_fst := surjective_mfderiv_poleMap_fst hg hR
  surjective_snd h := (Circle.coe_ne_zero _ h).elim

/-- An increasing function from the line onto an interval, which does not change small numbers. -/
theorem exists_height (hR : 0 ≤ R) (hR' : R < 1) : ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧
    (∀ z, 0 < deriv η z) ∧ range η = Ioo (-1) 1 ∧ ∀ z, |z| ≤ R → η z = z := by
  let A (t : ℝ) : ℝ := 2 / Real.pi * Real.arctan t
  have h0 := Real.pi_pos
  have hA : ContDiff ℝ ∞ A := contDiff_const.mul Real.contDiff_arctan
  have hA' (t : ℝ) : 0 < deriv A t := by
    rw [((Real.hasDerivAt_arctan t).const_mul (2 / Real.pi)).deriv]
    positivity
  have hm : StrictMono A := strictMono_of_deriv_pos hA'
  have hr : range A = Ioo (-1) 1 := by
    ext c
    constructor
    · rintro ⟨t, rfl⟩
      have h1 := Real.neg_pi_div_two_lt_arctan t
      have h2 := Real.arctan_lt_pi_div_two t
      constructor
      · rw [← mul_lt_mul_iff_right₀ (div_pos two_pos h0)] at h1
        exact lt_of_eq_of_lt (by field_simp) h1
      · rw [← mul_lt_mul_iff_right₀ (div_pos two_pos h0)] at h2
        exact lt_of_lt_of_eq h2 (by field_simp)
    · intro hc
      refine ⟨Real.tan (Real.pi / 2 * c), ?_⟩
      show 2 / Real.pi * _ = c
      rw [Real.arctan_tan (by nlinarith [hc.1]) (by nlinarith [hc.2])]
      field_simp
  obtain ⟨t, ht⟩ : (R + 1) / 2 ∈ range A := hr ▸ ⟨by linarith, by linarith⟩
  have hp : R < A (max t (R + 1)) :=
    (by linarith : R < (R + 1) / 2).trans_le (ht.symm.trans_le (hm.monotone (le_max_left _ _)))
  have hp' : R < max t (R + 1) := (lt_add_one R).trans_le (le_max_right _ _)
  generalize max t (R + 1) = p at hp hp'
  obtain ⟨h₁, h1, h2, h3, h4⟩ := RibbonGraphB.exists_smooth_increasing_glue contDiff_id hA
    (fun t => by simp) hA' hp' hp
  obtain ⟨η, h5, h6, h7, h8⟩ := RibbonGraphB.exists_smooth_increasing_glue hA h1 hA' h2
    (neg_lt_neg hp') (by
      rw [h3 _ (by linarith), id_eq]
      show 2 / Real.pi * _ < _
      rwa [Real.arctan_neg, mul_neg, neg_lt_neg_iff])
  have h9 := strictMono_of_deriv_pos h6
  have h10 (z : ℝ) (hz : z ≤ -p) : η z = A z := h7 z hz
  have h11 (z : ℝ) (hz : p ≤ z) : η z = A z := (h8 z (by linarith)).trans (h4 z hz)
  refine ⟨η, h5, h6, hr ▸ Subset.antisymm ?_ ?_, fun z hz => ?_⟩
  · rintro _ ⟨z, rfl⟩
    rw [hr]
    constructor
    · exact (hr ▸ mem_range_self _ : A (min z (-p)) ∈ Ioo (-1 : ℝ) 1).1.trans_le
        ((h10 _ (min_le_right _ _)).symm.trans_le (h9.monotone (min_le_left _ _)))
    · exact (h9.monotone (le_max_left z p)).trans_lt ((h11 _ (le_max_right _ _)).trans_lt
        (hr ▸ mem_range_self _ : A (max z p) ∈ Ioo (-1 : ℝ) 1).2)
  · rintro _ ⟨z, rfl⟩
    exact mem_range_of_exists_le_of_exists_ge h5.continuous
      ⟨min z (-p), (h10 _ (min_le_right _ _)).trans_le (hm.monotone (min_le_left _ _))⟩
      ⟨max z p, (hm.monotone (le_max_left _ _)).trans_eq (h11 _ (le_max_right _ _)).symm⟩
  · rw [h8 z (abs_le.1 hz).1, h3 z (abs_le.1 hz).2, id_eq]

/-- The point with two angles and a height, which the function `η` changes. -/
private def polePoint (η : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : Circle × S2 :=
  neckPoint 1 !₂[η p.2.2, p.2.1, p.1 + Real.pi]

section

variable {η : ℝ → ℝ} (hr : range η = Ioo (-1) 1)
include hr

private theorem isNeckPoint_polePoint (p : ℝ × ℝ × ℝ) :
    IsNeckPoint 1 !₂[η p.2.2, p.2.1, p.1 + Real.pi] (polePoint η p) := by
  refine isNeckPoint_neckPoint ?_
  have h : η p.2.2 ∈ Ioo (-1) 1 := hr ▸ mem_range_self _
  rw [one_mul]
  exact abs_lt.2 h

private theorem poleCoord_polePoint_ne_zero (p : ℝ × ℝ × ℝ) : poleCoord (polePoint η p) ≠ 0 := by
  obtain ⟨-, -, r, hr, h1⟩ := isNeckPoint_polePoint hr p
  rw [poleCoord, h1]
  exact neg_ne_zero.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _))

private theorem polePoint_eq_iff (hi : Injective η) {p p' : ℝ × ℝ × ℝ} :
    polePoint η p = polePoint η p' ↔
      ∃ k l : ℤ, p' = p + (k * (2 * Real.pi), l * (2 * Real.pi), 0) := by
  have hp := isNeckPoint_polePoint hr p
  constructor
  · intro h
    obtain ⟨h1, h2, r, hr1, h3⟩ := hp
    obtain ⟨h4, h5, r', hr2, h6⟩ := isNeckPoint_polePoint hr p'
    rw [← h] at h4 h5 h6
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (h4.symm.trans h1)
    have h7 := neg_injective (h6.symm.trans h3)
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul] at h7
    have h8 : r' = r := by
      have h9 := congrArg norm h7
      rwa [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
        mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr1.le,
        Real.norm_of_nonneg hr2.le] at h9
    rw [h8, mul_right_inj' (Complex.ofReal_ne_zero.2 hr1.ne'), ← Circle.coe_exp, ← Circle.coe_exp,
      Circle.coe_inj] at h7
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h7
    simp only [one_mul] at hl hk h2 h5
    have h9 : η p'.2.2 = η p.2.2 := h5.symm.trans h2
    have h10 : p'.1 + Real.pi = p.1 + Real.pi + k * (2 * Real.pi) := hk
    exact ⟨k, l, Prod.ext (by simp; linarith) (Prod.ext hl (by simp [hi h9]))⟩
  · rintro ⟨k, l, rfl⟩
    refine (IsNeckPoint.eq_neckPoint ?_).2
    obtain ⟨h1, h2, r, hr1, h3⟩ := hp
    refine ⟨h1.trans (Circle.exp_eq_exp.2 ⟨-l, ?_⟩), h2.trans ?_, r, hr1, h3.trans ?_⟩
    · simp
    · simp
    · refine congrArg (fun z : ℂ => -(r * z)) (Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩)
      simp
      ring

private theorem isLocalDiffeomorph_polePoint (h : ContDiff ℝ ∞ η) (hd : ∀ z, deriv η z ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 1).prod (𝓡 2)) ∞ (polePoint η) := by
  intro p
  let κ (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[η p.2.2, p.2.1, p.1 + Real.pi]
  have h1 : ContDiff ℝ ∞ κ := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact h.comp (contDiff_snd.comp contDiff_snd)
    · exact contDiff_fst.comp contDiff_snd
    · exact contDiff_fst.add contDiff_const
  have h2 (i : Fin 3) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp p
      (h1.differentiable (by simp) p).hasFDerivAt
  have h3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => η p.2.2) _ p :=
    (h.differentiable (by simp) p.2.2).hasDerivAt.comp_hasFDerivAt p
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have hinj : Injective (fderiv ℝ κ p) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h4 := DFunLike.congr_fun (h3.unique (h2 0)) v
    have h5 := DFunLike.congr_fun (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.unique (h2 1)) v
    have h6 := DFunLike.congr_fun
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.add_const Real.pi).unique (h2 2)) v
    simp [hv, hd] at h4 h5 h6
    exact Prod.ext h6 (Prod.ext h5 h4)
  refine IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
    (by simp) BoundarylessManifold.isInteriorPoint (.of_forall h1.contMDiff) ?_)
    (isLocalDiffeomorphAt_neckPoint one_ne_zero (isNeckPoint_polePoint hr p).eq_neckPoint.1)
  rw [mfderiv_eq_fderiv]
  exact ⟨hinj, ((fderiv ℝ κ p).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp)).1 hinj⟩

/-- **Split coordinates** with positive frames. -/
private theorem isSplitMap_polePoint {G : ℝ × ℝ → ℝ}
    (hg : ∀ y z, g (y + 2 * Real.pi, z) = g (y, z)) (hG : IsRowBump K r R G)
    (hη : ∀ x : ℝ × ℝ, g (x.1, η x.2) = G x) (hi : Injective η)
    (h : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 1).prod (𝓡 2)) ∞ (polePoint η))
    {o : Manifold.Orientation ((𝓡 1).prod (𝓡 2)) (Circle × S2)}
    (ho : ∀ (h : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) = 3) p,
      Manifold.frameSign (o.toFun (polePoint η p)) (fun i =>
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 1).prod (𝓡 2)) (polePoint η) p
          (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] (Fin.cast h i))) = 1) :
    Orbifold.IsSplitMap o (poleMap g) (discs K r) (polePoint η) where
  contMDiff := h
  frameSign_eq := ho
  eq_iff := polePoint_eq_iff hr hi
  exists_eq {u} h1 _ := by
    obtain ⟨x, hx⟩ := exists_isNeckPoint (u := u) fun h2 => h1 (by
      show poleCoord u - ‖poleCoord u‖ * _ = 0
      rw [h2, norm_zero, Complex.ofReal_zero, zero_mul, sub_zero])
    obtain ⟨h2, rfl⟩ := hx.eq_neckPoint
    rw [one_mul] at h2
    obtain ⟨z, hz⟩ : x 0 ∈ range η := hr ▸ abs_lt.1 h2
    refine ⟨(x 2 - Real.pi, x 1, z), congrArg (neckPoint 1) ?_⟩
    ext i
    fin_cases i
    · exact hz
    · rfl
    · exact sub_add_cancel (x 2) Real.pi
  exists_fst_eq := by
    refine ⟨G, fun p => ‖poleCoord (polePoint η p)‖, hG.contDiff.continuous,
      (contMDiff_poleCoord.comp h).continuous.norm, hG.nonneg,
      fun x => (hG.one_lt_iff x).2, fun x => hG.eq_one_of_mem_frontier,
      fun x => hG.lt_one_of_notMem,
      fun p => norm_pos_iff.2 (poleCoord_polePoint_ne_zero hr p), fun t x => ?_⟩
    rw [poleMap_eq hg (isNeckPoint_polePoint hr (t, x)), ← hη]
    simp [add_mul, Complex.exp_add]
    ring
  exists_snd_eq p := by
    refine ⟨1, one_pos, ?_⟩
    rw [poleMap_eq hg (isNeckPoint_polePoint hr p)]
    simp

end

/-- Coordinates have positive frames, or they have them after a change of the sign of the height. -/
private theorem exists_frameSign_eq (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2)) (Circle × S2))
    {q : ℝ × ℝ × ℝ → Circle × S2}
    (hq : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 1).prod (𝓡 2)) ∞ q) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ (h : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) ×
      EuclideanSpace ℝ (Fin 2)) = 3) p, Manifold.frameSign (o.toFun (q p)) (fun i =>
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 1).prod (𝓡 2)) q p
          (![(1, 0, 0), (0, 1, 0), (0, 0, s)] (Fin.cast h i))) = 1 := by
  have h3 : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp
  have h4 : LinearIndependent ℝ (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] : Fin 3 → ℝ × ℝ × ℝ) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simp only [Fin.sum_univ_three, Prod.ext_iff] at hc
    fin_cases i <;> simp_all
  let b := basisOfLinearIndependentOfCardEqFinrank' _ (h4.comp _ (Fin.cast_injective h3))
    (Fintype.card_fin _)
  have hb (i : Fin (Module.finrank ℝ (ℝ × ℝ × ℝ))) :
      b i = ![(1, 0, 0), (0, 1, 0), (0, 0, 1)] (Fin.cast h3 i) :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) i
  let o' := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) b.orientation
  rcases o'.forall_preservesAt_or_forall_neg o (n := ∞) (by simp) isPreconnected_univ
    fun x _ => hq x with h | h
  · refine ⟨1, .inl rfl, fun h4 p => ?_⟩
    have h5 := Manifold.frameSign_mfderiv_of_preservesAt (h p trivial) (h4.trans h3.symm) b
    simp only [hb] at h5
    exact h5.trans (Manifold.frameSign_basis_of_eq rfl)
  · refine ⟨-1, .inr rfl, fun h4 p => ?_⟩
    let c := b.unitsSMul (Function.update 1 (Fin.cast h3.symm 2) (-1))
    have h5 := Manifold.frameSign_mfderiv_of_preservesAt
      (Manifold.Orientation.preservesAt_neg_left_iff.2 (h p trivial)) (h4.trans h3.symm) c
    have hc (i : Fin (Module.finrank ℝ (ℝ × ℝ × ℝ))) :
        c i = ![(1, 0, 0), (0, 1, 0), (0, 0, -1)] (Fin.cast h3 i) := by
      obtain ⟨k, rfl⟩ := (finCongr h3.symm).surjective i
      rw [Module.Basis.unitsSMul_apply, hb]
      fin_cases k <;> simp [Fin.ext_iff]
    simp only [hc] at h5
    exact h5.trans (Manifold.frameSign_basis_of_eq (Module.Basis.orientation_neg_single _ _))

/-- The row is symmetric. -/
private theorem isRowBump_mul (hg : IsRowBump K r R g) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    IsRowBump K r R fun x => g (x.1, s * x.2) where
  contDiff := hg.contDiff.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  nonneg x := hg.nonneg _
  add y z := hg.add y _
  eq_zero x h := hg.eq_zero _ (by rcases hs with rfl | rfl <;> simpa using h)
  one_lt_iff x := (hg.one_lt_iff _).trans (by rcases hs with rfl | rfl <;> simp [discs, disc])
  eq_one_iff x := (hg.eq_one_iff _).trans (by rcases hs with rfl | rfl <;> simp)
  fderiv_ne_zero x h h0 := by
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (s • .snd ℝ ℝ ℝ)
    have h1 : HasFDerivAt (g ∘ L) _ x :=
      (hg.contDiff.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt
    refine hg.fderiv_ne_zero (L x) h (ContinuousLinearMap.ext fun v => ?_)
    have h2 := DFunLike.congr_fun (h1.fderiv.symm.trans h0) (L v)
    have h3 : L (L v) = v := by rcases hs with rfl | rfl <;> simp [L]
    rwa [ContinuousLinearMap.comp_apply, h3] at h2

/-- **Split coordinates** of the product of the circle with the 2-sphere, for either orientation. -/
theorem exists_isSplitMap_poleMap (hg : IsRowBump K r R g) (hR : R < 1)
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2)) (Circle × S2)) :
    ∃ q, Orbifold.IsSplitMap o (poleMap g) (discs K r) q := by
  obtain ⟨η, h1, h2, h3, h4⟩ := exists_height (le_max_right R 0) (max_lt hR one_pos)
  have h5 := isLocalDiffeomorph_polePoint h3 h1 fun z => (h2 z).ne'
  obtain ⟨s, hs, h6⟩ := exists_frameSign_eq o h5
  have h7 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have h8 := strictMono_of_deriv_pos h2
  let L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).prodMap
    ((ContinuousLinearMap.id ℝ ℝ).prodMap (s • .id ℝ ℝ))
  refine ⟨_, isSplitMap_polePoint (η := fun z => η (s * z)) ?_ hg.add (isRowBump_mul hg hs)
    (fun x => ?_) (h8.injective.comp (mul_right_injective₀ h7)) ?_ fun h p => ?_⟩
  · rw [← h3]
    exact (mul_left_surjective₀ h7).range_comp η
  · show g (x.1, η (s * x.2)) = g (x.1, s * x.2)
    generalize s * x.2 = y
    rcases le_or_gt |y| (max R 0) with h9 | h9
    · rw [h4 y h9]
    · have h10 : max R 0 ≤ |η y| := by
        have h11 := abs_of_nonneg (le_max_right R 0)
        rcases lt_abs.1 h9 with h9 | h9
        · exact le_abs.2 (.inl ((h4 _ h11.le).symm.trans_le (h8 h9).le))
        · have h12 := h8 (lt_neg.1 h9)
          rw [h4 _ ((abs_neg _).trans_le h11.le)] at h12
          exact le_abs.2 (.inr (le_neg.1 h12.le))
      rw [hg.eq_zero _ fun c _ => .inr ((le_max_left _ _).trans h10),
        hg.eq_zero _ fun c _ => .inr ((le_max_left _ _).trans h9.le)]
  · exact h5.contMDiff.comp L.contDiff.contMDiff
  · have h9 := mfderiv_comp p (h5.contMDiff.mdifferentiableAt (by simp))
      L.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, L.fderiv] at h9
    refine (congrArg (Manifold.frameSign _) (funext fun i => ?_)).trans (h6 h (L p))
    refine (DFunLike.congr_fun h9 _).trans (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 1).prod (𝓡 2))
      (polePoint η) (L p)) ?_)
    generalize Fin.cast h i = k
    have hL (v : ℝ × ℝ × ℝ) : L v = (v.1, v.2.1, s * v.2.2) := rfl
    refine (hL _).trans ?_
    fin_cases k <;> simp

end FurtherProofs.SplitCircles

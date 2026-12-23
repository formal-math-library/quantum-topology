/-
Coordinates of the product of the circle with the 2-sphere near one point.
-/
import Canon.Lemmas.Manifold.RadialCollar
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Surface
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The points of the odd neck near the ball

Near one point a height and two angles are coordinates of the product of the circle with the
2-sphere.

## Main definition

* `FurtherProofs.SingularCube.neckPoint ε x`: the point with the coordinates `x`.

## Main result

* `FurtherProofs.SingularCube.isLocalDiffeomorphAt_neckPoint`: they are coordinates.
-/

open Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- The unit sphere of 3-space. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A vector with the height and the angle of `x`. -/
private def neckVector (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[ε * x 0, -(√(1 - (ε * x 0) ^ 2) * Real.cos (ε * x 2)),
    -(√(1 - (ε * x 0) ^ 2) * Real.sin (ε * x 2))]

/-- The point with the coordinates `x`, if there is one. -/
def neckPoint (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Circle × S2 :=
  (Circle.exp (ε * x 1), Schoenflies.sphereRetraction 2 (neckVector ε x))

variable {ε : ℝ} {x : EuclideanSpace ℝ (Fin 3)}

private theorem norm_neckVector (h : |ε * x 0| < 1) : ‖neckVector ε x‖ = 1 := by
  have h2 := Real.sq_sqrt (sub_nonneg.2 ((sq_le_one_iff_abs_le_one (ε * x 0)).2 h.le))
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [neckVector, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.norm_eq_abs, sq_abs, neg_sq]
  linear_combination h2 + √(1 - (ε * x 0) ^ 2) ^ 2 * Real.cos_sq_add_sin_sq (ε * x 2)

private theorem neckPoint_snd (h : |ε * x 0| < 1) : (neckPoint ε x).2.1 = neckVector ε x := by
  have h1 := norm_neckVector h
  exact (Schoenflies.coe_sphereRetraction (norm_ne_zero_iff.1 (h1 ▸ one_ne_zero))).trans
    (by rw [h1, inv_one, one_smul])

private theorem neg_mul_exp (r a b : ℝ) : (-(r * Complex.exp (a * b * Complex.I)) : ℂ) =
    ⟨-(r * Real.cos (a * b)), -(r * Real.sin (a * b))⟩ := by
  rw [← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

theorem isNeckPoint_neckPoint (h : |ε * x 0| < 1) : IsNeckPoint ε x (neckPoint ε x) := by
  have h1 : 0 < 1 - (ε * x 0) ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 h)
  rw [IsNeckPoint, neckPoint_snd h]
  exact ⟨rfl, rfl, _, Real.sqrt_pos.2 h1, (neg_mul_exp _ _ _).symm⟩

/-- The coordinates determine the point. -/
theorem IsNeckPoint.eq_neckPoint {u : Circle × S2} (h : IsNeckPoint ε x u) :
    |ε * x 0| < 1 ∧ u = neckPoint ε x := by
  obtain ⟨h1, h2, r, hr, h3⟩ := h
  have h4 : u.2.1 0 ^ 2 + u.2.1 1 ^ 2 + u.2.1 2 ^ 2 = 1 := by
    have := mem_sphere_zero_iff_norm.1 u.2.2
    rwa [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs] at this
  rw [neg_mul_exp] at h3
  have h6 : u.2.1 1 = -(r * Real.cos (ε * x 2)) := congrArg Complex.re h3
  have h7 : u.2.1 2 = -(r * Real.sin (ε * x 2)) := congrArg Complex.im h3
  have h8 : r ^ 2 = 1 - (ε * x 0) ^ 2 := by
    rw [h2, h6, h7] at h4
    linear_combination h4 - r ^ 2 * Real.cos_sq_add_sin_sq (ε * x 2)
  have h9 : |ε * x 0| < 1 := (sq_lt_one_iff_abs_lt_one _).1 (by nlinarith [pow_pos hr 2])
  refine ⟨h9, Prod.ext h1 (Subtype.ext ?_)⟩
  rw [neckPoint_snd h9, neckVector, ← h8, Real.sqrt_sq hr.le]
  ext i
  fin_cases i
  exacts [h2, h6, h7]

theorem contMDiffAt_neckPoint (h : |ε * x 0| < 1) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 1).prod (𝓡 2)) ∞ (neckPoint ε) x := by
  have h1 : 1 - (ε * x 0) ^ 2 ≠ 0 := (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 h)).ne'
  have h3 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => √(1 - (ε * x 0) ^ 2)) x :=
    ContDiffAt.sqrt (by fun_prop) h1
  have h2 : ContDiffAt ℝ ∞ (neckVector ε) x := by
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · show ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => ε * x 0) x
      fun_prop
    · exact (h3.mul (Real.contDiff_cos.contDiffAt.comp x (by fun_prop))).neg
    · exact (h3.mul (Real.contDiff_sin.contDiffAt.comp x (by fun_prop))).neg
  refine ContMDiffAt.prodMk (contMDiff_circleExp.contMDiffAt.comp x (ContDiffAt.contMDiffAt ?_))
    ((Manifold.contMDiffAt_sphereRetraction ?_).comp x h2.contMDiffAt)
  · fun_prop
  · exact norm_ne_zero_iff.1 (norm_neckVector h ▸ one_ne_zero)

/-- The coordinates near the point with the coordinates `x`. -/
private def neckInverse (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : ℂ × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[u.2 0 / ε, x 1 + Complex.arg (u.1 * Complex.exp (-(ε * x 1 : ℝ) * Complex.I)) / ε,
    x 2 + Complex.arg (-(⟨u.2 1, u.2 2⟩ * Complex.exp (-(ε * x 2 : ℝ) * Complex.I))) / ε]

private theorem arg_exp_mul {r a b : ℝ} (hε : ε ≠ 0) (hr : 0 < r) (h : |ε * (a - b)| < Real.pi) :
    b + Complex.arg (r * Complex.exp (ε * a * Complex.I) *
      Complex.exp (-(ε * b : ℝ) * Complex.I)) / ε = a := by
  have h1 : (r * Complex.exp (ε * a * Complex.I) * Complex.exp (-(ε * b : ℝ) * Complex.I) : ℂ) =
      r * Complex.exp ((ε * (a - b) : ℝ) * Complex.I) := by
    rw [mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [h1, Complex.arg_real_mul _ hr, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I
    ⟨(abs_lt.1 h).1, (abs_lt.1 h).2.le⟩]
  field_simp
  ring

/-- A height and two angles are coordinates. -/
theorem isLocalDiffeomorphAt_neckPoint (hε : ε ≠ 0) (h : |ε * x 0| < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 1).prod (𝓡 2)) ∞ (neckPoint ε) x := by
  have hx : ∀ᶠ y : EuclideanSpace ℝ (Fin 3) in 𝓝 x, |ε * y 0| < 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const h
  have hi (i : Fin 3) : ∀ᶠ y : EuclideanSpace ℝ (Fin 3) in 𝓝 x, |ε * (y i - x i)| < Real.pi :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp [Real.pi_pos])
  let G : Circle × S2 → EuclideanSpace ℝ (Fin 3) := fun u => neckInverse ε x (u.1, u.2.1)
  have hG : ∀ᶠ y in 𝓝 x, G (neckPoint ε y) = y := by
    filter_upwards [hx, hi 1, hi 2] with y h0 h1 h2
    obtain ⟨h3, h4, r, hr, h5⟩ := isNeckPoint_neckPoint h0
    have h6 := arg_exp_mul hε one_pos h1
    have h7 := arg_exp_mul hε hr h2
    ext i
    fin_cases i
    · show (neckPoint ε y).2.1 0 / ε = y 0
      rw [h4, mul_div_cancel_left₀ _ hε]
    · refine Eq.trans ?_ h6
      simp [G, neckInverse, h3, Circle.coe_exp]
    · refine Eq.trans ?_ h7
      simp [G, neckInverse, h5]
  have hGs : ContMDiffAt ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ G
      (neckPoint ε x) := by
    have h1 : ContDiffAt ℝ ∞ (neckInverse ε x) ((neckPoint ε x).1, (neckPoint ε x).2.1) := by
      obtain ⟨h3, h4, r, hr, h5⟩ := isNeckPoint_neckPoint h
      rw [contDiffAt_euclidean]
      intro i
      fin_cases i
      · show ContDiffAt ℝ ∞ (fun u : ℂ × EuclideanSpace ℝ (Fin 3) => u.2 0 / ε) _
        fun_prop
      · refine contDiffAt_const.add (ContDiffAt.div_const ((Manifold.contDiffAt_arg ?_).comp _
          (contDiffAt_fst.mul contDiffAt_const)) _)
        rw [h3, Circle.coe_exp, ← Complex.exp_add, ← add_mul, add_neg_cancel, zero_mul,
          Complex.exp_zero]
        exact Complex.one_mem_slitPlane
      · refine contDiffAt_const.add (ContDiffAt.div_const ((Manifold.contDiffAt_arg ?_).comp _
          (ContDiffAt.neg (ContDiffAt.mul ?_ contDiffAt_const))) _)
        · rw [h5, neg_mul, neg_neg, mul_assoc, ← Complex.exp_add, ← add_mul, Complex.ofReal_mul,
            add_neg_cancel, zero_mul, Complex.exp_zero, mul_one]
          exact Complex.ofReal_mem_slitPlane.2 hr
        · exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp _
            (f := fun u : ℂ × EuclideanSpace ℝ (Fin 3) => (u.2 1, u.2 2)) (by fun_prop)
    have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
    have h2 : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        fun u : Circle × S2 => u.2.1 := contMDiff_coe_sphere.comp contMDiff_snd
    exact ContMDiffAt.comp (g := neckInverse ε x) (neckPoint ε x) h1.contMDiffAt
      ((Manifold.contMDiff_circle_coe.comp contMDiff_fst).prodMk_space h2).contMDiffAt
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 1).prod (𝓡 2))
      (neckPoint ε) x) := by
    have h1 := mfderiv_comp x (hGs.mdifferentiableAt (by simp))
      ((contMDiffAt_neckPoint h).mdifferentiableAt (by simp))
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := G ∘ neckPoint ε) (f := id) hG, mfderiv_id] at h1
    exact Function.Injective.of_comp (f := mfderiv ((𝓡 1).prod (𝓡 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) G (neckPoint ε x)) (by
        rw [← ContinuousLinearMap.coe_comp, ← h1]
        exact Function.injective_id)
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 1).prod (𝓡 2)) (neckPoint ε) x
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (hx.mono fun y => contMDiffAt_neckPoint)
    ⟨hinj, (L.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj⟩

end FurtherProofs.SingularCube

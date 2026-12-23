/-
Comparison of subsolutions with barriers on a punctured ball.
-/
import Canon.Lemmas.Gauge.CurvatureEstimates.System
import Canon.Lemmas.Riemannian.MaximumPrinciple
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Comparison on a punctured ball

For a positive semidefinite matrix field `G` let `L φ = ∑ G i l ∂ₗ∂ᵢ φ`, non-positive at a
local maximum.  A barrier enters only through its second derivatives on lines: if these are
`a ‖v‖² + b ⟪x, v⟫²`, then `L φ ≤ a tr G + b ⟪x, G x⟫` where `φ` minus a multiple of the barrier
has a local maximum.  With the barriers `‖x‖ ^ (-s)` and `2 - (‖x‖ / R) ^ (1 / 2)` this bounds
non-negative subsolutions on a punctured ball of `ℝ⁴` which grow slower than `‖x‖ ^ (-3 / 2)`.

## Main results

* `Gauge.RemovableSingularity.lap_le_of_isLocalMax`
* `Gauge.RemovableSingularity.le_of_barrier`
* `Gauge.RemovableSingularity.le_mul_rpow_of_subsolution`
* `Gauge.RemovableSingularity.le_of_subsolution`
-/

open Set Filter Metric Topology Gauge.CurvatureEstimates
open scoped ContDiff RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace Gauge.RemovableSingularity

variable {n : ℕ}

/-- The quadratic form of a matrix. -/
def quadForm (G : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, ∑ l, G i l * (x i * x l)

/-- The second derivative on a line through a point is the Hessian. -/
theorem deriv_deriv_line {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x)
    (v : EuclideanSpace ℝ (Fin n)) :
    deriv (deriv fun t : ℝ => φ (x + t • v)) 0 = fderiv ℝ (fderiv ℝ φ) x v v := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 φ (x + t • v) :=
    (hline 0).continuousAt.eventually (p := fun y => ContDiffAt ℝ 2 φ y)
      (by simpa using hφ.eventually (by simp))
  have h1 : (deriv fun t : ℝ => φ (x + t • v)) =ᶠ[𝓝 0]
      fun t => fderiv ℝ φ (x + t • v) v := hev.mono fun t ht =>
    ((ht.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  have h2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) (x + (0 : ℝ) • v) := by
    simpa using ((hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  rw [h1.deriv_eq]
  exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (h2.comp_hasDerivAt (0 : ℝ) (hline 0))).deriv

/-- A positive semidefinite matrix is the sum of the dyads of some vectors. -/
theorem exists_dyads {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosSemidef) :
    ∃ b : Fin n → EuclideanSpace ℝ (Fin n), ∀ i l, G i l = ∑ a, b a i * b a l := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.nonneg
  exact ⟨fun a => WithLp.toLp 2 (B a), fun i l => by simp [Matrix.mul_apply]⟩

/-- Sums over dyads are sums of quadratic forms. -/
theorem sum_bilinear_eq {G : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : ∀ i l, G i l = ∑ a, b a i * b a l)
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ∑ i, ∑ l, G i l * H (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) =
      ∑ a, H (b a) (b a) := by
  have hv : ∀ v : EuclideanSpace ℝ (Fin n), v =
      ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := fun v => by
    ext j
    simp [Pi.single_apply]
  have hq : ∀ v, H v v = ∑ i, ∑ l,
      v i * v l * H (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) := fun v => by
    conv_lhs => rw [hv v]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [hq, hb, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

/-- Where `φ - M h` has a local maximum and the second derivatives of `h` on lines are
`a ‖v‖² + b ⟪x, v⟫²`, the value `L φ` is at most `M (a tr G + b ⟪x, G x⟫)`. -/
theorem lap_le_of_isLocalMax {G : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hG : (Matrix.of fun i l => G i l x).PosSemidef) {φ h : EuclideanSpace ℝ (Fin n) → ℝ}
    {a b M : ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hh : ContDiffAt ℝ 2 h x)
    (hh2 : ∀ v, deriv (deriv fun t : ℝ => h (x + t • v)) 0 = a * ‖v‖ ^ 2 + b * ⟪x, v⟫ ^ 2)
    (hmax : IsLocalMax (fun y => φ y - M * h y) x) :
    lap G φ x ≤ M * (a * (Matrix.of fun i l => G i l x).trace +
      b * quadForm (Matrix.of fun i l => G i l x) x) := by
  obtain ⟨β, hβ⟩ := exists_dyads hG
  simp only [Matrix.of_apply] at hβ
  have hD : ∀ v, fderiv ℝ (fderiv ℝ φ) x v v ≤ M * (a * ‖v‖ ^ 2 + b * ⟪x, v⟫ ^ 2) := fun v => by
    have hMh : ContDiffAt ℝ 2 (fun y => M * h y) x := contDiffAt_const.mul hh
    have hd : ContDiffAt ℝ 2 (fun y => M * h y - φ y) x := hMh.sub hφ
    have hmin : IsLocalMin (fun y => M * h y - φ y) x := by simpa using hmax.neg
    have h0 := hmin.fderiv_fderiv_nonneg hd v
    have hl : ∀ {k : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffAt ℝ 2 k x →
        ContDiffAt ℝ 2 (fun t : ℝ => k (x + t • v)) 0 := fun {k} hk =>
      ContDiffAt.comp (g := k) (0 : ℝ) (by simpa using hk)
        (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
    have hdd : ∀ k : ℝ → ℝ, iteratedDeriv 2 k 0 = deriv (deriv k) 0 := fun _ => by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hsub := iteratedDeriv_sub (n := 2) (hl hMh) (hl hφ)
    simp only [Pi.sub_def, iteratedDeriv_const_mul_field] at hsub
    rw [hdd, hdd, hdd, deriv_deriv_line hd, deriv_deriv_line hφ, hh2] at hsub
    linarith
  have hns : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ^ 2 = ∑ i, v i * v i := fun v => by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [sq]
  have hlap : lap G φ x = ∑ i, ∑ l, G i l x *
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    have h1 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      (hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    show G i l x * fderiv ℝ (fun y => fderiv ℝ φ y (basisVec i)) x (basisVec l) = _
    rw [fderiv_clm_apply h1 (differentiableAt_const _)]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    rw [(hφ.isSymmSndFDerivAt (by simp)) (basisVec l) (basisVec i)]
  rw [hlap]
  refine ((sum_bilinear_eq (G := Matrix.of fun i l => G i l x) hβ
    (fderiv ℝ (fderiv ℝ φ) x)).trans_le ?_)
  refine (Finset.sum_le_sum fun k _ => hD (β k)).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 3
  · simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, hns, hβ]
    exact Finset.sum_comm
  · simp only [quadForm, Matrix.of_apply, hβ, Finset.sum_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, sq, Finset.mul_sum]
    rw [Finset.sum_comm (γ := Fin n)]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) Finset.sum_comm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Comparison.**  On an annulus let `h` be positive, with second derivatives on lines
`a ‖v‖² + b ⟪x, v⟫²` and `a tr G + b ⟪x, G x⟫ + V h < 0`.  A subsolution `L φ ≥ -V φ` which is
at most `h` on both boundary spheres is at most `h` on the annulus. -/
theorem le_of_barrier {ρ R : ℝ} {G : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {V φ h a b : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : ∀ x, ρ < ‖x‖ → ‖x‖ < R → (Matrix.of fun i l => G i l x).PosSemidef)
    (hφ : ∀ x, ρ ≤ ‖x‖ → ‖x‖ ≤ R → ContDiffAt ℝ 2 φ x)
    (hh : ∀ x, ρ ≤ ‖x‖ → ‖x‖ ≤ R → ContDiffAt ℝ 2 h x ∧ 0 < h x)
    (hh2 : ∀ x, ρ < ‖x‖ → ‖x‖ < R → ∀ v,
      deriv (deriv fun t : ℝ => h (x + t • v)) 0 = a x * ‖v‖ ^ 2 + b x * ⟪x, v⟫ ^ 2)
    (hsuper : ∀ x, ρ < ‖x‖ → ‖x‖ < R → a x * (Matrix.of fun i l => G i l x).trace +
      b x * quadForm (Matrix.of fun i l => G i l x) x + V x * h x < 0)
    (hsub : ∀ x, ρ < ‖x‖ → ‖x‖ < R → -V x * φ x ≤ lap G φ x)
    (hbd : ∀ x, ρ ≤ ‖x‖ → ‖x‖ ≤ R → ‖x‖ = ρ ∨ ‖x‖ = R → φ x ≤ h x)
    {x : EuclideanSpace ℝ (Fin n)} (hρx : ρ ≤ ‖x‖)
    (hxR : ‖x‖ ≤ R) : φ x ≤ h x := by
  set K : Set (EuclideanSpace ℝ (Fin n)) := {y | ρ ≤ ‖y‖ ∧ ‖y‖ ≤ R}
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    fun y hy => mem_closedBall_zero_iff.2 hy.2
  obtain ⟨y, ⟨hρy, hyR⟩, hmax⟩ := hK.exists_isMaxOn ⟨x, hρx, hxR⟩
    (f := fun z => φ z / h z) fun z hz =>
      ((hφ z hz.1 hz.2).continuousAt.div (hh z hz.1 hz.2).1.continuousAt
        (hh z hz.1 hz.2).2.ne').continuousWithinAt
  set M : ℝ := φ y / h y
  have hx' : φ x / h x ≤ M := hmax ⟨hρx, hxR⟩
  suffices hM : M ≤ 1 by
    have := hx'.trans hM
    rwa [div_le_one (hh x hρx hxR).2] at this
  by_contra hM
  push Not at hM
  have hy : ρ < ‖y‖ ∧ ‖y‖ < R := by
    have h1 : ¬(‖y‖ = ρ ∨ ‖y‖ = R) := fun hb =>
      absurd hM (not_lt.2 ((div_le_one (hh y hρy hyR).2).2 (hbd y hρy hyR hb)))
    push Not at h1
    exact ⟨lt_of_le_of_ne hρy (Ne.symm h1.1), lt_of_le_of_ne hyR h1.2⟩
  have hnhd : K ∈ 𝓝 y := by
    refine mem_of_superset ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const) |>.mem_nhds hy) fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hφy : φ y = M * h y := (div_mul_cancel₀ _ (hh y hρy hyR).2.ne').symm
  have hloc : IsLocalMax (fun z => φ z - M * h z) y := by
    filter_upwards [hnhd] with z hz
    have h1 : φ z / h z ≤ M := hmax hz
    rw [div_le_iff₀ (hh z hz.1 hz.2).2] at h1
    linarith
  have hle := lap_le_of_isLocalMax (hG y hy.1 hy.2) (hφ y hρy hyR) (hh y hρy hyR).1
    (hh2 y hy.1 hy.2) hloc
  have hlow := hsub y hy.1 hy.2
  have hneg := mul_neg_of_pos_of_neg (zero_lt_one.trans hM) (hsuper y hy.1 hy.2)
  rw [hφy] at hlow
  linarith [mul_add M (a y * (Matrix.of fun i l => G i l y).trace +
      b y * quadForm (Matrix.of fun i l => G i l y) y) (V y * h y),
    mul_left_comm M (V y) (h y)]

/-- The second derivative on a line of a real power of the squared norm. -/
theorem deriv_deriv_norm_sq_rpow {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (q : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    deriv (deriv fun t : ℝ => (‖x + t • v‖ ^ 2) ^ q) 0 =
      2 * q * (‖x‖ ^ 2) ^ (q - 1) * ‖v‖ ^ 2 +
        4 * q * (q - 1) * (‖x‖ ^ 2) ^ (q - 2) * ⟪x, v⟫ ^ 2 := by
  set ρ : ℝ → ℝ := fun t => ‖x + t • v‖ ^ 2
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hρ : ∀ t, HasDerivAt ρ (2 * ⟪x + t • v, v⟫) t := fun t => (hline t).norm_sq
  have hρ0 : ρ 0 = ‖x‖ ^ 2 := by simp [ρ]
  have hne : ρ 0 ≠ 0 := by rw [hρ0]; exact pow_ne_zero _ (norm_ne_zero_iff.2 hx)
  have h1 : (deriv fun t => ρ t ^ q) =ᶠ[𝓝 0]
      fun t => 2 * ⟪x + t • v, v⟫ * q * ρ t ^ (q - 1) :=
    ((hρ 0).continuousAt.eventually_ne hne).mono fun t ht =>
      ((hρ t).rpow_const (Or.inl ht)).deriv
  have h2 : HasDerivAt (fun t : ℝ => 2 * ⟪x + t • v, v⟫ * q) (2 * ‖v‖ ^ 2 * q) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => ⟪x + t • v, v⟫) (‖v‖ ^ 2) 0 := by
      simpa [real_inner_self_eq_norm_sq] using (hline 0).inner ℝ (hasDerivAt_const (0 : ℝ) v)
    exact (h3.const_mul 2).mul_const q
  rw [h1.deriv_eq, (h2.fun_mul ((hρ 0).rpow_const (p := q - 1) (Or.inl hne))).deriv, hρ0]
  simp only [zero_smul, add_zero]
  rw [show q - 1 - 1 = q - 2 by ring]
  ring

/-- A real power of the squared norm is smooth away from the origin. -/
theorem contDiffAt_norm_sq_rpow {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (q : ℝ) :
    ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) => (‖y‖ ^ 2) ^ q) x :=
  (contDiffAt_id.norm_sq ℝ).rpow_const_of_ne (pow_ne_zero _ (norm_ne_zero_iff.2 hx))

/-- The value of `L` on `(‖x‖²) ^ q`, with its bound for a matrix near the identity of `ℝ⁴`. -/
theorem abs_trace_sub_le {G : Matrix (Fin 4) (Fin 4) ℝ} {ν : ℝ}
    (hν : ∀ i l, |G i l - (1 : Matrix (Fin 4) (Fin 4) ℝ) i l| ≤ ν) :
    |G.trace - 4| ≤ 4 * ν := by
  have h : G.trace - 4 = ∑ i, (G i i - (1 : Matrix (Fin 4) (Fin 4) ℝ) i i) := by
    simp [Matrix.trace, Finset.sum_sub_distrib]
  rw [h]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hν i i).trans
    (by simp))

/-- A matrix near the identity has nearly the standard quadratic form. -/
theorem abs_quadForm_sub_le {G : Matrix (Fin 4) (Fin 4) ℝ} {ν : ℝ}
    (hν : ∀ i l, |G i l - (1 : Matrix (Fin 4) (Fin 4) ℝ) i l| ≤ ν)
    (x : EuclideanSpace ℝ (Fin 4)) :
    |quadForm G x - ‖x‖ ^ 2| ≤ 16 * ν * ‖x‖ ^ 2 := by
  have hν0 : 0 ≤ ν := (abs_nonneg _).trans (hν 0 0)
  have h : quadForm G x - ‖x‖ ^ 2 =
      ∑ i, ∑ l, (G i l - (1 : Matrix (Fin 4) (Fin 4) ℝ) i l) * (x i * x l) := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [quadForm, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, sq]
  have hx : ∀ i, |x i| ≤ ‖x‖ := fun i => by simpa using PiLp.norm_apply_le x i
  rw [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)).trans
      (le_of_eq (?_ : ∑ _i : Fin 4, ∑ _l : Fin 4, ν * (‖x‖ * ‖x‖) = _)))
  · rw [abs_mul, abs_mul]
    gcongr
    exacts [hν i l, hx i, hx l]
  · simp
    ring

/-- The value of `L` on the barrier `(‖x‖²) ^ q` with `-1 ≤ q ≤ 1` for a matrix near the
identity. -/
theorem rpow_supersolution_le {G : Matrix (Fin 4) (Fin 4) ℝ} {ν : ℝ}
    (hν : ∀ i l, |G i l - (1 : Matrix (Fin 4) (Fin 4) ℝ) i l| ≤ ν)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) {q : ℝ} (hq : |q| ≤ 1) :
    |2 * q * (‖x‖ ^ 2) ^ (q - 1) * G.trace +
        4 * q * (q - 1) * (‖x‖ ^ 2) ^ (q - 2) * quadForm G x -
      4 * q * (q + 1) * (‖x‖ ^ 2) ^ (q - 1)| ≤ 136 * ν * (‖x‖ ^ 2) ^ (q - 1) := by
  have hν0 : 0 ≤ ν := (abs_nonneg _).trans (hν 0 0)
  have hr : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  have hp : 0 < (‖x‖ ^ 2) ^ (q - 1) := Real.rpow_pos_of_pos hr _
  have hpq : (‖x‖ ^ 2) ^ (q - 2) = (‖x‖ ^ 2) ^ (q - 1) / ‖x‖ ^ 2 := by
    rw [show q - 2 = q - 1 - 1 by ring, Real.rpow_sub_one hr.ne']
  have hquad : |quadForm G x / ‖x‖ ^ 2 - 1| ≤ 16 * ν := by
    rw [div_sub_one hr.ne', abs_div, abs_of_pos hr, div_le_iff₀ hr]
    exact abs_quadForm_sub_le hν x
  have key : 2 * q * (‖x‖ ^ 2) ^ (q - 1) * G.trace +
        4 * q * (q - 1) * (‖x‖ ^ 2) ^ (q - 2) * quadForm G x -
      4 * q * (q + 1) * (‖x‖ ^ 2) ^ (q - 1) = (‖x‖ ^ 2) ^ (q - 1) *
        (2 * q * (G.trace - 4) + 4 * q * (q - 1) * (quadForm G x / ‖x‖ ^ 2 - 1)) := by
    rw [hpq]
    field_simp
    ring
  rw [key, abs_mul, abs_of_pos hp, mul_comm (136 * ν)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hp.le
  have hq1 : |q - 1| ≤ 2 := (abs_sub q 1).trans (by rw [abs_one]; linarith)
  simp only [abs_mul, abs_two, abs_of_pos (zero_lt_four' ℝ)]
  calc 2 * |q| * |G.trace - 4| + 4 * |q| * |q - 1| * |quadForm G x / ‖x‖ ^ 2 - 1|
      ≤ 2 * 1 * (4 * ν) + 4 * 1 * 2 * (16 * ν) := by
        gcongr
        exact abs_trace_sub_le hν
    _ = _ := by ring

/-- **Growth of a subsolution with inverse square potential.**  Let `G` be positive semidefinite
and `ν`-close to the identity on the punctured ball, and `L φ ≥ -δ ‖x‖⁻² φ` with
`136 ν + δ < 2 q (1 - q)` for some `q` in `(0, 1/2]`.  If `φ` is below every multiple of
`‖x‖ ^ (-3/2)` near the origin and at most `K` on the sphere of radius `R`, then
`φ ≤ K (‖x‖ / R) ^ (-2 q)`. -/
theorem le_mul_rpow_of_subsolution {R δ ν q K : ℝ}
    {G : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ}
    {φ : EuclideanSpace ℝ (Fin 4) → ℝ} (hR : 0 < R) (hK : 0 ≤ K) (hq : 0 < q) (hq2 : q ≤ 1 / 2)
    (hsmall : 136 * ν + δ < 2 * q * (1 - q))
    (hG : ∀ x, x ≠ 0 → ‖x‖ < R → (Matrix.of fun i l => G i l x).PosSemidef ∧
      ∀ i l, |G i l x - (1 : Matrix (Fin 4) (Fin 4) ℝ) i l| ≤ ν)
    (hφ : ∀ x, x ≠ 0 → ‖x‖ ≤ R → ContDiffAt ℝ 2 φ x)
    (hsub : ∀ x, x ≠ 0 → ‖x‖ < R → -(δ / ‖x‖ ^ 2) * φ x ≤ lap G φ x)
    (hgrowth : ∀ ε > 0, ∃ r > 0, ∀ x, x ≠ 0 → ‖x‖ < r → φ x ≤ ε * (‖x‖ ^ 2) ^ (-(3 / 4) : ℝ))
    (hbd : ∀ x, ‖x‖ = R → φ x ≤ K) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) (hxR : ‖x‖ ≤ R) :
    φ x ≤ K * (‖x‖ ^ 2 / R ^ 2) ^ (-q) := by
  set C : ℝ := K * (R ^ 2) ^ q
  have hC : 0 ≤ C := mul_nonneg hK (Real.rpow_nonneg (sq_nonneg R) q)
  have hCK : ∀ y : EuclideanSpace ℝ (Fin 4),
      C * (‖y‖ ^ 2) ^ (-q) = K * (‖y‖ ^ 2 / R ^ 2) ^ (-q) := fun y => by
    rw [Real.div_rpow (sq_nonneg _) (sq_nonneg _), Real.rpow_neg (sq_nonneg R), div_inv_eq_mul]
    ring
  rw [← hCK]
  refine le_of_forall_pos_le_add fun η hη => ?_
  set P : ℝ := (‖x‖ ^ 2) ^ (-(3 / 4) : ℝ)
  have hP : 0 < P := Real.rpow_pos_of_pos (pow_pos (norm_pos_iff.2 hx) 2) _
  set ε : ℝ := η / P
  have hε : 0 < ε := div_pos hη hP
  obtain ⟨r, hr, hrφ⟩ := hgrowth ε hε
  set ρ : ℝ := min (r / 2) ‖x‖
  have hρ0 : 0 < ρ := lt_min (half_pos hr) (norm_pos_iff.2 hx)
  have hne : ∀ {y : EuclideanSpace ℝ (Fin 4)}, ρ ≤ ‖y‖ → y ≠ 0 := fun hy h =>
    absurd (by simpa [h] using hy) (not_le.2 hρ0)
  set a : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ := fun p y => 2 * p * (‖y‖ ^ 2) ^ (p - 1)
  set b : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ :=
    fun p y => 4 * p * (p - 1) * (‖y‖ ^ 2) ^ (p - 2)
  have hmain := le_of_barrier (ρ := ρ) (R := R) (G := G) (V := fun y => δ / ‖y‖ ^ 2) (φ := φ)
    (h := fun y => C * (‖y‖ ^ 2) ^ (-q) + ε * (‖y‖ ^ 2) ^ (-(3 / 4) : ℝ))
    (a := fun y => C * a (-q) y + ε * a (-(3 / 4)) y)
    (b := fun y => C * b (-q) y + ε * b (-(3 / 4)) y)
    (fun y h1 h2 => (hG y (hne h1.le) h2).1) (fun y h1 h2 => hφ y (hne h1) h2)
    (fun y h1 _ => ⟨(contDiffAt_const.mul (contDiffAt_norm_sq_rpow (hne h1) _)).add
      (contDiffAt_const.mul (contDiffAt_norm_sq_rpow (hne h1) _)),
      add_pos_of_nonneg_of_pos (mul_nonneg hC (Real.rpow_nonneg (sq_nonneg _) _))
        (mul_pos hε (Real.rpow_pos_of_pos (pow_pos (norm_pos_iff.2 (hne h1)) 2) _))⟩) ?_ ?_
    (fun y h1 h2 => hsub y (hne h1.le) h2) ?_ (min_le_right _ _) hxR
  · refine hmain.trans (le_of_eq ?_)
    show C * (‖x‖ ^ 2) ^ (-q) + ε * P = _
    rw [div_mul_cancel₀ η hP.ne']
  · intro y h1 _ v
    have hy := hne h1.le
    have hline : ContDiffAt ℝ 2 (fun t : ℝ => y + t • v) 0 :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    have hl : ∀ p : ℝ, ContDiffAt ℝ 2 (fun t : ℝ => (‖y + t • v‖ ^ 2) ^ p) 0 := fun p =>
      ContDiffAt.comp (g := fun z : EuclideanSpace ℝ (Fin 4) => (‖z‖ ^ 2) ^ p) (0 : ℝ)
        (by simpa using contDiffAt_norm_sq_rpow hy p) hline
    have hdd : ∀ k : ℝ → ℝ, deriv (deriv k) 0 = iteratedDeriv 2 k 0 := fun _ => by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hdd]
    have hadd := iteratedDeriv_add (n := 2) (contDiffAt_const (c := C) |>.mul (hl (-q)))
      (contDiffAt_const (c := ε) |>.mul (hl (-(3 / 4))))
    simp only [Pi.add_def, iteratedDeriv_const_mul_field] at hadd
    rw [hadd, ← hdd, ← hdd, deriv_deriv_norm_sq_rpow hy, deriv_deriv_norm_sq_rpow hy]
    ring
  · intro y h1 h2
    have hy := hne h1.le
    have hr2 : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 hy) 2
    have hterm : ∀ p : ℝ, -1 ≤ p → p ≤ 0 → 136 * ν + δ < -(4 * p * (p + 1)) →
        a p y * (Matrix.of fun i l => G i l y).trace +
          b p y * quadForm (Matrix.of fun i l => G i l y) y + δ / ‖y‖ ^ 2 * (‖y‖ ^ 2) ^ p < 0 := by
      intro p hp1 hp0 hp
      have hb := (abs_le.1
        (rpow_supersolution_le (G := Matrix.of fun i l => G i l y) (hG y hy h2).2 hy (q := p)
        (abs_le.2 ⟨hp1, hp0.trans zero_le_one⟩))).2
      have hpp : δ / ‖y‖ ^ 2 * (‖y‖ ^ 2) ^ p = δ * (‖y‖ ^ 2) ^ (p - 1) := by
        rw [Real.rpow_sub_one hr2.ne']
        ring
      rw [hpp]
      have hpos := Real.rpow_pos_of_pos hr2 (p - 1)
      have := mul_neg_of_neg_of_pos (by linarith : 136 * ν + δ + 4 * p * (p + 1) < 0) hpos
      simp only [a, b]
      linarith
    have t1 := hterm (-q) (by linarith) (by linarith) (by nlinarith)
    have t2 := hterm (-(3 / 4)) (by norm_num) (by norm_num)
      (by nlinarith [sq_nonneg (q - 1 / 2)])
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hC t1.le, mul_neg_of_pos_of_neg hε t2]
  · intro y h1 h2 h3
    have hy := hne h1
    have hq0 : 0 ≤ C * (‖y‖ ^ 2) ^ (-q) := mul_nonneg hC (Real.rpow_nonneg (sq_nonneg _) _)
    rcases h3 with h3 | h3
    · exact (hrφ y hy (h3 ▸ (min_le_left _ _).trans_lt (half_lt_self hr))).trans
        (le_add_of_nonneg_left hq0)
    · refine ((hbd y h3).trans (le_of_eq ?_)).trans
        (le_add_of_nonneg_right (mul_nonneg hε.le (Real.rpow_nonneg (sq_nonneg _) _)))
      rw [hCK, h3, div_self (pow_ne_zero 2 hR.ne'), Real.one_rpow, mul_one]

/-- **Boundedness of a subsolution with a mild potential.**  If `L φ ≥ -C ‖x‖ ^ (-3/2) φ` on the
punctured ball of radius `R`, with `136 ν ≤ 1/4` and `2 C √R ≤ 1/2`, and `φ` is below every
multiple of `‖x‖ ^ (-3/2)` near the origin and at most `K` on the sphere, then `φ ≤ 2 K`. -/
theorem le_of_subsolution {R C ν K : ℝ}
    {G : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ}
    {φ : EuclideanSpace ℝ (Fin 4) → ℝ} (hR : 0 < R) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hν : 136 * ν ≤ 1 / 4) (hCR : 2 * C * R ^ (1 / 2 : ℝ) ≤ 1 / 2)
    (hG : ∀ x, x ≠ 0 → ‖x‖ < R → (Matrix.of fun i l => G i l x).PosSemidef ∧
      ∀ i l, |G i l x - (1 : Matrix (Fin 4) (Fin 4) ℝ) i l| ≤ ν)
    (hφ : ∀ x, x ≠ 0 → ‖x‖ ≤ R → ContDiffAt ℝ 2 φ x)
    (hsub : ∀ x, x ≠ 0 → ‖x‖ < R →
      -(C * (‖x‖ ^ 2) ^ (-(3 / 4) : ℝ)) * φ x ≤ lap G φ x)
    (hgrowth : ∀ ε > 0, ∃ r > 0, ∀ x, x ≠ 0 → ‖x‖ < r → φ x ≤ ε * (‖x‖ ^ 2) ^ (-(3 / 4) : ℝ))
    (hbd : ∀ x, ‖x‖ = R → φ x ≤ K) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) (hxR : ‖x‖ ≤ R) :
    φ x ≤ 2 * K := by
  set L : ℝ := ((R ^ 2) ^ (1 / 4 : ℝ))⁻¹
  have hL : 0 < L := inv_pos.2 (Real.rpow_pos_of_pos (pow_pos hR 2) _)
  have hCL : 2 * C ≤ L / 2 := by
    have hs : (R ^ 2) ^ (1 / 4 : ℝ) = R ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]
      norm_num
    have hpos : 0 < R ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hR _
    simp only [L, hs]
    rw [inv_eq_one_div, div_div, le_div_iff₀ (mul_pos hpos two_pos)]
    linarith
  refine le_of_forall_pos_le_add fun η hη => ?_
  set P : ℝ := (‖x‖ ^ 2) ^ (-(3 / 4) : ℝ) + 2
  have hP : 0 < P := add_pos_of_nonneg_of_pos (Real.rpow_nonneg (sq_nonneg _) _) two_pos
  set ε : ℝ := η / P
  have hε : 0 < ε := div_pos hη hP
  obtain ⟨r, hr, hrφ⟩ := hgrowth ε hε
  set ρ : ℝ := min (r / 2) ‖x‖
  have hρ0 : 0 < ρ := lt_min (half_pos hr) (norm_pos_iff.2 hx)
  have hne : ∀ {y : EuclideanSpace ℝ (Fin 4)}, ρ ≤ ‖y‖ → y ≠ 0 := fun hy h =>
    absurd (by simpa [h] using hy) (not_le.2 hρ0)
  set M : ℝ := K + ε
  have hM : 0 < M := add_pos_of_nonneg_of_pos hK hε
  have hLle : ∀ y : EuclideanSpace ℝ (Fin 4), ‖y‖ ≤ R →
      L * (‖y‖ ^ 2) ^ (1 / 4 : ℝ) ≤ 1 := fun y hy => by
    rw [inv_mul_le_one₀ (Real.rpow_pos_of_pos (pow_pos hR 2) _)]
    exact Real.rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hy 2) (by norm_num)
  have hmain := le_of_barrier (ρ := ρ) (R := R) (G := G)
    (V := fun y => C * (‖y‖ ^ 2) ^ (-(3 / 4) : ℝ)) (φ := φ)
    (h := fun y => M * (2 - L * (‖y‖ ^ 2) ^ (1 / 4 : ℝ)) + ε * (‖y‖ ^ 2) ^ (-(3 / 4) : ℝ))
    (a := fun y => -(M * L) * (2 * (1 / 4 : ℝ) * (‖y‖ ^ 2) ^ ((1 / 4 : ℝ) - 1)) +
      ε * (2 * (-(3 / 4) : ℝ) * (‖y‖ ^ 2) ^ ((-(3 / 4) : ℝ) - 1)))
    (b := fun y =>
      -(M * L) * (4 * (1 / 4 : ℝ) * ((1 / 4 : ℝ) - 1) * (‖y‖ ^ 2) ^ ((1 / 4 : ℝ) - 2)) +
        ε * (4 * (-(3 / 4) : ℝ) * ((-(3 / 4) : ℝ) - 1) * (‖y‖ ^ 2) ^ ((-(3 / 4) : ℝ) - 2)))
    (fun y h1 h2 => (hG y (hne h1.le) h2).1) (fun y h1 h2 => hφ y (hne h1) h2)
    (fun y h1 h2 => ⟨(contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_const.mul
        (contDiffAt_norm_sq_rpow (hne h1) _)))).add
      (contDiffAt_const.mul (contDiffAt_norm_sq_rpow (hne h1) _)),
      add_pos (mul_pos hM (by linarith [hLle y h2]))
        (mul_pos hε (Real.rpow_pos_of_pos (pow_pos (norm_pos_iff.2 (hne h1)) 2) _))⟩) ?_ ?_
    (fun y h1 h2 => hsub y (hne h1.le) h2) ?_ (min_le_right _ _) hxR
  · refine hmain.trans ?_
    have h1 : ε * P = η := div_mul_cancel₀ η hP.ne'
    have h2 : 0 ≤ M * (L * (‖x‖ ^ 2) ^ (1 / 4 : ℝ)) :=
      mul_nonneg hM.le (mul_nonneg hL.le (Real.rpow_nonneg (sq_nonneg _) _))
    simp only [M, P] at h1 h2 ⊢
    linarith
  · intro y h1 _ v
    have hy := hne h1.le
    have hline : ContDiffAt ℝ 2 (fun t : ℝ => y + t • v) 0 :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    have hl : ∀ p : ℝ, ContDiffAt ℝ 2 (fun t : ℝ => (‖y + t • v‖ ^ 2) ^ p) 0 := fun p =>
      ContDiffAt.comp (g := fun z : EuclideanSpace ℝ (Fin 4) => (‖z‖ ^ 2) ^ p) (0 : ℝ)
        (by simpa using contDiffAt_norm_sq_rpow hy p) hline
    have hdd : ∀ k : ℝ → ℝ, deriv (deriv k) 0 = iteratedDeriv 2 k 0 := fun _ => by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : (fun t : ℝ => M * (2 - L * (‖y + t • v‖ ^ 2) ^ (1 / 4 : ℝ)) +
          ε * (‖y + t • v‖ ^ 2) ^ (-(3 / 4) : ℝ)) =
        fun t => M * 2 + (-(M * L) * (‖y + t • v‖ ^ 2) ^ (1 / 4 : ℝ) +
          ε * (‖y + t • v‖ ^ 2) ^ (-(3 / 4) : ℝ)) := by
      funext t
      ring
    rw [hfun, hdd, iteratedDeriv_const_add (by norm_num) (M * 2)]
    have hadd := iteratedDeriv_add (n := 2)
      (contDiffAt_const (c := -(M * L)) |>.mul (hl (1 / 4)))
      (contDiffAt_const (c := ε) |>.mul (hl (-(3 / 4))))
    simp only [Pi.add_def, iteratedDeriv_const_mul_field] at hadd
    rw [hadd, ← hdd, ← hdd, deriv_deriv_norm_sq_rpow hy, deriv_deriv_norm_sq_rpow hy]
    ring
  · intro y h1 h2
    have hy := hne h1.le
    have hr2 : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 hy) 2
    have e1 := (abs_le.1
      (rpow_supersolution_le (G := Matrix.of fun i l => G i l y) (hG y hy h2).2 hy 
        (q := 1 / 4) (by norm_num))).1
    have e2 := (abs_le.1
      (rpow_supersolution_le (G := Matrix.of fun i l => G i l y) (hG y hy h2).2 hy (q := -(3 / 4))
      (by norm_num))).2
    have hexp : (‖y‖ ^ 2) ^ ((1 / 4 : ℝ) - 1) = (‖y‖ ^ 2) ^ (-(3 / 4) : ℝ) := by norm_num
    rw [hexp] at e1
    set p : ℝ := (‖y‖ ^ 2) ^ (-(3 / 4) : ℝ)
    set p' : ℝ := (‖y‖ ^ 2) ^ ((-(3 / 4) : ℝ) - 1)
    set p₂ : ℝ := (‖y‖ ^ 2) ^ ((1 / 4 : ℝ) - 2)
    set p₂' : ℝ := (‖y‖ ^ 2) ^ ((-(3 / 4) : ℝ) - 2)
    set T : ℝ := (Matrix.of fun i l => G i l y).trace
    set Q : ℝ := quadForm (Matrix.of fun i l => G i l y) y
    have hp : 0 < p := Real.rpow_pos_of_pos hr2 _
    have hp' : 0 < p' := Real.rpow_pos_of_pos hr2 _
    set u : ℝ := 2 * (1 / 4 : ℝ) * p * T + 4 * (1 / 4 : ℝ) * ((1 / 4 : ℝ) - 1) * p₂ * Q
    set w : ℝ :=
      2 * (-(3 / 4) : ℝ) * p' * T + 4 * (-(3 / 4) : ℝ) * ((-(3 / 4) : ℝ) - 1) * p₂' * Q
    have hu : p ≤ u := by
      linarith [mul_le_mul_of_nonneg_right hν hp.le]
    have hw : w ≤ -(1 / 2 * p') := by
      linarith [mul_le_mul_of_nonneg_right hν hp'.le]
    have hCR' : C * p * (ε * p) ≤ ε * p' / 4 := by
      have hs : p * p = p' * (‖y‖ ^ 2) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hr2, ← Real.rpow_add hr2]
        norm_num
      have hCy : C * (‖y‖ ^ 2) ^ (1 / 4 : ℝ) ≤ 1 / 4 := by
        refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sq_nonneg _)
          (pow_le_pow_left₀ (norm_nonneg _) h2.le 2) (by norm_num : (0 : ℝ) ≤ 1 / 4)) hC).trans ?_
        rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]
        norm_num
        linarith
      calc C * p * (ε * p) = ε * p' * (C * (‖y‖ ^ 2) ^ (1 / 4 : ℝ)) := by
            rw [show C * p * (ε * p) = C * ε * (p * p) by ring, hs]
            ring
        _ ≤ ε * p' * (1 / 4) := mul_le_mul_of_nonneg_left hCy (mul_pos hε hp').le
        _ = _ := by ring
    have hy4 : 0 ≤ (‖y‖ ^ 2) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (sq_nonneg _) _
    have h2L : C * p * (M * (2 - L * (‖y‖ ^ 2) ^ (1 / 4 : ℝ))) ≤ M * p * (L / 2) :=
      calc C * p * (M * (2 - L * (‖y‖ ^ 2) ^ (1 / 4 : ℝ)))
          ≤ C * p * (M * 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (by linarith [mul_nonneg hL.le hy4]) hM.le) (mul_nonneg hC hp.le)
        _ = M * p * (2 * C) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hCL (mul_pos hM hp).le
    have hgu := mul_le_mul_of_nonneg_left hu (mul_pos hM hL).le
    have hgw := mul_le_mul_of_nonneg_left hw hε.le
    simp only [u] at hgu
    simp only [w] at hgw
    rw [hexp]
    linarith [mul_pos (mul_pos hM hL) hp, mul_pos hε hp']
  · intro y h1 h2 h3
    have hy := hne h1
    have hq0 : 0 ≤ M * (2 - L * (‖y‖ ^ 2) ^ (1 / 4 : ℝ)) :=
      mul_nonneg hM.le (by linarith [hLle y h2])
    rcases h3 with h3 | h3
    · exact (hrφ y hy (h3 ▸ (min_le_left _ _).trans_lt (half_lt_self hr))).trans
        (le_add_of_nonneg_left hq0)
    · refine (hbd y h3).trans ((le_trans ?_ (le_mul_of_one_le_right hM.le
        (by linarith [hLle y h2]))).trans
        (le_add_of_nonneg_right (mul_nonneg hε.le (Real.rpow_nonneg (sq_nonneg _) _))))
      linarith

end Gauge.RemovableSingularity

/-
A Morse barrier of the four-dimensional model one-handlebody.
-/
import Canon.Lemmas.HandleCalculus.Model.Shrink
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.HollowModel
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.PseudoGradient
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# A barrier of the model

Minus the logarithm of the negated height tends to infinity at the boundary of the model and its
critical points lie in the plane of the holed disc, where it is minus the logarithm of the
profile.  The Laplacian of that logarithm is negative, so the second derivative is positive on a
space of dimension three at each of them.  By Sard's theorem a linear function of the plane makes
them non-degenerate, hence finite in number and of index at most one.

## Main results

* `HandleCalculus.Model.exists_modelBarrier`: the barrier, with linear fields at its critical
  points and a common direction of rise with the height near the boundary.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open Canon (IsNondegenerateCriticalPoint linField morseForm)

noncomputable section

namespace HandleCalculus.Model

open Surface.StandardModel

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Minus the logarithm of the negated height. -/
private def negLogHeight (k : ℕ) (q : E4) : ℝ :=
  -Real.log (-height k q)

private theorem isOpen_height_neg (k : ℕ) : IsOpen {q : E4 | height k q < 0} :=
  isOpen_lt (continuous_height k) continuous_const

private theorem contDiffAt_negLogHeight {k : ℕ} {q : E4} (h : height k q < 0) :
    ContDiffAt ℝ ∞ (negLogHeight k) q :=
  (((contDiff_height k).neg.contDiffAt).log (neg_pos.2 h).ne').neg

private theorem contDiffAt_two {k : ℕ} {q : E4} (h : height k q < 0) :
    ContDiffAt ℝ 2 (negLogHeight k) q :=
  (contDiffAt_negLogHeight h).of_le (WithTop.coe_le_coe.2 le_top)

private theorem fderiv_negLogHeight {k : ℕ} {q : E4} (h : height k q < 0) (v : E4) :
    fderiv ℝ (negLogHeight k) q v = fderiv ℝ (height k) q v / -height k q := by
  have hd : HasFDerivAt (negLogHeight k) _ q :=
    ((((contDiff_height k).differentiable (by simp) q).hasFDerivAt.neg).log
      (neg_pos.2 h).ne').neg
  rw [hd.fderiv]
  simp [div_eq_inv_mul]

/-- The rate of a first derivative along a line is given by the second one. -/
private theorem hasDerivAt_fderiv_line {f : E4 → ℝ} {q : E4} (hf : ContDiffAt ℝ 2 f q)
    (u v : E4) :
    HasDerivAt (fun r : ℝ => fderiv ℝ f (q + r • u) v) (fderiv ℝ (fderiv ℝ f) q u v) 0 := by
  have h1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) q) q :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun r : ℝ => fderiv ℝ f (q + r • u)) (fderiv ℝ (fderiv ℝ f) q u) 0 :=
    h1.hasLineDerivAt u
  simpa using h2.clm_apply (hasDerivAt_const (0 : ℝ) v)

/-- The derivative of the height along the last two axes. -/
private theorem fderiv_height_single (k : ℕ) (q : E4) {j : Fin 4} (hj : j = 2 ∨ j = 3) :
    fderiv ℝ (height k) q (EuclideanSpace.single j 1) = 2 * q j := by
  have h1 : HasDerivAt (fun t : ℝ => height k (q + t • EuclideanSpace.single j 1))
      (fderiv ℝ (height k) q (EuclideanSpace.single j 1)) 0 :=
    ((contDiff_height k).differentiable (by simp) q).hasFDerivAt.hasLineDerivAt _
  have h2 : HasDerivAt (fun t : ℝ => height k q + (2 * q j * t + t ^ 2)) (2 * q j) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (2 * q j)).add
      ((hasDerivAt_id (0 : ℝ)).pow 2)).const_add (height k q)
  refine h1.unique (h2.congr_of_eventuallyEq (.of_forall fun t => ?_))
  rcases hj with rfl | rfl <;> simp [height] <;> ring

/-- The second derivative paired with one of the last two axes, where that coordinate vanishes. -/
private theorem hessian_single {k : ℕ} {q : E4} (hq : height k q < 0) {j : Fin 4}
    (hj : j = 2 ∨ j = 3) (h0 : q j = 0) (u : E4) :
    fderiv ℝ (fderiv ℝ (negLogHeight k)) q u (EuclideanSpace.single j 1) =
      2 * u j / -height k q := by
  have hev : (fun r : ℝ => fderiv ℝ (negLogHeight k) (q + r • u) (EuclideanSpace.single j 1))
      =ᶠ[𝓝 0] fun r => (2 * u j * r) * (-height k (q + r • u))⁻¹ := by
    have ht : ∀ᶠ r : ℝ in 𝓝 0, height k (q + r • u) < 0 :=
      ((continuous_height k).comp (by fun_prop : Continuous fun r : ℝ => q + r • u)).continuousAt
        |>.eventually_lt continuousAt_const (by simpa using hq)
    filter_upwards [ht] with r hr
    rw [fderiv_negLogHeight hr, fderiv_height_single k _ hj]
    rw [PiLp.add_apply, PiLp.smul_apply, h0, zero_add, smul_eq_mul, div_eq_mul_inv]
    ring
  have hd : DifferentiableAt ℝ (fun r : ℝ => (-height k (q + r • u))⁻¹) 0 := by
    refine DifferentiableAt.inv ?_ (by simpa using hq.ne)
    exact (((contDiff_height k).differentiable (by simp)).comp
      (by fun_prop : Differentiable ℝ fun r : ℝ => q + r • u)).neg 0
  have h2 := hasDerivAt_mul_of_eq_zero ((hasDerivAt_id (0 : ℝ)).const_mul (2 * u j)) (by simp) hd
  have h3 := ((hasDerivAt_fderiv_line (contDiffAt_two hq) u _).congr_of_eventuallyEq hev.symm)
  rw [h3.unique h2]
  simp [div_eq_mul_inv]

/-- The second derivative along a line on which the function is minus a sum of logarithms of
quadratic functions. -/
private theorem hessian_sum_log {ι : Type*} [Fintype ι] {f : E4 → ℝ} {q w : E4}
    (hf : ContDiffAt ℝ 2 f q) (α β γ : ι → ℝ) (hα : ∀ a, 0 < α a)
    (hS : ∀ᶠ t : ℝ in 𝓝 0, f (q + t • w) = -∑ a, Real.log (α a + β a * t + γ a * t ^ 2)) :
    fderiv ℝ (fderiv ℝ f) q w w = -∑ a, (2 * γ a * α a - β a ^ 2) / α a ^ 2 := by
  have hg : ∀ a, ∀ r : ℝ, HasDerivAt (fun t => α a + β a * t + γ a * t ^ 2)
      (β a + 2 * γ a * r) r := fun a r => by
    have h1 := ((hasDerivAt_id r).const_mul (β a)).const_add (α a)
    have h2 := ((hasDerivAt_id r).pow 2).const_mul (γ a)
    exact ((h1.add h2).congr_deriv (by simp; ring)).congr_of_eventuallyEq
      (.of_forall fun t => by simp)
  have hne : ∀ᶠ t : ℝ in 𝓝 0, ∀ a, α a + β a * t + γ a * t ^ 2 ≠ 0 :=
    eventually_all.2 fun a => (hg a 0).continuousAt.eventually_ne (by simpa using (hα a).ne')
  have hl : ContinuousAt (fun r : ℝ => q + r • w) 0 := by fun_prop
  have hdf : ∀ᶠ r : ℝ in 𝓝 0, DifferentiableAt ℝ f (q + r • w) := by
    have := (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt two_ne_zero
    exact hl.eventually (by simpa using this)
  have hev : ∀ᶠ r : ℝ in 𝓝 0, fderiv ℝ f (q + r • w) w =
      -∑ a, (β a + 2 * γ a * r) / (α a + β a * r + γ a * r ^ 2) := by
    filter_upwards [hdf, hne, hS.eventually_nhds] with r h1 h2 h3
    have hl : HasDerivAt (fun t : ℝ => q + t • w) w r := by
      simpa using ((hasDerivAt_id r).smul_const w).const_add q
    refine (h1.hasFDerivAt.comp_hasDerivAt r hl).unique ?_
    exact (HasDerivAt.fun_sum fun a _ => (hg a r).log (h2 a)).neg.congr_of_eventuallyEq h3
  have h4 : HasDerivAt (fun r => -∑ a, (β a + 2 * γ a * r) / (α a + β a * r + γ a * r ^ 2))
      (-∑ a, (2 * γ a * α a - β a ^ 2) / α a ^ 2) 0 := by
    refine (HasDerivAt.fun_sum fun a _ => ?_).neg
    have := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * γ a)).const_add (β a)).div (hg a 0)
      (by simpa using (hα a).ne')
    simp only [id, mul_zero, add_zero, zero_pow two_ne_zero, mul_one, ← sq] at this
    exact this
  exact ((hasDerivAt_fderiv_line hf w w).congr_of_eventuallyEq (EventuallyEq.symm hev)).unique h4

/-- **The Laplacian of the logarithm of the profile is negative**: on the plane of the holed disc
the second derivative is positive along one of the two axes. -/
private theorem hessian_plane_pos {k : ℕ} {q : E4} (hq : height k q < 0) (h2 : q 2 = 0)
    (h3 : q 3 = 0) : ∃ a b : ℝ, 0 < fderiv ℝ (fderiv ℝ (negLogHeight k)) q
      !₂[a, b, 0, 0] !₂[a, b, 0, 0] := by
  have hP : 0 < profile k (q 0) (q 1) := by simpa [height, h2, h3] using hq
  obtain ⟨hu, hh⟩ := profile_nonneg_iff.1 hP.le
  have hne := mt profile_eq_zero_iff.2 hP.ne'
  push Not at hne
  let c : Fin k → ℝ := fun i => -1 + (2 * (i : ℝ) + 1) / k
  let α : Option (Fin k) → ℝ := fun o =>
    o.elim (1 - q 0 ^ 2 - q 1 ^ 2) fun i => hole k i (q 0) (q 1)
  let β : ℝ → ℝ → Option (Fin k) → ℝ := fun a b o =>
    o.elim (-2 * (q 0 * a + q 1 * b)) fun i => 2 * ((q 0 - c i) * a + q 1 * b)
  let γ : ℝ → ℝ → Option (Fin k) → ℝ := fun a b o =>
    o.elim (-(a ^ 2 + b ^ 2)) fun _ => a ^ 2 + b ^ 2
  have hα : ∀ o, 0 < α o := fun o => by
    cases o with
    | none => exact hu.lt_of_ne' hne.1
    | some i => exact (hh i).lt_of_ne' (hne.2 i)
  have key : ∀ a b, fderiv ℝ (fderiv ℝ (negLogHeight k)) q !₂[a, b, 0, 0] !₂[a, b, 0, 0] =
      -∑ o, (2 * γ a b o * α o - β a b o ^ 2) / α o ^ 2 := fun a b => by
    refine hessian_sum_log (contDiffAt_two hq) α (β a b) (γ a b) hα ?_
    have hpos : ∀ᶠ t : ℝ in 𝓝 0, ∀ o, 0 < α o + β a b o * t + γ a b o * t ^ 2 :=
      eventually_all.2 fun o =>
        (by fun_prop : Continuous fun t : ℝ => α o + β a b o * t + γ a b o * t ^ 2).continuousAt
          |> fun hc => continuousAt_const.eventually_lt hc (by simpa using hα o)
    filter_upwards [hpos] with t ht
    have e : -height k (q + t • !₂[a, b, 0, 0]) =
        ∏ o, (α o + β a b o * t + γ a b o * t ^ 2) := by
      rw [Fintype.prod_option]
      simp only [height, profile_eq, PiLp.add_apply, PiLp.smul_apply,
        Matrix.cons_val, h2, h3, smul_eq_mul, mul_zero, add_zero, Option.elim, α, β, γ]
      rw [show ∏ i : Fin k, (hole k i (q 0) (q 1) + 2 * ((q 0 - c i) * a + q 1 * b) * t +
          (a ^ 2 + b ^ 2) * t ^ 2) = ∏ i : Fin k, hole k i (q 0 + t * a) (q 1 + t * b) from
        Finset.prod_congr rfl fun i _ => by simp only [hole, c]; ring]
      ring
    rw [negLogHeight, e, Real.log_prod fun o _ => (ht o).ne']
  by_contra hcon
  push Not at hcon
  have hlt : ∑ o, ((2 * γ 1 0 o * α o - β 1 0 o ^ 2) / α o ^ 2 +
      (2 * γ 0 1 o * α o - β 0 1 o ^ 2) / α o ^ 2) < 0 := by
    refine Finset.sum_neg (fun o _ => ?_) Finset.univ_nonempty
    rw [← add_div]
    refine div_neg_of_neg_of_pos ?_ (pow_pos (hα o) 2)
    cases o with
    | none =>
      simp only [Option.elim, α, β, γ]
      nlinarith
    | some i =>
      simp only [Option.elim, α, β, γ, hole, c]
      nlinarith [pow_pos (radius_pos i) 2]
  rw [Finset.sum_add_distrib] at hlt
  linarith [hcon 1 0, hcon 0 1, key 1 0, key 0 1]

/-- Near a non-degenerate zero of the differential a function rises along the linear field of
coordinates in which the second derivative is standard. -/
private theorem eventually_rise_linField {f : E4 → ℝ} {z : E4} (hf : ContDiffAt ℝ 2 f z)
    (h0 : fderiv ℝ f z = 0) {i : ℕ} (A : E4 ≃L[ℝ] E4)
    (hA : ∀ y, morseForm i (A y) = (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) z y y) :
    ∀ᶠ x in 𝓝[≠] z, 0 < fderiv ℝ f x (A.symm (linField i (A (x - z)))) := by
  set H := fderiv ℝ (fderiv ℝ f) z
  let B : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ E4 E4 ℝ).flip (A.symm : E4 →L[ℝ] E4)).comp
      (H.comp (A.symm : E4 →L[ℝ] E4))
  have hs : ∀ u v, B u v = B v u := fun u v => hf.isSymmSndFDerivAt (by simp) _ _
  have hB : ∀ y, B y (linField i y) = 2 * ‖y‖ ^ 2 := Canon.apply_linField_self hs fun y => by
    have := hA (A.symm y)
    rw [A.apply_symm_apply] at this
    show H (A.symm y) (A.symm y) = _
    linarith
  set C := ‖(A.symm : E4 →L[ℝ] E4)‖
  have hC : ∀ y, ‖A.symm y‖ ≤ C * ‖y‖ := (A.symm : E4 →L[ℝ] E4).le_opNorm
  have hd : HasFDerivAt (fderiv ℝ f) H z :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  filter_upwards [nhdsWithin_le_nhds (hd.isLittleO.bound (inv_pos.2 (by positivity :
    (0 : ℝ) < C ^ 2 + 1))), self_mem_nhdsWithin] with x hx hne
  set y := A (x - z)
  have hy : 0 < ‖y‖ := norm_pos_iff.2 fun h => hne (sub_eq_zero.1
    ((map_eq_zero_iff A A.injective).1 h))
  set w := A.symm (linField i y)
  have hw : ‖w‖ ≤ C * ‖y‖ := (hC _).trans_eq (by rw [Canon.norm_linField])
  have hxz : ‖x - z‖ ≤ C * ‖y‖ := (A.symm_apply_apply (x - z)) ▸ hC y
  rw [h0, sub_zero] at hx
  have h1 : |fderiv ℝ f x w - H (x - z) w| ≤ (C ^ 2 + 1)⁻¹ * (C * ‖y‖) * (C * ‖y‖) := by
    refine ((fderiv ℝ f x - H (x - z)).le_opNorm w).trans ?_
    exact mul_le_mul (hx.trans (mul_le_mul_of_nonneg_left hxz (by positivity))) hw
      (norm_nonneg _) (by positivity)
  have h2 : H (x - z) w = 2 * ‖y‖ ^ 2 := by
    rw [← hB y]
    show _ = H (A.symm y) (A.symm (linField i y))
    rw [A.symm_apply_apply]
  have h3 : (C ^ 2 + 1)⁻¹ * (C * ‖y‖) * (C * ‖y‖) ≤ ‖y‖ ^ 2 := by
    rw [show (C ^ 2 + 1)⁻¹ * (C * ‖y‖) * (C * ‖y‖) = C ^ 2 / (C ^ 2 + 1) * ‖y‖ ^ 2 by
      rw [div_eq_inv_mul]; ring]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    rw [div_le_one (by positivity)]
    linarith
  show 0 < fderiv ℝ f x w
  nlinarith [abs_le.1 h1, pow_pos hy 2]

/-- The inclusion of the plane of the holed disc. -/
private def planeInc : E2 →L[ℝ] E4 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight (EuclideanSpace.single 1 1)

private theorem planeInc_proj {q : E4} (h2 : q 2 = 0) (h3 : q 3 = 0) :
    planeInc !₂[q 0, q 1] = q := by
  ext i
  fin_cases i <;> simp [planeInc, h2, h3]

/-- For some linear function of the plane all critical points of the difference are
non-degenerate. -/
private theorem exists_regular_planar (k : ℕ) : ∃ ℓ : E4 →L[ℝ] ℝ,
    ∀ q, height k q < 0 → fderiv ℝ (negLogHeight k) q = ℓ → q 2 = 0 ∧ q 3 = 0 ∧
      Function.Injective (fderiv ℝ (fderiv ℝ (negLogHeight k)) q) := by
  let Φ : (E4 →L[ℝ] ℝ) →L[ℝ] E2 :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).smulRight
        (EuclideanSpace.single 0 1) +
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)).smulRight
        (EuclideanSpace.single 1 1)
  set G : E2 → E2 := fun x => Φ (fderiv ℝ (negLogHeight k) (planeInc x))
  set G' : E2 → E2 →L[ℝ] E2 := fun x =>
    Φ.comp ((fderiv ℝ (fderiv ℝ (negLogHeight k)) (planeInc x)).comp planeInc)
  set s : Set E2 := {x | height k (planeInc x) < 0 ∧ (G' x).det = 0}
  have hnull : MeasureTheory.volume (G '' s) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume
      (fun x hx => (Φ.hasFDerivAt.comp x
        ((((contDiffAt_two hx.1).fderiv_right (m := 1) le_rfl).differentiableAt
          (by simp)).hasFDerivAt.comp x planeInc.hasFDerivAt)).hasFDerivWithinAt)
      fun x hx => hx.2
  obtain ⟨a, ha⟩ : ∃ a, a ∉ G '' s := by
    by_contra hcon
    push Not at hcon
    rw [eq_univ_of_forall hcon, MeasureTheory.Measure.measure_univ_eq_zero] at hnull
    exact NeZero.ne MeasureTheory.volume hnull
  refine ⟨a 0 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 0 +
    a 1 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 1, fun q hq hcrit => ?_⟩
  have hz : ∀ j : Fin 4, j = 2 ∨ j = 3 → q j = 0 := fun j hj => by
    have h := congrArg (fun L : E4 →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) hcrit
    simp only [fderiv_negLogHeight hq, fderiv_height_single k q hj] at h
    rcases hj with rfl | rfl <;> simpa [hq.ne] using h
  have h2 := hz 2 (Or.inl rfl)
  have h3 := hz 3 (Or.inr rfl)
  have hx := planeInc_proj h2 h3
  have hGa : G !₂[q 0, q 1] = a := by
    simp only [G, hx, hcrit]
    ext i
    fin_cases i <;> simp [Φ]
  have hdet : (G' !₂[q 0, q 1]).det ≠ 0 := fun h0 => ha ⟨_, ⟨by rwa [hx], h0⟩, hGa⟩
  have hinj : Function.Injective (G' !₂[q 0, q 1]) :=
    (LinearMap.equivOfDetNeZero _ hdet).injective
  refine ⟨h2, h3, (injective_iff_map_eq_zero _).2 fun u hu => ?_⟩
  have hu2 : u 2 = 0 := by
    simpa [hu, hq.ne] using (hessian_single hq (Or.inl rfl) h2 u).symm
  have hu3 : u 3 = 0 := by
    simpa [hu, hq.ne] using (hessian_single hq (Or.inr rfl) h3 u).symm
  have he := planeInc_proj hu2 hu3
  have hy : (!₂[u 0, u 1] : E2) = 0 := hinj (by
    simp only [G', ContinuousLinearMap.comp_apply, he, hx, hu, map_zero])
  rw [← he, hy, map_zero]

/-- The second derivative at a critical point is positive on a space of dimension three. -/
private theorem exists_pos_space {k : ℕ} {q : E4} (hq : height k q < 0) (h2 : q 2 = 0)
    (h3 : q 3 = 0) : ∃ P : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E4, ∀ x, x ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (negLogHeight k)) q (P x) (P x) := by
  obtain ⟨a, b, hab⟩ := hessian_plane_pos hq h2 h3
  set H := fderiv ℝ (fderiv ℝ (negLogHeight k)) q with hH
  have hs : ∀ u v, H u v = H v u := (contDiffAt_two hq).isSymmSndFDerivAt (by simp)
  refine ⟨{ toFun := fun x => x 0 • !₂[a, b, 0, 0] + x 1 • EuclideanSpace.single 2 1 +
              x 2 • EuclideanSpace.single 3 1
            map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
            map_smul' := fun r x => by simp [mul_smul] }, fun x hx => ?_⟩
  have e2 := fun u => hessian_single hq (j := 2) (Or.inl rfl) h2 u
  have e3 := fun u => hessian_single hq (j := 3) (Or.inr rfl) h3 u
  simp only [← hH] at e2 e3
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, add_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, e2, e3,
    hs (EuclideanSpace.single 2 1) !₂[a, b, 0, 0], hs (EuclideanSpace.single 3 1) !₂[a, b, 0, 0]]
  simp only [Matrix.cons_val, PiLp.single_apply, Fin.reduceEq, if_false, if_true,
    mul_zero, zero_div, add_zero, zero_add, mul_one]
  have hD : 0 < 2 / -height k q := div_pos two_pos (neg_pos.2 hq)
  have hx0 : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (PiLp.ext fun i => by fin_cases i <;> simp [hcon.1, hcon.2.1, hcon.2.2])
  rcases hx0 with h | h | h <;>
    nlinarith [mul_self_pos.2 h, mul_self_nonneg (x 0), mul_self_nonneg (x 1),
      mul_self_nonneg (x 2)]

/-- **The barrier of the model**: a smooth function on the interior with finitely many critical
points, deep inside, non-degenerate and rising along linear fields of index at most one, which
near the boundary rises in some direction in which the height rises. -/
theorem exists_modelBarrier (k : ℕ) :
    ∃ (b : EuclideanSpace ℝ (Fin 4) → ℝ) (ε : ℝ) (Z : Finset (EuclideanSpace ℝ (Fin 4))), 0 < ε ∧
      ContDiffOn ℝ ∞ b (interior (Trisection.model k)) ∧
      (∀ q, height k q < 0 → fderiv ℝ b q = 0 → q ∈ Z) ∧
      (∀ z ∈ Z, height k z < -ε ∧ IsNondegenerateCriticalPoint (𝓡 4) b z ∧
        ∃ i, i ≤ 1 ∧ ∃ A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
          ∀ᶠ x in 𝓝[≠] z, 0 < fderiv ℝ b x (A.symm (linField i (A (x - z))))) ∧
      ∀ q, -ε ≤ height k q → height k q < 0 →
        ∃ v, 0 < fderiv ℝ (height k) q v ∧ 0 < fderiv ℝ b q v := by
  obtain ⟨ℓ, hℓ⟩ := exists_regular_planar k
  set b : E4 → ℝ := fun q => negLogHeight k q - ℓ q with hb
  have hsm : ∀ {q}, height k q < 0 → ContDiffAt ℝ ∞ b q := fun hq =>
    (contDiffAt_negLogHeight hq).sub ℓ.contDiff.contDiffAt
  have hdb : ∀ {q}, height k q < 0 → fderiv ℝ b q = fderiv ℝ (negLogHeight k) q - ℓ :=
    fun hq => (((contDiffAt_negLogHeight hq).differentiableAt (by simp)).hasFDerivAt.sub
      ℓ.hasFDerivAt).fderiv
  have hddb : ∀ {q}, height k q < 0 →
      fderiv ℝ (fderiv ℝ b) q = fderiv ℝ (fderiv ℝ (negLogHeight k)) q := fun {q} hq => by
    have he : fderiv ℝ b =ᶠ[𝓝 q] fun x => fderiv ℝ (negLogHeight k) x - ℓ :=
      eventually_of_mem ((isOpen_height_neg k).mem_nhds hq) fun x hx => hdb hx
    rw [he.fderiv_eq]
    exact fderiv_sub_const _
  -- a band along the boundary
  obtain ⟨η, hη, hreg⟩ := exists_regular_band k
  have hK : IsCompact (Trisection.model k ∩ {q | -η ≤ height k q}) :=
    (isCompact_model k).inter_right (isClosed_le continuous_const (continuous_height k))
  obtain ⟨m, hm, hmle⟩ := hK.exists_forall_le' (f := fun q => ‖fderiv ℝ (height k) q‖) (a := 0)
    ((contDiff_height k).continuous_fderiv (by simp)).norm.continuousOn
    fun q hq => norm_pos_iff.2 (hreg q hq.2 (mem_model_iff.1 hq.1))
  obtain ⟨ε, hε, hεη, hεm⟩ : ∃ ε, 0 < ε ∧ ε ≤ η ∧ ε * ‖ℓ‖ < m :=
    ⟨min η (m / (‖ℓ‖ + 1)), lt_min hη (by positivity), min_le_left _ _, by
      have := min_le_right η (m / (‖ℓ‖ + 1))
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith [lt_min hη (div_pos hm (by positivity : (0 : ℝ) < ‖ℓ‖ + 1))]⟩
  have hband : ∀ q, -ε ≤ height k q → height k q < 0 →
      ∃ v, 0 < fderiv ℝ (height k) q v ∧ 0 < fderiv ℝ b q v := fun q h1 h2 => by
    set d := fderiv ℝ (height k) q
    set v := (InnerProductSpace.toDual ℝ E4).symm d
    have hn : ‖v‖ = ‖d‖ := LinearIsometryEquiv.norm_map _ _
    have hdv : d v = ‖d‖ ^ 2 := by
      rw [← hn, ← real_inner_self_eq_norm_sq, InnerProductSpace.toDual_symm_apply]
    have hmd : m ≤ ‖d‖ := hmle q ⟨mem_model_iff.2 h2.le, show -η ≤ height k q by linarith⟩
    have hd0 : 0 < ‖d‖ := hm.trans_le hmd
    refine ⟨v, hdv ▸ pow_pos hd0 2, ?_⟩
    rw [hdb h2, sub_apply, fderiv_negLogHeight h2, show fderiv ℝ (height k) q v = _ from hdv]
    have h3 : ℓ v ≤ ‖ℓ‖ * ‖d‖ := hn ▸ (le_abs_self _).trans (ℓ.le_opNorm v)
    have h4 : -height k q * (‖ℓ‖ * ‖d‖) < ‖d‖ ^ 2 := by
      have h5 : -height k q * ‖ℓ‖ ≤ ε * ‖ℓ‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      nlinarith
    have h6 : ‖ℓ‖ * ‖d‖ < ‖d‖ ^ 2 / -height k q := by
      rw [lt_div_iff₀ (neg_pos.2 h2)]
      linarith
    linarith
  -- the critical points
  have hdeep : ∀ q, height k q < 0 → fderiv ℝ b q = 0 → height k q < -ε := fun q h1 h0 => by
    by_contra h
    obtain ⟨v, -, hv⟩ := hband q (not_lt.1 h) h1
    simp [h0] at hv
  have hcrit : ∀ q, height k q < 0 → fderiv ℝ b q = 0 →
      IsNondegenerateCriticalPoint (𝓡 4) b q ∧
        ∃ i, i ≤ 1 ∧ ∃ A : E4 ≃L[ℝ] E4,
          ∀ᶠ x in 𝓝[≠] q, 0 < fderiv ℝ b x (A.symm (linField i (A (x - q)))) := by
    intro q h1 h0
    obtain ⟨h2, h3, hinj⟩ := hℓ q h1 (sub_eq_zero.1 ((hdb h1).symm.trans h0))
    obtain ⟨P, hP⟩ := exists_pos_space h1 h2 h3
    rw [← hddb h1] at hinj hP
    have h2b : ContDiffAt ℝ 2 b q := (hsm h1).of_le (WithTop.coe_le_coe.2 le_top)
    obtain ⟨i, A, -, hA⟩ := Canon.exists_linearEquiv_morseForm _
      (fun u v => h2b.isSymmSndFDerivAt (by simp) u v) hinj
    refine ⟨⟨BoundarylessManifold.isInteriorPoint, contMDiffAt_iff_contDiffAt.2 h2b,
      ⟨mdifferentiableAt_iff_differentiableAt.2 (h2b.differentiableAt two_ne_zero), by
        rw [mfderiv_eq_fderiv]; exact h0⟩, fun u hu => ?_⟩,
      i, HollowModel.index_le_one hA hP, A, eventually_rise_linField h2b h0 A hA⟩
    exact (injective_iff_map_eq_zero _).1 hinj u (ContinuousLinearMap.ext fun v => by
      simpa [Canon.chartHessian, chartAt_self_eq] using hu v)
  set C : Set E4 := {q | height k q ≤ -ε ∧ fderiv ℝ b q = 0}
  have hCne : ∀ q ∈ C, height k q < 0 := fun q hq => by linarith [hq.1]
  have hdeepK : IsCompact {q | height k q ≤ -ε} :=
    (isCompact_model k).of_isClosed_subset (isClosed_le (continuous_height k) continuous_const)
      fun q (hq : height k q ≤ -ε) => mem_model_iff.2 (by linarith)
  have hcont : ContinuousOn (fderiv ℝ b) {q | height k q ≤ -ε} := fun q hq =>
    (((hsm (show height k q < 0 by linarith [show height k q ≤ -ε from hq])).fderiv_right
      (m := ∞) le_rfl).continuousAt).continuousWithinAt
  have hCc : IsCompact C :=
    hdeepK.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed hdeepK.isClosed isClosed_singleton) fun q hq => hq.1
  have hiso : ∀ q ∈ C, ∀ᶠ x in 𝓝 q, x ∈ C → x = q := fun q hq => by
    obtain ⟨-, i, -, A, hA⟩ := hcrit q (hCne q hq) hq.2
    filter_upwards [eventually_nhdsWithin_iff.1 hA] with x hx hxC
    by_contra hne
    simpa [hxC.2] using hx hne
  obtain ⟨t, -, hcov⟩ := hCc.elim_nhds_subcover (fun q => {x | x ∈ C → x = q}) hiso
  have hfin : C.Finite := t.finite_toSet.subset fun x hx => by
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hcov hx)
    exact (hxq hx).symm ▸ hq
  refine ⟨b, ε, hfin.toFinset, hε, fun q hq => ?_, fun q h1 h0 => ?_, fun z hz => ?_, hband⟩
  · rw [interior_model] at hq
    exact (hsm hq).contDiffWithinAt
  · exact hfin.mem_toFinset.2 ⟨(hdeep q h1 h0).le, h0⟩
  · rw [Finite.mem_toFinset] at hz
    exact ⟨hdeep z (hCne z hz) hz.2, hcrit z (hCne z hz) hz.2⟩

end HandleCalculus.Model

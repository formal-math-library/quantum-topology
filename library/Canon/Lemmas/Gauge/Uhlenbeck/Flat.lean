/-
Connection forms that are flat on the unit ball are pure gauge there.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.Basic
import Canon.Lemmas.Analysis.CStarAlgebra.UnitaryEquation
import Canon.Lemmas.Analysis.LineTransport
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The flat case of gauge fixing

For a smooth connection form `A` on `ℝ⁴` the transport `W` along the rays from the origin is
smooth, takes its values in the group and has `t ↦ W (t x)` as a solution of `w' = w (x · A)`.
Where the curvature vanishes along the whole ray the differential of `W` is `W A`, so that the
gauge transformation `W⋆` carries `A` to zero on the unit ball if `A` is flat there.

## Main results

* `Gauge.Uhlenbeck.exists_radialTransport`: transport along the rays.
* `Gauge.Uhlenbeck.exists_gauge_eq_zero_of_curv_eq_zero`: the flat case of gauge fixing.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Gauge.Uhlenbeck

variable {𝔹 : Type*} [CStarAlgebra 𝔹]

/-- The field whose integral curves from `(0, 1)` are the rays with the transport along them. -/
def rayField (A : Fin 4 → (Fin 4 → ℝ) → 𝔹) (p : (Fin 4 → ℝ) × 𝔹) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) × 𝔹 :=
  (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)).prod
    (∑ i, (ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ).smulRight (p.2 * A i p.1))

/-- The value of the ray field on a vector. -/
theorem rayField_apply (A : Fin 4 → (Fin 4 → ℝ) → 𝔹) (p : (Fin 4 → ℝ) × 𝔹) (v : Fin 4 → ℝ) :
    rayField A p v = (v, p.2 * ∑ i, v i • A i p.1) := by
  simp [rayField, Finset.mul_sum]

/-- The ray field is as smooth as the form. -/
theorem contDiff_rayField {A : Fin 4 → (Fin 4 → ℝ) → 𝔹} (hA : ∀ i, ContDiff ℝ ∞ (A i)) :
    ContDiff ℝ ∞ (rayField A) := by
  refine contDiff_clm_apply_iff.2 fun v => ?_
  simp only [rayField_apply]
  exact contDiff_const.prodMk (contDiff_snd.mul
    (ContDiff.sum fun i _ => ((hA i).comp contDiff_fst).const_smul (v i)))

variable [FiniteDimensional ℂ 𝔹] {G : Submonoid 𝔹} {𝔤 : Submodule ℝ 𝔹}
  {A : Fin 4 → (Fin 4 → ℝ) → 𝔹}

/-- Transport along the rays from the origin by a smooth connection form is smooth and takes its
values in the group. -/
theorem exists_radialTransport (hG : GaugeGroup G 𝔤) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hg : ∀ i x, A i x ∈ 𝔤) :
    ∃ W : (Fin 4 → ℝ) → 𝔹, ContDiff ℝ ∞ W ∧ (∀ x, W x ∈ G) ∧
      ∀ x t, HasDerivAt (fun s : ℝ => W (s • x))
        (W (t • x) * ∑ i, x i • A i (t • x)) t := by
  have : FiniteDimensional ℝ 𝔹 := FiniteDimensional.complexToReal 𝔹
  have hcont : ∀ x : Fin 4 → ℝ, Continuous fun t : ℝ => ∑ i, x i • A i (t • x) := fun x =>
    continuous_finsetSum _ fun i _ =>
      ((hA i).continuous.comp (continuous_id.smul continuous_const)).const_smul (x i)
  have hmem : ∀ (x : Fin 4 → ℝ) (t : ℝ), ∑ i, x i • A i (t • x) ∈ 𝔤 := fun x t =>
    sum_mem fun i _ => 𝔤.smul_mem _ (hg i _)
  choose h h0 hun hd using fun x : Fin 4 → ℝ =>
    UnitaryEquation.exists_solution (hcont x) fun t => hG.star_eq_neg _ (hmem x t)
  have hL : ContDiffOn ℝ ∞ (rayField A) univ := (contDiff_rayField hA).contDiffOn
  set e : (Fin 4 → ℝ) × 𝔹 := (0, 1) with he
  let W : (Fin 4 → ℝ) → 𝔹 := fun x => (LineTransport.endPoint univ (rayField A) e x).2
  have hcurve : ∀ (x : Fin 4 → ℝ) (c : ℝ),
      LineTransport.IsCurve univ (rayField A) (c • x) fun s => (s • (c • x), h x (c * s)) :=
    fun x c s _ => by
      refine ⟨mem_univ _, ?_⟩
      rw [rayField_apply]
      refine HasDerivAt.prodMk (by simpa using (hasDerivAt_id s).smul_const (c • x)) ?_
      refine ((hd x (c * s)).scomp s ((hasDerivAt_id s).const_mul c)).congr_deriv ?_
      simp only [mul_one, Finset.mul_sum, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, smul_smul,
        mul_smul_comm, mul_comm s c]
  have hW : ∀ x c, W (c • x) = h x c := fun x c => by
    simp only [W]
    rw [LineTransport.endPoint_eq isOpen_univ hL (hcurve x c) (x := e) (by simp [he, h0])]
    simp
  refine ⟨W, ?_, fun x => ?_, fun x t => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    have h1 := LineTransport.contDiffAt_endPoint isOpen_univ hL (hcurve x 1)
    rw [one_smul, show ((0 : ℝ) • x, h x (1 * 0)) = e by simp [he, h0]] at h1
    exact (h1.comp x (contDiffAt_const.prodMk contDiffAt_id)).snd
  · rw [← one_smul ℝ x, hW]
    exact hG.transport_mem (h x) _ (h0 x) (hcont x) (hmem x) (hd x) 1
  · rw [hW, show (fun s : ℝ => W (s • x)) = h x from funext (hW x)]
    exact hd x t

omit [FiniteDimensional ℂ 𝔹] in
/-- If `t ↦ W (t x)` solves `w' = w (x · A)` on every ray, the differential of `W` is `W A` at
the end of every ray along which the curvature vanishes. -/
theorem pd_eq_mul_of_hasDerivAt {W : (Fin 4 → ℝ) → 𝔹} (hW : ContDiff ℝ ∞ W)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hU : ∀ x, W x ∈ unitary 𝔹)
    (hskew : ∀ i x, star (A i x) = -A i x)
    (hd : ∀ x t, HasDerivAt (fun s : ℝ => W (s • x)) (W (t • x) * ∑ i, x i • A i (t • x)) t)
    {x : Fin 4 → ℝ} (j : Fin 4)
    (hcurv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, curv A i j (t • x) = 0) :
    pd j W x = W x * A j x := by
  set v : Fin 4 → ℝ := Pi.single j 1 with hv
  have hWd : Differentiable ℝ W := hW.differentiable (by simp)
  have hW' : ContDiff ℝ ∞ (fderiv ℝ W) := hW.fderiv_right le_rfl
  have hW'd : Differentiable ℝ (fderiv ℝ W) := hW'.differentiable (by simp)
  have hAd : ∀ i, Differentiable ℝ (A i) := fun i => (hA i).differentiable (by simp)
  -- the Euler identity and its derivative in the direction `v`
  have hEu : ∀ y, fderiv ℝ W y y = W y * ∑ i, y i • A i y := fun y => by
    have h1 : HasDerivAt (fun s : ℝ => W (s • y)) (fderiv ℝ W ((1 : ℝ) • y) ((1 : ℝ) • y)) 1 :=
      (hWd ((1 : ℝ) • y)).hasFDerivAt.comp_hasDerivAt (1 : ℝ)
        ((hasDerivAt_id' (1 : ℝ)).smul_const y)
    simpa using h1.unique (hd y 1)
  have hkey : ∀ y, fderiv ℝ (fderiv ℝ W) y v y + fderiv ℝ W y v =
      fderiv ℝ W y v * (∑ i, y i • A i y) +
        W y * (A j y + ∑ i, y i • fderiv ℝ (A i) y v) := fun y => by
    have hl : HasDerivAt (fun s : ℝ => fderiv ℝ W (y + s • v) (y + s • v))
        (fderiv ℝ (fderiv ℝ W) y v y + fderiv ℝ W y v) 0 := by
      have hc : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
      have h1 := (hW'd (y + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
      simpa using h1.clm_apply hc
    have hr : HasDerivAt (fun s : ℝ => W (y + s • v) * ∑ i, (y + s • v) i • A i (y + s • v))
        (fderiv ℝ W y v * (∑ i, y i • A i y) +
          W y * (A j y + ∑ i, y i • fderiv ℝ (A i) y v)) 0 := by
      have hc : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
      have hs : HasDerivAt (fun s : ℝ => ∑ i, (y + s • v) i • A i (y + s • v))
          (A j y + ∑ i, y i • fderiv ℝ (A i) y v) 0 := by
        have h1 : ∀ i, HasDerivAt (fun s : ℝ => (y + s • v) i • A i (y + s • v))
            (y i • fderiv ℝ (A i) y v + v i • A i y) 0 := fun i => by
          have h2 := (hasDerivAt_pi.1 hc i).smul
            ((hAd i (y + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc)
          simp only [zero_smul, add_zero] at h2
          simpa [Function.comp_def, Pi.smul_def'] using h2
        refine (HasDerivAt.fun_sum fun i _ => h1 i).congr_deriv ?_
        rw [Finset.sum_add_distrib, add_comm]
        congr 1
        rw [Finset.sum_eq_single j (fun i _ hi => by simp [hv, hi]) (by simp)]
        simp [hv]
      have h3 := (hWd (y + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
      simpa [Function.comp_def, Pi.mul_def] using h3.mul hs
    exact hl.unique (by simpa only [hEu] using hr)
  -- the defect along the ray, carried back to the origin
  set φ : ℝ → 𝔹 := fun t => t • (fderiv ℝ W (t • x) v - W (t • x) * A j (t • x)) with hφdef
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ t * ∑ i, x i • A i (t • x)) t := fun t ht => by
    have hy : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ W (s • x) v)
        (fderiv ℝ (fderiv ℝ W) (t • x) x v) t := by
      simpa using ((hW'd _).hasFDerivAt.comp_hasDerivAt t hy).clm_apply (hasDerivAt_const t v)
    have h2 : HasDerivAt (fun s : ℝ => W (s • x) * A j (s • x))
        (W (t • x) * (∑ i, x i • A i (t • x)) * A j (t • x) +
          W (t • x) * fderiv ℝ (A j) (t • x) x) t :=
      (hd x t).mul ((hAd j _).hasFDerivAt.comp_hasDerivAt t hy)
    refine ((hasDerivAt_id' t).smul (h1.sub h2)).congr_deriv ?_
    simp only [hφdef, Pi.sub_apply, one_smul]
    set y := t • x with hy_def
    set a : 𝔹 := ∑ i, y i • A i y with ha
    have hat : t • ∑ i, x i • A i y = a := by
      simp [ha, hy_def, Finset.smul_sum, smul_smul]
    have hcl : ∀ i, y i • (fderiv ℝ (A i) y v - fderiv ℝ (A j) y (Pi.single i 1)) =
        y i • A i y * A j y - A j y * (y i • A i y) := fun i => by
      have h := hcurv t ht i
      simp only [curv, pd, ← hy_def, ← hv] at h
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      congr 1
      rw [← neg_sub (fderiv ℝ (A j) y (Pi.single i 1)), eq_neg_of_add_eq_zero_left h, neg_neg]
    have hdir : fderiv ℝ (A j) y y = ∑ i, y i • fderiv ℝ (A j) y (Pi.single i 1) := by
      conv_lhs => arg 2; rw [pi_eq_sum_univ' y]
      simp
    have hcomm : (∑ i, y i • fderiv ℝ (A i) y v) - fderiv ℝ (A j) y y = a * A j y - A j y * a := by
      rw [hdir, ha, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← smul_sub]; exact hcl i
    have hsym : fderiv ℝ (fderiv ℝ W) y y v = fderiv ℝ (fderiv ℝ W) y v y :=
      (hW.contDiffAt.isSymmSndFDerivAt
        (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)) y v
    calc _ = fderiv ℝ (fderiv ℝ W) y y v
          - (W y * a * A j y + W y * fderiv ℝ (A j) y y)
          + (fderiv ℝ W y v - W y * A j y) := by
          have e1 : t • fderiv ℝ (fderiv ℝ W) y x v = fderiv ℝ (fderiv ℝ W) y y v := by
            rw [← smul_apply, ← map_smul]
          have e2 : t • fderiv ℝ (A j) y x = fderiv ℝ (A j) y y := by rw [← map_smul]
          rw [smul_sub, smul_add, ← smul_mul_assoc, ← mul_smul_comm, hat, ← mul_smul_comm, e1, e2]
      _ = (fderiv ℝ W y v - W y * A j y) * a := by
          have h3 := hkey y
          rw [← ha] at h3
          rw [hsym, eq_sub_of_add_eq h3, sub_eq_iff_eq_add.1 hcomm]
          simp only [mul_add, sub_mul, mul_sub, mul_assoc]
          abel
      _ = _ := by rw [← hat, mul_smul_comm, smul_mul_assoc]
  have hzero : φ 1 * star (W ((1 : ℝ) • x)) = φ 0 * star (W ((0 : ℝ) • x)) := by
    have hd0 : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => φ s * star (W (s • x))) 0 t := fun t ht => by
      refine ((hφ t ht).mul (hd x t).star).congr_deriv ?_
      simp only [star_mul, star_sum, star_smul, star_trivial, hskew, smul_neg,
        Finset.sum_neg_distrib, neg_mul, mul_neg, mul_assoc, add_neg_cancel]
    exact constant_of_has_deriv_right_zero
      (fun t ht => (hd0 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd0 t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  have h1 : φ 1 = 0 := by
    have h := congrArg (· * W ((1 : ℝ) • x)) hzero
    simp only [mul_assoc, Unitary.star_mul_self_of_mem (hU _), mul_one] at h
    rw [h]
    simp [hφdef]
  exact sub_eq_zero.1 (by simpa [hφdef, pd, ← hv] using h1)

/-- **The flat case of gauge fixing**: a smooth connection form whose curvature vanishes on the
closed unit ball is carried to zero there by a smooth gauge transformation with values in the
group. -/
theorem exists_gauge_eq_zero_of_curv_eq_zero (hG : GaugeGroup G 𝔤)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hg : ∀ i x, A i x ∈ 𝔤)
    (hcurv : ∀ i j, ∀ x ∈ unitBall, curv A i j x = 0) :
    ∃ u : (Fin 4 → ℝ) → 𝔹, ContDiff ℝ ∞ u ∧ (∀ x, u x ∈ G) ∧
      ∀ i, ∀ x ∈ unitBall, gaugeAct u A i x = 0 := by
  obtain ⟨W, hWs, hWm, hWd⟩ := exists_radialTransport hG hA hg
  have hskew : ∀ i x, star (A i x) = -A i x := fun i x => hG.star_eq_neg _ (hg i x)
  refine ⟨fun x => star (W x), (starL' ℝ : 𝔹 ≃L[ℝ] 𝔹).contDiff.comp hWs,
    fun x => hG.star_mem _ (hWm x), fun j x hx => ?_⟩
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ unitBall := fun t ht => by
    show ∑ i, (t * x i) ^ 2 ≤ 1
    simp only [mul_pow, ← Finset.mul_sum]
    exact mul_le_one₀ (pow_le_one₀ ht.1 ht.2) (Finset.sum_nonneg fun i _ => sq_nonneg _) hx
  have h := pd_eq_mul_of_hasDerivAt hWs hA (fun y => hG.mem_unitary _ (hWm y)) hskew hWd j
    fun t ht i => hcurv i j _ (hball t ht)
  have hpd : pd j (fun y => star (W y)) x = -(A j x * star (W x)) := by
    show fderiv ℝ (fun y => star (W y)) x (Pi.single j 1) = _
    rw [fderiv_star]
    show star (pd j W x) = _
    rw [h, star_mul, hskew, neg_mul]
  simp only [gaugeAct, hpd, star_star, mul_neg, mul_assoc, add_neg_cancel]

end Gauge.Uhlenbeck

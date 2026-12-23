/-
The linearised operator of the trivial connection over the round cylinder is injective.
-/
import Canon.Lemmas.InstantonFloer.Admissible
import Canon.Lemmas.InstantonFloer.SobolevSections.RoundCylinder
import Canon.Lemmas.InstantonFloer.SobolevSections.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Square integrable solutions over the round cylinder

On the smooth sections with compact support the operator of the trivial connection over the round
cylinder is `d/dt + K` for a symmetric operator `K` that does not depend on the time.  So the square
norm of the image of a section is at least that of its derivative in the time, and a square
integrable section whose image is zero is zero.

## Main results

* `SingularInstanton.RoundCylinder.injOn_zero`: the operator is injective.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology ENNReal
open Metric MeasureTheory Filter

noncomputable section

namespace SingularInstanton

namespace RoundCylinder

open SphereCylinder SobolevData

variable {V : Set ℍ[ℝ]} {φ η ψ : ℝ → ℍ[ℝ] → ℍ[ℝ]}

/-- Derivatives in the time and along the frame commute. -/
theorem deriv_frameDeriv (hφ : φ ∈ testFunctions V) (k : Fin 3) (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    deriv (fun s => frameDeriv k (φ s) x) t =
      frameDeriv k (fun y => deriv (fun s => φ s y) t) x := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  set F : ℝ × ℍ[ℝ] → ℍ[ℝ] := fun p => φ p.1 (‖p.2‖⁻¹ • p.2)
  have hF : ContDiffAt ℝ ∞ F (t, x) :=
    (hφ.1 (t, x) hx0).contDiffAt (isOpen_snd_ne_zero.mem_nhds hx0)
  have hd := ((hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun s => frameDeriv k (φ s) x)
      (fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (0, x * imUnit k)) t := by
    have e := HasFDerivAt.comp_hasDerivAt (f := fun s => (s, x)) t hd
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    have e' := e.clm_apply (hasDerivAt_const t ((0 : ℝ), x * imUnit k))
    refine (e'.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    exact fderiv_radial_snd hφ.1 k s hx
  have h2 : HasFDerivAt (fun y : ℍ[ℝ] => fderiv ℝ F (t, y) (1, 0))
      ((fderiv ℝ (fderiv ℝ F) (t, x)).flip (1, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℍ[ℝ]) x := by
    have e := HasFDerivAt.comp (f := fun y => (t, y)) x hd
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    refine (e.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℍ[ℝ])) x)).congr_fderiv ?_
    ext v : 1
    simp
  rw [h1.deriv, frameDeriv_congr_sphere k (fun y hy => (fderiv_radial_fst hφ.1 t hy).deriv) hx,
    frameDeriv_eq_of_hasFDerivAt k h2]
  have hs := (hF.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top)) (1, 0) (0, x * imUnit k)
  simpa using hs

/-- Integration by parts in the time and along the frame. -/
theorem pairing_deriv_frameDeriv (k : Fin 3) (hη : η ∈ testFunctions V) (hψ : ψ ∈ testFunctions V) :
    pairing (fun t x => deriv (fun s => η s x) t) (fun t => frameDeriv k (ψ t)) =
      pairing (fun t x => deriv (fun s => ψ s x) t) fun t => frameDeriv k (η t) := by
  rw [pairing_frameDeriv k (deriv_mem_testFunctions hη) hψ]
  have h : pairing (fun t x => deriv (fun s => ψ s x) t) (fun t => frameDeriv k (η t)) =
      pairing (fun t => frameDeriv k (η t)) fun t x => deriv (fun s => ψ s x) t :=
    integral_congr_ae (Eventually.of_forall fun p => real_inner_comm _ _)
  rw [h, pairing_deriv (frameDeriv_mem_testFunctions k hη) hψ]
  refine congrArg Neg.neg (integral_congr_ae (ae_norm_eq_one.mono fun p hp => ?_))
  simp only [deriv_frameDeriv hη k p.1 hp]

/-- The derivative in the time of a test function is orthogonal to it. -/
theorem pairing_deriv_self (hψ : ψ ∈ testFunctions V) :
    pairing (fun t x => deriv (fun s => ψ s x) t) ψ = 0 := by
  have h : pairing (fun t x => deriv (fun s => ψ s x) t) ψ =
      pairing ψ fun t x => deriv (fun s => ψ s x) t :=
    integral_congr_ae (Eventually.of_forall fun p => real_inner_comm _ _)
  have := pairing_deriv hψ hψ
  linarith

/-- The inner product of two functions on the cylinder at a point. -/
def innerAt (η ψ : ℝ → ℍ[ℝ] → ℍ[ℝ]) (p : ℝ × EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ⟪η p.1 (toQuaternion p.2), ψ p.1 (toQuaternion p.2)⟫

/-- The derivative in the time of a function on the cylinder. -/
def timeD (ψ : ℝ → ℍ[ℝ] → ℍ[ℝ]) (t : ℝ) (x : ℍ[ℝ]) : ℍ[ℝ] := deriv (fun s => ψ s x) t

/-- The derivative along the frame of a function on the cylinder. -/
def spaceD (k : Fin 3) (ψ : ℝ → ℍ[ℝ] → ℍ[ℝ]) (t : ℝ) : ℍ[ℝ] → ℍ[ℝ] := frameDeriv k (ψ t)

/-- The mixed terms in the square of the norm of the image of a section. -/
def mixedTerms (c : ℝ → ℍ[ℝ] → ℍ[ℝ]) (b : Fin 3 → ℝ → ℍ[ℝ] → ℍ[ℝ]) (k : Fin 3) :
    ℝ × EuclideanSpace ℝ (Fin 4) → ℝ :=
  innerAt (timeD c) (spaceD k (b k)) - innerAt (timeD (b k)) (spaceD k c) +
    innerAt (timeD (b k)) (spaceD (k + 1) (b (k + 2))) -
      innerAt (timeD (b k)) (spaceD (k + 2) (b (k + 1))) - (2 : ℝ) • innerAt (timeD (b k)) (b k)

/-- The integral of the mixed terms is zero. -/
theorem integral_mixedTerms {c : ℝ → ℍ[ℝ] → ℍ[ℝ]} {b : Fin 3 → ℝ → ℍ[ℝ] → ℍ[ℝ]}
    (hc : c ∈ testFunctions V) (hb : ∀ k, b k ∈ testFunctions V) :
    (∀ k, Integrable (mixedTerms c b k) cylinderMeasure) ∧
      ∑ k, ∫ p, mixedTerms c b k p ∂cylinderMeasure = 0 := by
  have hi : ∀ {η ψ}, η ∈ testFunctions V → ψ ∈ testFunctions V →
      Integrable (innerAt η ψ) cylinderMeasure := integrable_inner_testFunctions
  have hd : ∀ {ψ}, ψ ∈ testFunctions V → timeD ψ ∈ testFunctions V := deriv_mem_testFunctions
  have he : ∀ k {ψ}, ψ ∈ testFunctions V → spaceD k ψ ∈ testFunctions V := fun k _ h =>
    frameDeriv_mem_testFunctions k h
  have i1 := fun k => hi (hd hc) (he k (hb k))
  have i2 := fun k => hi (hd (hb k)) (he k hc)
  have i3 := fun k => hi (hd (hb k)) (he (k + 1) (hb (k + 2)))
  have i4 := fun k => hi (hd (hb k)) (he (k + 2) (hb (k + 1)))
  have i5 := fun k => hi (hd (hb k)) (hb k)
  refine ⟨fun k => ((((i1 k).sub (i2 k)).add (i3 k)).sub (i4 k)).sub ((i5 k).smul 2), ?_⟩
  have hm : ∀ k {η ψ}, η ∈ testFunctions V → ψ ∈ testFunctions V →
      ∫ p, innerAt (timeD η) (spaceD k ψ) p ∂cylinderMeasure =
        ∫ p, innerAt (timeD ψ) (spaceD k η) p ∂cylinderMeasure := fun k _ _ h h' =>
    pairing_deriv_frameDeriv k h h'
  have h5 : ∀ k, ∫ p, innerAt (timeD (b k)) (b k) p ∂cylinderMeasure = 0 := fun k =>
    pairing_deriv_self (hb k)
  have hk : ∀ k, ∫ p, mixedTerms c b k p ∂cylinderMeasure =
      ∫ p, innerAt (timeD (b (k + 2))) (spaceD (k + 1) (b k)) p ∂cylinderMeasure -
        ∫ p, innerAt (timeD (b k)) (spaceD (k + 2) (b (k + 1))) p ∂cylinderMeasure := fun k => by
    rw [mixedTerms, integral_sub' ((((i1 k).sub (i2 k)).add (i3 k)).sub (i4 k)) ((i5 k).smul 2),
      integral_sub' (((i1 k).sub (i2 k)).add (i3 k)) (i4 k),
      integral_add' ((i1 k).sub (i2 k)) (i3 k), integral_sub' (i1 k) (i2 k), hm k hc (hb k),
      hm (k + 1) (hb k) (hb (k + 2))]
    simp only [Pi.smul_apply, integral_smul, h5]
    simp
  simp only [hk, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd, zero_add]
  ring

/-- The square of the length of a section at a point. -/
def sqAt (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)) : ℝ :=
  innerAt (fun t => (u t).1) (fun t => (u t).1) p +
    ∑ k, innerAt (fun t => (u t).2 k) (fun t => (u t).2 k) p

theorem integrable_sqAt {u : PairPath} (hu : u ∈ testPairs V) :
    Integrable (sqAt u) cylinderMeasure := by
  have h : ∀ {η ψ}, η ∈ testFunctions V → ψ ∈ testFunctions V →
      Integrable (innerAt η ψ) cylinderMeasure := integrable_inner_testFunctions
  exact (h hu.1 hu.1).add (integrable_finsetSum _ fun k _ => h (hu.2 k) (hu.2 k))

/-- The derivative in the time of a section. -/
def timeDPair (u : PairPath) : PairPath := fun t =>
  (timeD (fun s => (u s).1) t, fun k => timeD (fun s => (u s).2 k) t)

theorem timeDPair_mem {u : PairPath} (hu : u ∈ testPairs V) : timeDPair u ∈ testPairs V :=
  ⟨deriv_mem_testFunctions hu.1, fun k => deriv_mem_testFunctions (hu.2 k)⟩

/-- The square of the norm of the derivative in the time is at most that of the image. -/
theorem integral_timeDPair_le {u : PairPath} (hu : u ∈ testPairs (sphere 0 1)) :
    ∫ p, sqAt (timeDPair u) p ∂cylinderMeasure ≤
      ∫ p, sqAt (cobordismOperator slices (fun _ _ => 1) 0 0 u) p ∂cylinderMeasure := by
  have hDu : cobordismOperator slices (fun _ _ => 1) 0 0 u ∈ testPairs (sphere 0 1) := by
    have hpairs : data.testSections = testPairs (sphere 0 1) := testSections_cylinderData _ 1
    rw [← hpairs] at hu ⊢
    exact cobordismOperator_zero_mem hu
  obtain ⟨hi, h0⟩ := integral_mixedTerms hu.1 hu.2
  have hm := integrable_finsetSum Finset.univ fun k _ => hi k
  have i1 := integrable_sqAt (timeDPair_mem hu)
  have key : ∫ p, (sqAt (timeDPair u) p + 2 * ∑ k, mixedTerms (fun t => (u t).1)
      (fun k t => (u t).2 k) k p) ∂cylinderMeasure ≤
      ∫ p, sqAt (cobordismOperator slices (fun _ _ => 1) 0 0 u) p ∂cylinderMeasure := by
    refine integral_mono_ae (i1.add (hm.const_mul 2)) (integrable_sqAt hDu)
      (ae_norm_eq_one.mono fun p hp => ?_)
    have hn : ∀ v w : ℍ[ℝ], ⟪v, v⟫ + 2 * ⟪v, w⟫ ≤ ⟪v + w, v + w⟫ := fun v w => by
      rw [inner_add_add_self, real_inner_comm v w]
      have := real_inner_self_nonneg (x := w)
      linarith
    obtain ⟨e1, e2⟩ : _ = timeD (fun s => (u s).1) p.1 (toQuaternion p.2) +
        ∑ k, spaceD k (fun s => (u s).2 k) p.1 (toQuaternion p.2) ∧
      ∀ k, _ = timeD (fun s => (u s).2 k) p.1 (toQuaternion p.2) +
        (-spaceD k (fun s => (u s).1) p.1 (toQuaternion p.2) +
          spaceD (k + 1) (fun s => (u s).2 (k + 2)) p.1 (toQuaternion p.2) -
            spaceD (k + 2) (fun s => (u s).2 (k + 1)) p.1 (toQuaternion p.2) -
              (2 : ℝ) • (u p.1).2 k (toQuaternion p.2)) := cobordismOperator_zero_apply u p.1 hp
    have h1 := hn (timeD (fun s => (u s).1) p.1 (toQuaternion p.2))
      (∑ k, spaceD k (fun s => (u s).2 k) p.1 (toQuaternion p.2))
    have h2 : ∀ k, _ := fun k => hn (timeD (fun s => (u s).2 k) p.1 (toQuaternion p.2))
      (-spaceD k (fun s => (u s).1) p.1 (toQuaternion p.2) +
          spaceD (k + 1) (fun s => (u s).2 (k + 2)) p.1 (toQuaternion p.2) -
            spaceD (k + 2) (fun s => (u s).2 (k + 1)) p.1 (toQuaternion p.2) -
              (2 : ℝ) • (u p.1).2 k (toQuaternion p.2))
    simp only [← e1, ← e2] at h1 h2
    have h3 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h2 k
    refine le_trans (le_of_eq ?_) (add_le_add h1 h3)
    have h4 : ∑ k, mixedTerms (fun t => (u t).1) (fun k t => (u t).2 k) k p =
        ⟪timeD (fun s => (u s).1) p.1 (toQuaternion p.2),
          ∑ k, spaceD k (fun s => (u s).2 k) p.1 (toQuaternion p.2)⟫ +
        ∑ k, ⟪timeD (fun s => (u s).2 k) p.1 (toQuaternion p.2),
          -spaceD k (fun s => (u s).1) p.1 (toQuaternion p.2) +
            spaceD (k + 1) (fun s => (u s).2 (k + 2)) p.1 (toQuaternion p.2) -
              spaceD (k + 2) (fun s => (u s).2 (k + 1)) p.1 (toQuaternion p.2) -
                (2 : ℝ) • (u p.1).2 k (toQuaternion p.2)⟫ := by
      rw [inner_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [innerAt, mixedTerms, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        inner_add_right, inner_sub_right, inner_neg_right, inner_smul_right]
      ring
    refine (congrArg (fun r => sqAt (timeDPair u) p + 2 * r) h4).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [sqAt, innerAt, timeDPair]
    ring
  rw [integral_add i1 (hm.const_mul 2), integral_const_mul, integral_finsetSum _ fun k _ => hi k,
    h0] at key
  simpa using key

/-- **Hardy's inequality**, with a factor `δ` that is free. -/
theorem integral_weight_le (hψ : ψ ∈ testFunctions V) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun p => (1 + p.1 ^ 2)⁻¹ * innerAt ψ ψ p) cylinderMeasure ∧
      ∫ p, (1 + p.1 ^ 2)⁻¹ * innerAt ψ ψ p ∂cylinderMeasure ≤
        2 * δ * ∫ p, innerAt ψ ψ p ∂cylinderMeasure +
          2 * δ⁻¹ * ∫ p, innerAt (timeD ψ) (timeD ψ) p ∂cylinderMeasure := by
  have hw : ∀ {c : ℝ → ℝ}, ContDiff ℝ ∞ c → (fun t x => c t • ψ t x) ∈ testFunctions V := fun hc =>
    map_mem_testFunctions (F := fun t _ y => _)
      (fun _ hψ => (hc.comp contDiff_fst).contDiffAt.smul hψ)
      (fun _ _ => smul_zero _) (fun _ _ _ h => by simp [h]) hψ
  have hi : ∀ {η ψ}, η ∈ testFunctions V → ψ ∈ testFunctions V →
      Integrable (innerAt η ψ) cylinderMeasure := integrable_inner_testFunctions
  have hψ' : timeD ψ ∈ testFunctions V := deriv_mem_testFunctions hψ
  have hη := hw Real.contDiff_arctan
  have i0 : Integrable (fun p => (1 + p.1 ^ 2)⁻¹ * innerAt ψ ψ p) cylinderMeasure := by
    refine (hi (hw (c := fun t => (1 + t ^ 2)⁻¹) (ContDiff.inv (by fun_prop) fun t => by
      positivity)) hψ).congr (Eventually.of_forall fun p => ?_)
    exact inner_smul_left _ _ _
  have i1 : Integrable (fun p => Real.arctan p.1 * innerAt (timeD ψ) ψ p) cylinderMeasure := by
    refine (hi hη hψ').congr (Eventually.of_forall fun p => ?_)
    exact (inner_smul_left _ _ _).trans (congrArg _ (real_inner_comm _ _))
  have e1 : ∫ p, innerAt (timeD fun t x => Real.arctan t • ψ t x) ψ p ∂cylinderMeasure =
      ∫ p, Real.arctan p.1 * innerAt (timeD ψ) ψ p ∂cylinderMeasure +
        ∫ p, (1 + p.1 ^ 2)⁻¹ * innerAt ψ ψ p ∂cylinderMeasure := by
    rw [← integral_add i1 i0]
    refine integral_congr_ae (ae_norm_eq_one.mono fun p hp => ?_)
    have hd := (Real.hasDerivAt_arctan p.1).smul
      (((contDiff_line hψ hp).1.differentiable (by simp) p.1).hasDerivAt)
    have hd' : timeD (fun t x => Real.arctan t • ψ t x) p.1 (toQuaternion p.2) = _ := hd.deriv
    refine (congrArg (fun v => ⟪v, ψ p.1 (toQuaternion p.2)⟫) hd').trans ?_
    simp only [innerAt, timeD, inner_add_left, inner_smul_left, RCLike.conj_to_real, one_div]
  have e2 : ∫ p, Real.arctan p.1 * innerAt (timeD ψ) ψ p ∂cylinderMeasure =
      -∫ p, innerAt (timeD fun t x => Real.arctan t • ψ t x) ψ p ∂cylinderMeasure := by
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun p => ?_)) (pairing_deriv hη hψ)
    exact ((inner_smul_left _ _ _).trans (congrArg _ (real_inner_comm _ _))).symm
  refine ⟨i0, ?_⟩
  have e3 : ∫ p, (1 + p.1 ^ 2)⁻¹ * innerAt ψ ψ p ∂cylinderMeasure =
      ∫ p, -2 * (Real.arctan p.1 * innerAt (timeD ψ) ψ p) ∂cylinderMeasure := by
    rw [integral_const_mul]
    linarith
  rw [e3, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi hψ hψ).const_mul _) ((hi hψ' hψ').const_mul _)]
  refine integral_mono (i1.const_mul _) (((hi hψ hψ).const_mul _).add ((hi hψ' hψ').const_mul _))
    fun p => ?_
  set v := ψ p.1 (toQuaternion p.2)
  set w := timeD ψ p.1 (toQuaternion p.2)
  have h1 : |Real.arctan p.1| ≤ 2 := abs_le.2
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan p.1, Real.pi_le_four],
      by linarith [Real.arctan_lt_pi_div_two p.1, Real.pi_le_four]⟩
  have h2 : |Real.arctan p.1 * ⟪w, v⟫| ≤ 2 * (‖w‖ * ‖v‖) := by
    rw [abs_mul]
    exact mul_le_mul h1 (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_two
  have h3 : 0 ≤ δ⁻¹ * (δ * ‖v‖ - ‖w‖) ^ 2 := by positivity
  have h4 : δ⁻¹ * (δ * ‖v‖ - ‖w‖) ^ 2 = δ * ‖v‖ ^ 2 - 2 * (‖w‖ * ‖v‖) + δ⁻¹ * ‖w‖ ^ 2 := by
    field_simp
    ring
  show -2 * (Real.arctan p.1 * ⟪w, v⟫) ≤ 2 * δ * ⟪v, v⟫ + 2 * δ⁻¹ * ⟪w, w⟫
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  linarith [neg_abs_le (Real.arctan p.1 * ⟪w, v⟫)]

/-- The integral of a function against a fixed one is small when its derivative in the time is. -/
theorem abs_pairing_le (hη : η ∈ testFunctions V) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ ψ ∈ testFunctions V, ∀ r > 0, ∀ δ > 0, |pairing η ψ| ≤
      r * δ * ∫ p, innerAt ψ ψ p ∂cylinderMeasure +
        r * δ⁻¹ * ∫ p, innerAt (timeD ψ) (timeD ψ) p ∂cylinderMeasure + r⁻¹ * B := by
  have hi : ∀ {η ψ}, η ∈ testFunctions V → ψ ∈ testFunctions V →
      Integrable (innerAt η ψ) cylinderMeasure := integrable_inner_testFunctions
  have hw : (fun t x => (1 + t ^ 2) • η t x) ∈ testFunctions V :=
    map_mem_testFunctions (F := fun t _ y => _)
      (fun _ hψ => ((ContDiff.comp (g := fun t : ℝ => 1 + t ^ 2) (by fun_prop)
        contDiff_fst).contDiffAt).smul hψ) (fun _ _ => smul_zero _) (fun _ _ _ h => by simp [h]) hη
  have i0 : Integrable (fun p => (1 + p.1 ^ 2) * innerAt η η p) cylinderMeasure :=
    (hi hw hη).congr (Eventually.of_forall fun p => inner_smul_left _ _ _)
  refine ⟨2⁻¹ * ∫ p, (1 + p.1 ^ 2) * innerAt η η p ∂cylinderMeasure,
    mul_nonneg (by norm_num) (integral_nonneg fun p => mul_nonneg (by positivity)
      real_inner_self_nonneg), fun ψ hψ r hr δ hδ => ?_⟩
  obtain ⟨i1, h1⟩ := integral_weight_le hψ hδ
  have h2 : |pairing η ψ| ≤ ∫ p, (r * 2⁻¹ * ((1 + p.1 ^ 2)⁻¹ * innerAt ψ ψ p) +
      r⁻¹ * 2⁻¹ * ((1 + p.1 ^ 2) * innerAt η η p)) ∂cylinderMeasure := by
    refine (abs_integral_le_integral_abs).trans (integral_mono (hi hη hψ).abs
      ((i1.const_mul _).add (i0.const_mul _)) fun p => ?_)
    set v := ψ p.1 (toQuaternion p.2)
    set w := η p.1 (toQuaternion p.2)
    have hm : 0 < 1 + p.1 ^ 2 := by positivity
    have h3 : 0 ≤ (2 * r * (1 + p.1 ^ 2))⁻¹ * (r * ‖v‖ - (1 + p.1 ^ 2) * ‖w‖) ^ 2 := by positivity
    have h4 : (2 * r * (1 + p.1 ^ 2))⁻¹ * (r * ‖v‖ - (1 + p.1 ^ 2) * ‖w‖) ^ 2 =
        r * 2⁻¹ * ((1 + p.1 ^ 2)⁻¹ * ‖v‖ ^ 2) + r⁻¹ * 2⁻¹ * ((1 + p.1 ^ 2) * ‖w‖ ^ 2) -
          ‖w‖ * ‖v‖ := by
      field_simp
      ring
    show |⟪w, v⟫| ≤ r * 2⁻¹ * ((1 + p.1 ^ 2)⁻¹ * ⟪v, v⟫) + r⁻¹ * 2⁻¹ * ((1 + p.1 ^ 2) * ⟪w, w⟫)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    linarith [abs_real_inner_le_norm w v]
  rw [integral_add (i1.const_mul _) (i0.const_mul _), integral_const_mul, integral_const_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ r * 2⁻¹ by positivity)
  refine h2.trans ((add_le_add_left h3 _).trans_eq ?_)
  ring

theorem integral_sqAt {u : PairPath} (hu : u ∈ testPairs V) : ∫ p, sqAt u p ∂cylinderMeasure =
    ∫ p, innerAt (fun t => (u t).1) (fun t => (u t).1) p ∂cylinderMeasure +
      ∑ k, ∫ p, innerAt (fun t => (u t).2 k) (fun t => (u t).2 k) p ∂cylinderMeasure := by
  have h : ∀ {η ψ}, η ∈ testFunctions V → ψ ∈ testFunctions V →
      Integrable (innerAt η ψ) cylinderMeasure := integrable_inner_testFunctions
  rw [← integral_finsetSum _ fun k _ => h (hu.2 k) (hu.2 k), ← integral_add (h hu.1 hu.1)
    (integrable_finsetSum _ fun k _ => h (hu.2 k) (hu.2 k))]
  rfl

/-- The integral of a section against a fixed one is small when its derivative in the time is. -/
theorem abs_integralAgainst_le {η : PairPath} (hη : η ∈ testPairs V) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ u ∈ testPairs V, ∀ r > 0, ∀ δ > 0, |integralAgainst η u| ≤
      r * δ * ∫ p, sqAt u p ∂cylinderMeasure +
        r * δ⁻¹ * ∫ p, sqAt (timeDPair u) p ∂cylinderMeasure + r⁻¹ * B := by
  obtain ⟨B, hB, h⟩ := abs_pairing_le hη.1
  choose C hC hk using fun k => abs_pairing_le (hη.2 k)
  refine ⟨B + ∑ k, C k, add_nonneg hB (Finset.sum_nonneg fun k _ => hC k), fun u hu r hr δ hδ => ?_⟩
  rw [integralAgainst_eq_pairing hη hu, integral_sqAt hu, integral_sqAt (timeDPair_mem hu)]
  refine (abs_add_le _ _).trans ((add_le_add (h _ hu.1 r hr δ hδ)
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
      hk k _ (hu.2 k) r hr δ hδ))).trans_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  show _ = r * δ * (_ + _) + r * δ⁻¹ * (∫ p, innerAt (timeD fun t => (u t).1)
    (timeD fun t => (u t).1) p ∂cylinderMeasure + ∑ k, ∫ p, innerAt (timeD fun t => (u t).2 k)
      (timeD fun t => (u t).2 k) p ∂cylinderMeasure) + _
  ring

/-- The norms of a smooth section with compact support as integrals. -/
theorem normSq_toClass {u : PairPath} (hu : u ∈ testPairs (sphere 0 1)) :
    data.normSq data.norm 0 (toClass u) = ENNReal.ofReal (∫ p, sqAt u p ∂cylinderMeasure) ∧
      ENNReal.ofReal (∫ p, sqAt u p ∂cylinderMeasure) ≤
        data.normSq data.valueNorm 0 (toClass u) := by
  have hpairs : data.testSections = testPairs (sphere 0 1) := testSections_cylinderData _ 1
  have hm : AEStronglyMeasurable (valueAt u) cylinderMeasure := by
    rw [← hpairs] at hu
    exact aestronglyMeasurable_of_test hu
  have hsq : ∀ p, sqAt u p = ‖(valueAt u p).1‖ ^ 2 + ∑ a, ‖(valueAt u p).2 a‖ ^ 2 := fun p => by
    simp only [sqAt, innerAt, valueAt, real_inner_self_eq_norm_sq]
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_sqAt hu) (Eventually.of_forall fun p => by
    show 0 ≤ sqAt u p
    rw [hsq]
    positivity), normSq_eq, normSq_eq]
  constructor
  · refine lintegral_congr_ae ((coeFn_toClass hm).mono fun p hp => ?_)
    simp only [(energy_eq _ p).1, valueAt_ofClass, hp, hsq]
    simp
  · refine lintegral_mono_ae ((coeFn_toClass hm).mono fun p hp => ENNReal.ofReal_le_ofReal ?_)
    simp only [(energy_eq _ p).2, valueAt_ofClass, hp, hsq]
    have h0 : 0 ≤ ∑ a, ‖(valueAt u p).2 a‖ ^ 2 := by positivity
    simp only [mul_zero, zero_mul, Real.exp_zero, one_mul]
    linarith

/-- **Square integrable solutions are zero.** -/
theorem eq_zero_of_isImage {u : SectionClass}
    (hu : data.IsImage (cobordismOperator slices (fun _ _ => 1) 0 0) 0 u 0) : u = 0 := by
  obtain ⟨hu, -, φ, hφ, h1, h2⟩ := hu
  have hpairs : data.testSections = testPairs (sphere 0 1) := testSections_cylinderData _ 1
  have hφ' : ∀ n, φ n ∈ testPairs (sphere 0 1) := fun n => hpairs ▸ hφ n
  have hD : ∀ n, cobordismOperator slices (fun _ _ => 1) 0 0 (φ n) ∈ testPairs (sphere 0 1) :=
    fun n => hpairs ▸ cobordismOperator_zero_mem (hφ n)
  have hopen : data.IsOpenPart := ⟨fun _ _ h => mem_sphere_zero_iff_norm.1 h, Set.univ, isOpen_univ,
    fun _ _ h => ⟨fun _ => trivial, fun _ => mem_sphere_zero_iff_norm.2 h⟩⟩
  refine eq_zero_of_forall_integralAgainst isQuadratic_norm hopen hu fun η hη => ?_
  obtain ⟨B, hB, hb⟩ := abs_integralAgainst_le (V := sphere 0 1) (η := η) (hpairs ▸ hη)
  have e1 := tendsto_integralAgainst isQuadratic_norm hη hu.2 h1
  -- the norms are bounded
  set A : ℝ≥0∞ := ENNReal.ofReal 2 * data.normSq data.norm 0 u + ENNReal.ofReal (2 * 1 ^ 2) * 1
  have hA : A < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.one_lt_top⟩
  have hs : ∀ n, data.IsSupported (toClass (φ n)) := fun n =>
    isSupported_toClass (aestronglyMeasurable_of_test (hφ n)) fun p =>
      valueAt_eq_zero_of_test (hφ n)
  have b1 : ∀ᶠ n in atTop, ∫ p, sqAt (φ n) p ∂cylinderMeasure ≤ A.toReal := by
    filter_upwards [h1.eventually (gt_mem_nhds one_pos)] with n hn
    refine (ENNReal.ofReal_le_iff_le_toReal hA.ne).1 ?_
    rw [← (normSq_toClass (hφ' n)).1]
    have e := isQuadratic_norm.normSq_add_smul_le (isSupported_of_mem hu)
      ((hs n).sub (isSupported_of_mem hu)) 1 0
    rw [show u + (1 : ℝ) • (toClass (φ n) - u) = toClass (φ n) by module] at e
    exact e.trans (add_le_add_right (mul_le_mul_right hn.le _) _)
  have b2 : ∀ r > 0, ∀ᶠ n in atTop, ∫ p, sqAt (timeDPair (φ n)) p ∂cylinderMeasure ≤ r := by
    intro r hr
    filter_upwards [h2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hr))] with n hn
    rw [sub_zero] at hn
    exact (integral_timeDPair_le (hφ' n)).trans ((ENNReal.ofReal_le_ofReal_iff hr.le).1
      ((normSq_toClass (hD n)).2.trans hn.le))
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  set a := A.toReal + 1
  have ha : 0 < a := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
  set r := 3 * (B + 1) / ε
  have hr : 0 < r := by positivity
  set δ := ε / (3 * r * a)
  have hδ : 0 < δ := by positivity
  refine le_of_tendsto e1.abs ?_
  filter_upwards [b1, b2 (ε * δ / (3 * r)) (by positivity)] with n h3 h4
  rw [integralAgainst_congr η (valueAt_ofClass_toClass (aestronglyMeasurable_of_test (hφ n)))]
  have h5 : r * δ * ∫ p, sqAt (φ n) p ∂cylinderMeasure ≤ r * δ * a :=
    mul_le_mul_of_nonneg_left (h3.trans (by simp [a])) (by positivity)
  have h6 : r * δ⁻¹ * ∫ p, sqAt (timeDPair (φ n)) p ∂cylinderMeasure ≤
      r * δ⁻¹ * (ε * δ / (3 * r)) := mul_le_mul_of_nonneg_left h4 (by positivity)
  have h7 : r * δ * a = ε / 3 := by simp only [δ]; field_simp
  have h8 : r * δ⁻¹ * (ε * δ / (3 * r)) = ε / 3 := by field_simp
  have h9 : r⁻¹ * B ≤ ε / 3 := by
    rw [inv_mul_le_iff₀ hr, show r * (ε / 3) = B + 1 by simp only [r]; field_simp]
    linarith
  linarith [hb (φ n) (hφ' n) r hr δ hδ]

/-- On the smooth sections with compact support the operator is linear. -/
theorem isTestOperator_zero :
    data.IsTestOperator (cobordismOperator slices (fun _ _ => 1) 0 0) where
  measurable φ hφ := aestronglyMeasurable_of_test (cobordismOperator_zero_mem hφ)
  supported φ hφ p hp := valueAt_eq_zero_of_test (cobordismOperator_zero_mem hφ) hp
  map_add_smul φ hφ ψ hψ c := by
    have hpairs : data.testSections = testPairs (sphere 0 1) := testSections_cylinderData _ 1
    rw [hpairs] at hφ hψ
    have hd : ∀ {η ζ : ℝ → ℍ[ℝ] → ℍ[ℝ]}, η ∈ testFunctions (sphere 0 1) →
        ζ ∈ testFunctions (sphere 0 1) → ∀ t x, ‖x‖ = 1 →
        deriv (fun s => η s x + c • ζ s x) t =
          deriv (fun s => η s x) t + c • deriv (fun s => ζ s x) t := fun hη hζ t x hx =>
      (((contDiff_line hη hx).1.differentiable (by simp) t).hasDerivAt.add
        (((contDiff_line hζ hx).1.differentiable (by simp) t).hasDerivAt.const_smul c)).deriv
    have hf : ∀ {η ζ : ℝ → ℍ[ℝ] → ℍ[ℝ]}, η ∈ testFunctions (sphere 0 1) →
        ζ ∈ testFunctions (sphere 0 1) → ∀ k t x, ‖x‖ = 1 →
        frameDeriv k (η t + c • ζ t) x = frameDeriv k (η t) x + c • frameDeriv k (ζ t) x :=
      fun hη hζ k t x hx => frameDeriv_add_smul isOpen_univ (Set.univ_inter _).symm
        (smoothOn_of_mem_testFunctions hη t) (smoothOn_of_mem_testFunctions hζ t) k c
          (mem_sphere_zero_iff_norm.2 hx)
    have ho : ∀ (u : PairPath) t x, ‖x‖ ≠ 1 →
        (cobordismOperator slices (fun _ _ => 1) 0 0 u t).1 x = 0 ∧
          ∀ k, (cobordismOperator slices (fun _ _ => 1) 0 0 u t).2 k x = 0 := fun u t x hx =>
      have hx' : x ∉ slices t := fun h => hx (mem_sphere_zero_iff_norm.1 h)
      ⟨Set.indicator_of_notMem hx' _, fun _ => Set.indicator_of_notMem hx' _⟩
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
      by_cases hx : ‖x‖ = 1
    · refine (cobordismOperator_zero_apply _ t hx).1.trans ?_
      refine (congrArg₂ (· + ·) (hd hφ.1 hψ.1 t x hx) (Finset.sum_congr rfl fun k _ =>
        hf (hφ.2 k) (hψ.2 k) k t x hx)).trans ?_
      show _ = (cobordismOperator slices (fun _ _ => 1) 0 0 φ t).1 x +
        c • (cobordismOperator slices (fun _ _ => 1) 0 0 ψ t).1 x
      rw [(cobordismOperator_zero_apply φ t hx).1, (cobordismOperator_zero_apply ψ t hx).1,
        Finset.sum_add_distrib, ← Finset.smul_sum]
      module
    · show _ = (cobordismOperator slices (fun _ _ => 1) 0 0 φ t).1 x +
        c • (cobordismOperator slices (fun _ _ => 1) 0 0 ψ t).1 x
      rw [(ho _ t x hx).1, (ho φ t x hx).1, (ho ψ t x hx).1, smul_zero, add_zero]
    · refine ((cobordismOperator_zero_apply _ t hx).2 k).trans ?_
      refine (congrArg₂ (· + ·) (hd (hφ.2 k) (hψ.2 k) t x hx) (congrArg₂ (· - ·) (congrArg₂ (· - ·)
        (congrArg₂ (· + ·) (congrArg Neg.neg (hf hφ.1 hψ.1 k t x hx))
          (hf (hφ.2 (k + 2)) (hψ.2 (k + 2)) (k + 1) t x hx))
            (hf (hφ.2 (k + 1)) (hψ.2 (k + 1)) (k + 2) t x hx)) rfl)).trans ?_
      show _ = (cobordismOperator slices (fun _ _ => 1) 0 0 φ t).2 k x +
        c • (cobordismOperator slices (fun _ _ => 1) 0 0 ψ t).2 k x
      rw [(cobordismOperator_zero_apply φ t hx).2, (cobordismOperator_zero_apply ψ t hx).2]
      show _ + (_ - (2 : ℝ) • ((φ t).2 k x + c • (ψ t).2 k x)) = _
      module
    · show _ = (cobordismOperator slices (fun _ _ => 1) 0 0 φ t).2 k x +
        c • (cobordismOperator slices (fun _ _ => 1) 0 0 ψ t).2 k x
      rw [(ho _ t x hx).2, (ho φ t x hx).2, (ho ψ t x hx).2, smul_zero, add_zero]

/-- **The operator of the trivial connection is injective.** -/
theorem injOn_zero :
    Set.InjOn (data.extend (cobordismOperator slices (fun _ _ => 1) 0 0) 0)
      (data.domain (cobordismOperator slices (fun _ _ => 1) 0 0) 0) := by
  have hpairs : data.testSections = testPairs (sphere 0 1) := testSections_cylinderData _ 1
  have hopen : data.IsOpenPart := ⟨fun _ _ h => mem_sphere_zero_iff_norm.1 h, Set.univ, isOpen_univ,
    fun _ _ h => ⟨fun _ => trivial, fun _ => mem_sphere_zero_iff_norm.2 h⟩⟩
  have hc : ∀ w, data.IsImage (cobordismOperator slices (fun _ _ => 1) 0 0) 0 0 w → w = 0 :=
    fun w => eq_zero_of_isImage_zero isQuadratic_norm isQuadratic_valueNorm hopen
      isTestOperator_zero fun η hη => by
        rw [hpairs] at hη ⊢
        exact hasPairAdjoint_zero.exists_adjoint hη
  rintro u ⟨w, hw⟩ v ⟨w', hw'⟩ h
  rw [extend_eq isQuadratic_norm isQuadratic_valueNorm isTestOperator_zero hc hw,
    extend_eq isQuadratic_norm isQuadratic_valueNorm isTestOperator_zero hc hw'] at h
  have e := IsImage.add_smul isQuadratic_norm isQuadratic_valueNorm isTestOperator_zero hw hw' (-1)
  rw [h, show w' + (-1 : ℝ) • w' = 0 by module] at e
  have e' := eq_zero_of_isImage e
  rw [show u + (-1 : ℝ) • v = u - v by module] at e'
  exact sub_eq_zero.1 e'

end RoundCylinder

end SingularInstanton

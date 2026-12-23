/-
The homeomorphism of the quarter plane onto the half plane that doubles the angles.
-/
import Canon.Manifold.ModelChange
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Doubling the angles of the quarter plane

* `Published3.QuarterPlane.square`: the homeomorphism `(u, v) ↦ (2 u v, v² - u²)` of the quarter
  plane onto the half plane.
* `Published3.QuarterPlane.isLocalDiffeomorphAt_square`: it is a local diffeomorphism away from
  zero.
* `Published3.QuarterPlane.not_isLocalDiffeomorphAt`: a map of this kind is none at zero.
-/

noncomputable section

open Topology Set
open scoped Manifold ContDiff

namespace Published3.QuarterPlane

/-- The length of a vector of the plane. -/
def len (q : EuclideanSpace ℝ (Fin 2)) : ℝ := √(q 0 * q 0 + q 1 * q 1)

/-- The square of the length. -/
theorem len_mul_len (q : EuclideanSpace ℝ (Fin 2)) : len q * len q = q 0 * q 0 + q 1 * q 1 :=
  Real.mul_self_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

/-- The second coordinate is at most the length. -/
theorem abs_le_len (q : EuclideanSpace ℝ (Fin 2)) : |q 1| ≤ len q :=
  Real.abs_le_sqrt (by nlinarith [mul_self_nonneg (q 0)])

/-- The homeomorphism `(u, v) ↦ (2 u v, v² - u²)` of the quarter plane onto the half plane. In polar
coordinates it doubles the angle and squares the radius. -/
def square : EuclideanQuadrant 2 ≃ₜ EuclideanHalfSpace 2 where
  toFun p := ⟨!₂[2 * p.1 0 * p.1 1, p.1 1 * p.1 1 - p.1 0 * p.1 0], by
    have h0 := p.2 0
    have h1 := p.2 1
    exact mul_nonneg (mul_nonneg zero_le_two h0) h1⟩
  invFun q := ⟨!₂[√((len q.1 - q.1 1) / 2), √((len q.1 + q.1 1) / 2)], fun i => by
    fin_cases i <;> exact Real.sqrt_nonneg _⟩
  left_inv p := by
    have h : len !₂[2 * p.1 0 * p.1 1, p.1 1 * p.1 1 - p.1 0 * p.1 0] =
        p.1 0 * p.1 0 + p.1 1 * p.1 1 := by
      rw [len, Real.sqrt_eq_iff_mul_self_eq (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
        (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
      simp
      ring
    ext i
    fin_cases i
    · change √((len !₂[2 * p.1 0 * p.1 1, p.1 1 * p.1 1 - p.1 0 * p.1 0] -
        (p.1 1 * p.1 1 - p.1 0 * p.1 0)) / 2) = p.1 0
      rw [h, ← Real.sqrt_mul_self (p.2 0)]
      congr 1
      rw [Real.sqrt_mul_self (p.2 0)]
      ring
    · change √((len !₂[2 * p.1 0 * p.1 1, p.1 1 * p.1 1 - p.1 0 * p.1 0] +
        (p.1 1 * p.1 1 - p.1 0 * p.1 0)) / 2) = p.1 1
      rw [h, ← Real.sqrt_mul_self (p.2 1)]
      congr 1
      rw [Real.sqrt_mul_self (p.2 1)]
      ring
  right_inv q := by
    have h := abs_le.1 (abs_le_len q.1)
    have h0 : 0 ≤ (len q.1 - q.1 1) / 2 := by linarith
    have h1 : 0 ≤ (len q.1 + q.1 1) / 2 := by linarith
    ext i
    fin_cases i
    · change 2 * √((len q.1 - q.1 1) / 2) * √((len q.1 + q.1 1) / 2) = q.1 0
      rw [mul_assoc, ← Real.sqrt_mul h0, show (len q.1 - q.1 1) / 2 * ((len q.1 + q.1 1) / 2) =
        q.1 0 / 2 * (q.1 0 / 2) by linear_combination len_mul_len q.1 / 4,
        Real.sqrt_mul_self (div_nonneg q.2 zero_le_two)]
      ring
    · change √((len q.1 + q.1 1) / 2) * √((len q.1 + q.1 1) / 2) -
        √((len q.1 - q.1 1) / 2) * √((len q.1 - q.1 1) / 2) = q.1 1
      rw [Real.mul_self_sqrt h0, Real.mul_self_sqrt h1]
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by unfold len; fun_prop

/-- A map to the plane is smooth when its coordinates are. -/
theorem contDiffOn_pair {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun p => !₂[f p, g p]) s :=
  (contDiffOn_piLp 2).2 fun i => by fin_cases i; exacts [hf, hg]

/-- The homeomorphism `square` is smooth. -/
theorem contMDiff_square :
    ContMDiff (modelWithCornersEuclideanQuadrant 2) (𝓡∂ 2) ∞ square := by
  rw [← contMDiffOn_univ]
  exact Manifold.contMDiffOn_of_model_eq (U := univ)
    (Φ := fun p : EuclideanSpace ℝ (Fin 2) => !₂[2 * p 0 * p 1, p 1 * p 1 - p 0 * p 0])
    square.continuous.continuousOn (contDiffOn_pair (by fun_prop) (by fun_prop)) (subset_univ _)
    fun _ _ => rfl

/-- The length is smooth away from zero. -/
theorem contDiffAt_len {q : EuclideanSpace ℝ (Fin 2)} (hq : 0 < len q) : ContDiffAt ℝ ∞ len q := by
  unfold len at hq ⊢
  exact ContDiffAt.sqrt (by fun_prop) (Real.sqrt_pos.1 hq).ne'

/-- Away from zero the homeomorphism `square` is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_square {p : EuclideanQuadrant 2} (hp : p ≠ 0) :
    IsLocalDiffeomorphAt (modelWithCornersEuclideanQuadrant 2) (𝓡∂ 2) ∞ square p := by
  have h0 : ∀ q : EuclideanHalfSpace 2, 0 ≤ (len q.1 - q.1 1) / 2 ∧ 0 ≤ (len q.1 + q.1 1) / 2 :=
    fun q => by
      have h := abs_le.1 (abs_le_len q.1)
      exact ⟨by linarith, by linarith⟩
  have hprod : ∀ q : EuclideanHalfSpace 2,
      √((len q.1 - q.1 1) / 2) * √((len q.1 + q.1 1) / 2) = q.1 0 / 2 := fun q => by
    rw [← Real.sqrt_mul (h0 q).1, show (len q.1 - q.1 1) / 2 * ((len q.1 + q.1 1) / 2) =
      q.1 0 / 2 * (q.1 0 / 2) by linear_combination len_mul_len q.1 / 4,
      Real.sqrt_mul_self (div_nonneg q.2 zero_le_two)]
  have hinv : ∀ p : EuclideanQuadrant 2, √((len (square p).1 - (square p).1 1) / 2) = p.1 0 ∧
      √((len (square p).1 + (square p).1 1) / 2) = p.1 1 := fun p =>
    ⟨congrArg (fun x : EuclideanQuadrant 2 => x.1 0) (square.symm_apply_apply p),
      congrArg (fun x : EuclideanQuadrant 2 => x.1 1) (square.symm_apply_apply p)⟩
  have hcont : Continuous len := by unfold len; fun_prop
  rcases (p.2 1).lt_or_eq with h1 | h1
  · refine ⟨{ toFun := square, invFun := square.symm, source := {x | 0 < x.1 1},
              target := {q | 0 < (len q.1 + q.1 1) / 2}, map_source' := fun x hx => ?_,
              map_target' := fun q hq => Real.sqrt_pos.2 hq,
              left_inv' := fun x _ => square.symm_apply_apply x,
              right_inv' := fun q _ => square.apply_symm_apply q, open_source := ?_,
              open_target := ?_, contMDiffOn_toFun := contMDiff_square.contMDiffOn,
              contMDiffOn_invFun := ?_ }, h1, fun _ _ => rfl⟩
    · exact Real.sqrt_pos.1 ((hinv x).2.symm ▸ hx)
    · exact isOpen_lt continuous_const (by fun_prop)
    · exact isOpen_lt continuous_const (by fun_prop)
    · have hs : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) => √((len q + q 1) / 2))
          {q | 0 < (len q + q 1) / 2} := fun q hq => by
        have hq' : 0 < (len q + q 1) / 2 := hq
        have hlen := contDiffAt_len (q := q) (by linarith [le_abs_self (q 1), abs_le_len q])
        exact (((hlen.add (by fun_prop)).div_const 2).sqrt hq'.ne').contDiffWithinAt
      refine Manifold.contMDiffOn_of_model_eq
        (Φ := fun q : EuclideanSpace ℝ (Fin 2) =>
          !₂[q 0 / (2 * √((len q + q 1) / 2)), √((len q + q 1) / 2)])
        square.symm.continuous.continuousOn (contDiffOn_pair ?_ hs)
        (by rintro _ ⟨q, hq, rfl⟩; exact hq) fun q hq => ?_
      · exact ContDiffOn.div (by fun_prop) (contDiffOn_const.mul hs)
          fun q hq => (mul_pos two_pos (Real.sqrt_pos.2 hq)).ne'
      · ext i
        fin_cases i
        · have hq' := Real.sqrt_pos.2 hq
          change √((len q.1 - q.1 1) / 2) = q.1 0 / (2 * √((len q.1 + q.1 1) / 2))
          rw [eq_div_iff (by positivity)]
          linear_combination 2 * hprod q
        · rfl
  · have h1' : 0 < p.1 0 := (p.2 0).lt_of_ne fun h => hp (by
      ext i
      fin_cases i
      exacts [h.symm, h1.symm])
    refine ⟨{ toFun := square, invFun := square.symm, source := {x | 0 < x.1 0},
              target := {q | 0 < (len q.1 - q.1 1) / 2}, map_source' := fun x hx => ?_,
              map_target' := fun q hq => Real.sqrt_pos.2 hq,
              left_inv' := fun x _ => square.symm_apply_apply x,
              right_inv' := fun q _ => square.apply_symm_apply q, open_source := ?_,
              open_target := ?_, contMDiffOn_toFun := contMDiff_square.contMDiffOn,
              contMDiffOn_invFun := ?_ }, h1', fun _ _ => rfl⟩
    · exact Real.sqrt_pos.1 ((hinv x).1.symm ▸ hx)
    · exact isOpen_lt continuous_const (by fun_prop)
    · exact isOpen_lt continuous_const (by fun_prop)
    · have hs : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) => √((len q - q 1) / 2))
          {q | 0 < (len q - q 1) / 2} := fun q hq => by
        have hq' : 0 < (len q - q 1) / 2 := hq
        have hlen := contDiffAt_len (q := q) (by linarith [neg_le_abs (q 1), abs_le_len q])
        exact (((hlen.sub (by fun_prop)).div_const 2).sqrt hq'.ne').contDiffWithinAt
      refine Manifold.contMDiffOn_of_model_eq
        (Φ := fun q : EuclideanSpace ℝ (Fin 2) =>
          !₂[√((len q - q 1) / 2), q 0 / (2 * √((len q - q 1) / 2))])
        square.symm.continuous.continuousOn (contDiffOn_pair hs ?_)
        (by rintro _ ⟨q, hq, rfl⟩; exact hq) fun q hq => ?_
      · exact ContDiffOn.div (by fun_prop) (contDiffOn_const.mul hs)
          fun q hq => (mul_pos two_pos (Real.sqrt_pos.2 hq)).ne'
      · ext i
        fin_cases i
        · rfl
        · have hq' := Real.sqrt_pos.2 hq
          change √((len q.1 + q.1 1) / 2) = q.1 0 / (2 * √((len q.1 - q.1 1) / 2))
          rw [eq_div_iff (by positivity)]
          linear_combination 2 * hprod q

/-- If a map of the quarter plane to the plane takes both edges near the corner into the line where
the first coordinate vanishes, then so does its derivative at the corner on the whole plane. -/
theorem derivative_apply_zero {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hA : HasFDerivWithinAt f A {y | ∀ i, 0 ≤ y i} 0)
    (hf : ∀ᶠ z in 𝓝[{y : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ y i}] 0, z 0 * z 1 = 0 → f z 0 = 0)
    (w : EuclideanSpace ℝ (Fin 2)) : A w 0 = 0 := by
  have key : ∀ i : Fin 2, A (EuclideanSpace.single i 1) 0 = 0 := by
    intro i
    have hmem : MapsTo (fun t : ℝ => t • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 2)))
        (Ici 0) {y | ∀ i, 0 ≤ y i} := fun t ht j => by
      have ht' : (0 : ℝ) ≤ t := ht
      rcases eq_or_ne j i with rfl | h <;> simp [*]
    have hcurve : HasDerivWithinAt
        (fun t : ℝ => t • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace.single i 1) (Ici 0) 0 :=
      (ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 2))).hasDerivWithinAt.congr_deriv
        (one_smul ℝ _)
    have hA' : HasFDerivWithinAt f A {y | ∀ i, 0 ≤ y i}
        ((0 : ℝ) • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 2))) := by
      rwa [zero_smul]
    have h1 := hA'.comp_hasDerivWithinAt (0 : ℝ) hcurve hmem
    have h2 := ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivWithinAt (0 : ℝ) h1)
    have hto : Filter.Tendsto
        (fun t : ℝ => t • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 2))) (𝓝[Ici 0] 0)
        (𝓝[{y | ∀ i, 0 ≤ y i}] 0) := by
      have := hcurve.continuousWithinAt.tendsto_nhdsWithin hmem
      rwa [zero_smul] at this
    have hz : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0,
        f (t • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 2))) 0 = 0 := by
      filter_upwards [hto.eventually hf] with t ht
      refine ht ?_
      fin_cases i <;> simp
    have h3 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (A (EuclideanSpace.single i 1) 0) (Ici 0) 0 :=
      h2.congr_of_eventuallyEq (hz.mono fun t ht => ht.symm)
        (hz.self_of_nhdsWithin self_mem_Ici).symm
    exact (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h3 (hasDerivWithinAt_const _ _ _)
  have hw : w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  rw [hw, map_add, map_smul, map_smul]
  simp [key]

/-- A map from the quarter plane to the half plane that takes both edges near the corner into the
boundary line is no local diffeomorphism at the corner. -/
theorem not_isLocalDiffeomorphAt {g : EuclideanQuadrant 2 → EuclideanHalfSpace 2}
    (hg : ∀ᶠ z in 𝓝 (0 : EuclideanQuadrant 2), z.1 0 * z.1 1 = 0 → (g z).1 0 = 0) :
    ¬ IsLocalDiffeomorphAt (modelWithCornersEuclideanQuadrant 2) (𝓡∂ 2) ∞ g 0 := by
  intro h
  have hd := (h.mdifferentiableAt (by simp)).hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq] at hd
  obtain ⟨w, hw⟩ := (h.mfderivToContinuousLinearEquiv (by simp)).surjective
    (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))
  have hsymm : (modelWithCornersEuclideanQuadrant 2).symm 0 = 0 :=
    (modelWithCornersEuclideanQuadrant 2).left_inv 0
  have hev := (modelWithCornersEuclideanQuadrant 2).continuous_symm.tendsto 0
  rw [hsymm] at hev
  have hzero := derivative_apply_zero (hd.mono (range_euclideanQuadrant 2).ge) (by
    filter_upwards [nhdsWithin_le_nhds (hev.eventually hg), self_mem_nhdsWithin] with z hz hz' h0
    have hval : ((modelWithCornersEuclideanQuadrant 2).symm z).1 = z :=
      (modelWithCornersEuclideanQuadrant 2).right_inv ((range_euclideanQuadrant 2).ge hz')
    exact hz (by rwa [hval])) w
  have hone := (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hw).symm.trans hzero
  simp at hone

/-- The homeomorphism `square` is no local diffeomorphism at the corner. -/
theorem not_isLocalDiffeomorphAt_square :
    ¬ IsLocalDiffeomorphAt (modelWithCornersEuclideanQuadrant 2) (𝓡∂ 2) ∞ square 0 :=
  not_isLocalDiffeomorphAt (.of_forall fun z hz => by
    change 2 * z.1 0 * z.1 1 = 0
    rw [mul_assoc, hz, mul_zero])

end Published3.QuarterPlane

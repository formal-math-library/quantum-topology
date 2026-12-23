/-
A chain of three circles in `ℝ³` in sum position: a connected sum of two Hopf links.
-/
import Canon.Knot.PrimeLink
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SumPosition
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A chain of three circles

The unit circle of the plane `z = 0` and two circles of radius `1 / 2` in the plane `y = 0`,
centred at `(-1, 0, 0)` and `(1, 0, 0)`.  The plane `x = 0` cuts the unit circle in two points and
misses the two small circles, so the chain is a connected sum of the two links formed by the unit
circle and one small circle; each of these is isotopic to the Hopf link.

## Main definitions and results

* `Knot.HopfChainWitness.pair θ r`: the unit circle and the meridian circle of radius `r` about
  its point with argument `θ`.
* `Knot.HopfChainWitness.chain`: the chain of three circles.
* `Knot.HopfChainWitness.pair_isotopic_hopfLink`, `chain_isConnectedSum`: the pairs are isotopic
  to the Hopf link and add up to the chain.
-/

noncomputable section

namespace Knot

open scoped Manifold ContDiff

namespace HopfChainWitness

open Real

/-- The circle of radius `r` in the vertical plane of argument `θ`, centred at the point of the
unit circle with that argument. -/
def meridian (θ r t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 + r * cos t) * cos θ, (1 + r * cos t) * sin θ, r * sin t]

/-- The meridian circles depend smoothly on the two parameters and the parameter of the circle. -/
theorem contDiff_meridian_family {θ r : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => meridian (θ p.1) (r p.1) p.2 := by
  have a : ContDiff ℝ ∞ fun p : ℝ × ℝ => θ p.1 := hθ.comp contDiff_fst
  have b : ContDiff ℝ ∞ fun p : ℝ × ℝ => r p.1 := hr.comp contDiff_fst
  have c : ContDiff ℝ ∞ fun p : ℝ × ℝ => cos p.2 := contDiff_cos.comp contDiff_snd
  have s : ContDiff ℝ ∞ fun p : ℝ × ℝ => sin p.2 := contDiff_sin.comp contDiff_snd
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_const.add (b.mul c)).mul (contDiff_cos.comp a)
  · exact (contDiff_const.add (b.mul c)).mul (contDiff_sin.comp a)
  · exact b.mul s

/-- A meridian circle is a smooth curve. -/
theorem contDiff_meridian (θ r : ℝ) : ContDiff ℝ ∞ (meridian θ r) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_const.add (contDiff_const.mul contDiff_cos)).mul contDiff_const
  · exact (contDiff_const.add (contDiff_const.mul contDiff_cos)).mul contDiff_const
  · exact contDiff_const.mul contDiff_sin

/-- A meridian circle has period `2π`. -/
theorem periodic_meridian (θ r : ℝ) : Function.Periodic (meridian θ r) (2 * π) := by
  intro t
  simp [meridian]

/-- The velocity of a meridian circle of positive radius vanishes nowhere. -/
theorem deriv_meridian_ne_zero (θ : ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    deriv (meridian θ r) t ≠ 0 := by
  intro h
  have hd : HasDerivAt (meridian θ r) 0 t := by
    have := ((contDiff_meridian θ r).differentiable (by simp) t).hasDerivAt
    rwa [h] at this
  have d (i : Fin 3) : HasDerivAt (fun u => meridian θ r u i) 0 t := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd
  have e0 : 0 = -(r * sin t * cos θ) := by
    refine (d 0).unique ?_
    simpa [meridian] using
      ((((hasDerivAt_cos t).const_mul r).const_add 1).mul_const (cos θ))
  have e1 : 0 = -(r * sin t * sin θ) := by
    refine (d 1).unique ?_
    simpa [meridian] using
      ((((hasDerivAt_cos t).const_mul r).const_add 1).mul_const (sin θ))
  have e2 : 0 = r * cos t := by
    refine (d 2).unique ?_
    simpa [meridian] using (hasDerivAt_sin t).const_mul r
  have e3 : r * sin t = 0 := by
    linear_combination cos θ * e0 + sin θ * e1 - r * sin t * sin_sq_add_cos_sq θ
  have e4 : (0 : ℝ) = r ^ 2 := by
    linear_combination r * cos t * e2 - r * sin t * e3 + r ^ 2 * sin_sq_add_cos_sq t
  nlinarith [mul_pos hr hr]

/-- A meridian circle of positive radius has no double point. -/
theorem meridian_injective (θ : ℝ) {r : ℝ} (hr : 0 < r) {s t : ℝ}
    (h : meridian θ r s = meridian θ r t) : ∃ k : ℤ, s - t = k * (2 * π) := by
  have h0 : (1 + r * cos s) * cos θ = (1 + r * cos t) * cos θ := congrArg (fun p => p 0) h
  have h1 : (1 + r * cos s) * sin θ = (1 + r * cos t) * sin θ := congrArg (fun p => p 1) h
  have h2 : r * sin s = r * sin t := congrArg (fun p => p 2) h
  have hc : cos s = cos t := by
    refine mul_left_cancel₀ hr.ne' ?_
    linear_combination cos θ * h0 + sin θ * h1 +
      (-(r * cos s) + r * cos t) * sin_sq_add_cos_sq θ
  refine unknotCurve_injective ?_
  simp [unknotCurve, hc, mul_left_cancel₀ hr.ne' h2]

/-- A meridian circle of radius between `0` and `2` misses the unit circle. -/
theorem unknotCurve_ne_meridian (θ : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 2) (s t : ℝ) :
    unknotCurve s ≠ meridian θ r t := by
  intro h
  have h0 : cos s = (1 + r * cos t) * cos θ := congrArg (fun p => p 0) h
  have h1 : sin s = (1 + r * cos t) * sin θ := congrArg (fun p => p 1) h
  have h2 : 0 = r * sin t := congrArg (fun p => p 2) h
  have hs : sin t = 0 := (mul_eq_zero.1 h2.symm).resolve_left hr.ne'
  have h3 : cos s ^ 2 + sin s ^ 2 = (1 + r * cos t) ^ 2 * (sin θ ^ 2 + cos θ ^ 2) := by
    rw [h0, h1]
    ring
  rw [sin_sq_add_cos_sq, cos_sq_add_sin_sq, mul_one] at h3
  rcases sin_eq_zero_iff_cos_eq.1 hs with hc | hc <;> rw [hc] at h3 <;> nlinarith

/-- The curves of the pair: the unit circle and a meridian circle. -/
def pairCurve (θ r : ℝ) (i : Fin 2) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  if i = 0 then unknotCurve else meridian θ r

/-- The link of the unit circle and the meridian circle of radius `r`, `0 < r < 2`, about its
point with argument `θ`. -/
def pair (θ r : ℝ) (hr : 0 < r) (hr' : r < 2) :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff (pairCurve θ r)
    (fun i => by fin_cases i <;> [exact contDiff_unknotCurve; exact contDiff_meridian θ r])
    (fun i => by fin_cases i <;> [exact periodic_unknotCurve; exact periodic_meridian θ r])
    (fun i t => by
      fin_cases i
      · exact deriv_unknotCurve_ne_zero t
      · exact deriv_meridian_ne_zero θ hr t)
    (fun i j s t h => by
      fin_cases i <;> fin_cases j
      · exact ⟨rfl, unknotCurve_injective h⟩
      · exact absurd h (unknotCurve_ne_meridian θ hr hr' s t)
      · exact absurd h.symm (unknotCurve_ne_meridian θ hr hr' t s)
      · exact ⟨rfl, meridian_injective θ hr h⟩)

/-- Every such pair is isotopic to the Hopf link: slide the meridian circle along the unit circle
to the point `(1, 0, 0)` while its radius grows to `1`. -/
theorem pair_isotopic_hopfLink (θ : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 2) :
    (pair θ r hr hr').IsotopicB hopfLink := by
  have h0 (u : ℝ) : 0 < r + (1 - r) * smoothTransition u := by
    nlinarith [smoothTransition.nonneg u, smoothTransition.le_one u]
  have h2 (u : ℝ) : r + (1 - r) * smoothTransition u < 2 := by
    nlinarith [smoothTransition.nonneg u, smoothTransition.le_one u]
  refine ⟨fun u => pair (θ * (1 - smoothTransition u)) (r + (1 - r) * smoothTransition u) (h0 u)
    (h2 u), fun i => ?_, ?_, ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine contMDiff_iff_contDiff.2 ?_
    have hφ : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
    fin_cases i
    · exact contDiff_unknotCurve.comp contDiff_snd
    · exact contDiff_meridian_family (θ := fun u => θ * (1 - smoothTransition u))
        (r := fun u => r + (1 - r) * smoothTransition u)
        (contDiff_const.mul (contDiff_const.sub hφ)) (contDiff_const.add (contDiff_const.mul hφ))
  · refine Link.ext fun i t => ?_
    show pairCurve _ _ i t = pairCurve θ r i t
    simp [smoothTransition.zero]
  · refine Link.ext fun i t => ?_
    show pairCurve _ _ i t = hopfCurve i t
    fin_cases i <;> simp [pairCurve, hopfCurve, unknotCurve, meridian, smoothTransition.one]

/-- The left pair: the unit circle and the small circle about `(-1, 0, 0)`. -/
def left : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 := pair π (1 / 2) (by norm_num) (by norm_num)

/-- The right pair: the unit circle and the small circle about `(1, 0, 0)`. -/
def right : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 := pair 0 (1 / 2) (by norm_num) (by norm_num)

/-- The small circle on the left lies in the half-space `x < 0`. -/
theorem meridian_pi_neg (t : ℝ) : meridian π (1 / 2) t 0 < 0 := by
  show (1 + 1 / 2 * cos t) * cos π < 0
  rw [cos_pi]
  nlinarith [neg_one_le_cos t]

/-- The small circle on the right lies in the half-space `x > 0`. -/
theorem meridian_zero_pos (t : ℝ) : 0 < meridian 0 (1 / 2) t 0 := by
  show 0 < (1 + 1 / 2 * cos t) * cos 0
  rw [cos_zero]
  nlinarith [neg_one_le_cos t]

/-- The curves of the chain. -/
def chainCurve (i : Fin 3) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![unknotCurve, meridian π (1 / 2), meridian 0 (1 / 2)] i

/-- The chain of three circles. -/
def chain : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3 :=
  Link.ofContDiff chainCurve
    (fun i => by
      fin_cases i
      · exact contDiff_unknotCurve
      · exact contDiff_meridian _ _
      · exact contDiff_meridian _ _)
    (fun i => by
      fin_cases i
      · exact periodic_unknotCurve
      · exact periodic_meridian _ _
      · exact periodic_meridian _ _)
    (fun i t => by
      fin_cases i
      · exact deriv_unknotCurve_ne_zero t
      · exact deriv_meridian_ne_zero _ (by norm_num) t
      · exact deriv_meridian_ne_zero _ (by norm_num) t)
    (fun i j s t h => by
      have a : ∀ u v, unknotCurve u ≠ meridian π (1 / 2) v := fun u v =>
        unknotCurve_ne_meridian π (by norm_num) (by norm_num) u v
      have b : ∀ u v, unknotCurve u ≠ meridian 0 (1 / 2) v := fun u v =>
        unknotCurve_ne_meridian 0 (by norm_num) (by norm_num) u v
      have c : ∀ u v, meridian π (1 / 2) u ≠ meridian 0 (1 / 2) v := fun u v e => by
        linarith [meridian_pi_neg u, meridian_zero_pos v, congrArg (fun p => p 0) e]
      fin_cases i <;> fin_cases j
      · exact ⟨rfl, unknotCurve_injective h⟩
      · exact absurd h (a s t)
      · exact absurd h (b s t)
      · exact absurd h.symm (a t s)
      · exact ⟨rfl, meridian_injective π (by norm_num) h⟩
      · exact absurd h (c s t)
      · exact absurd h.symm (b t s)
      · exact absurd h.symm (c t s)
      · exact ⟨rfl, meridian_injective 0 (by norm_num) h⟩)

/-- The chain is a connected sum of the two pairs. -/
theorem chain_isConnectedSum : left.IsConnectedSum right chain := by
  refine ⟨left, right, chain, 0, 0, 0, .refl _, .refl _, .refl _,
    ⟨isRightCapped_circle, isLeftCapped_circle, fun t _ => rfl, fun t _ => rfl⟩, ?_, ?_, ?_⟩
  · intro j hj
    fin_cases j
    · exact absurd rfl hj
    · exact ⟨meridian_pi_neg, 1, by decide, rfl⟩
  · intro j hj
    fin_cases j
    · exact absurd rfl hj
    · exact ⟨meridian_zero_pos, 2, by decide, rfl⟩
  · intro j hj
    fin_cases j
    · exact absurd rfl hj
    · exact Or.inl ⟨1, by decide, rfl⟩
    · exact Or.inr ⟨1, by decide, rfl⟩

end HopfChainWitness

end Knot

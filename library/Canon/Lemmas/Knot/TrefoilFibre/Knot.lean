/-
The trefoil bounded by the surface on which `z² + w³` is real and not negative.
-/
import Canon.Lemmas.Knot.TrefoilFibre.Orientation

/-!
# The boundary of the fibre of the trefoil

The zeros of `z² + w³` in the unit sphere of `ℂ²` are the curve `(i a e^{3it}, b e^{2it})` with
`a² = b³` and `a² + b² = 1`: a torus knot that winds three times and twice, the trefoil.

## Main definitions

* `TrefoilFibre.trefoil`: this knot.

## Main results

* `TrefoilFibre.image_boundary`: it is the boundary of the surface.
-/

open Set Module Function Metric
open scoped Manifold ContDiff InnerProductSpace ComplexConjugate
open SeifertSurface.Hemisphere SeifertSurface.GreatCircleDisc
open Manifold.SaddleFlow (coord)

noncomputable section

namespace TrefoilFibre

local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-! ### Weighted rotations -/

/-- The weighted rotations `(e^{3it} z, e^{2it} w)`. -/
def turn (t : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.exp (t * (3 * Complex.I)) * p.1, Complex.exp (t * (2 * Complex.I)) * p.2)

theorem norm_turn (t : ℝ) {p : ℂ × ℂ} (hp : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1) :
    ‖(turn t p).1‖ ^ 2 + ‖(turn t p).2‖ ^ 2 = 1 := by
  have h : ∀ k : ℕ, ‖Complex.exp (t * (k * Complex.I))‖ = 1 := fun k => by
    rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h3 := h 3
  have h2 := h 2
  push_cast at h3 h2
  simp only [turn, norm_mul, h3, h2, one_mul, hp]

theorem poly_turn (t : ℝ) (p : ℂ × ℂ) :
    poly (turn t p) = Complex.exp ((6 * t : ℝ) * Complex.I) * poly p := by
  have h3 : Complex.exp (t * (3 * Complex.I)) ^ 2 = Complex.exp ((6 * t : ℝ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h2 : Complex.exp (t * (2 * Complex.I)) ^ 3 = Complex.exp ((6 * t : ℝ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [poly, turn, mul_pow, h3, h2]
  ring

theorem contDiff_turn : ContDiff ℝ ∞ fun a : ℝ × (ℂ × ℂ) => turn a.1 a.2 := by
  have h : ∀ k : ℂ, ContDiff ℝ ∞ fun a : ℝ × (ℂ × ℂ) => Complex.exp (a.1 * (k * Complex.I)) :=
    fun k => ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  exact ((h 3).mul contDiff_snd.fst).prodMk ((h 2).mul contDiff_snd.snd)

theorem hasDerivAt_turn (p : ℂ × ℂ) (t : ℝ) :
    HasDerivAt (fun s => turn s p) (Complex.I • euler (turn t p)) t := by
  have h : ∀ k : ℂ, HasDerivAt (fun t : ℝ => Complex.exp (t * (k * Complex.I)))
      (k * Complex.I * Complex.exp (t * (k * Complex.I))) t := fun k => by
    have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (k * Complex.I)).cexp
    simpa [mul_comm] using this
  have h' : HasDerivAt (fun s => turn s p) (3 * Complex.I * Complex.exp (t * (3 * Complex.I)) * p.1,
      2 * Complex.I * Complex.exp (t * (2 * Complex.I)) * p.2) t :=
    ((h 3).mul_const _).prodMk ((h 2).mul_const _)
  refine h'.congr_deriv (Prod.ext ?_ ?_) <;> simp [turn, euler] <;> ring

theorem turn_add_two_pi (t : ℝ) (p : ℂ × ℂ) : turn (t + 2 * Real.pi) p = turn t p := by
  have h : ∀ k : ℕ, Complex.exp ((t + 2 * Real.pi : ℝ) * (k * Complex.I)) =
      Complex.exp (t * (k * Complex.I)) := fun k =>
    Complex.exp_eq_exp_iff_exists_int.2 ⟨k, by push_cast; ring⟩
  have h3 := h 3
  have h2 := h 2
  push_cast at h3 h2
  simp only [turn]
  push_cast
  rw [h3, h2]

theorem exists_int_of_turn_eq {s t : ℝ} {p : ℂ × ℂ} (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0)
    (h : turn s p = turn t p) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h3 : Complex.exp (s * (3 * Complex.I)) = Complex.exp (t * (3 * Complex.I)) :=
    mul_right_cancel₀ h1 (congrArg Prod.fst h)
  have h2 : Complex.exp (s * (2 * Complex.I)) = Complex.exp (t * (2 * Complex.I)) :=
    mul_right_cancel₀ h2 (congrArg Prod.snd h)
  have h1 : Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) := by
    have e : ∀ r : ℝ, (r * Complex.I : ℂ) = r * (3 * Complex.I) - r * (2 * Complex.I) :=
      fun r => by ring
    rw [e, e, Complex.exp_sub, Complex.exp_sub, h2, h3]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨k, ?_⟩
  have hk' := congrArg Complex.im hk
  simp at hk'
  linarith

/-! ### The trefoil -/

theorem exists_radius : ∃ b : ℝ, 0 < b ∧ b ^ 2 + b ^ 3 = 1 := by
  obtain ⟨b, hb, h⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    (f := fun b : ℝ => b ^ 2 + b ^ 3) (by fun_prop) (show (1 : ℝ) ∈ Icc _ _ by norm_num)
  refine ⟨b, hb.1.lt_of_ne fun h0 => ?_, h⟩
  subst h0
  norm_num at h

/-- The absolute value `b` of the second coordinate on the trefoil. -/
def radius : ℝ := exists_radius.choose

theorem radius_pos : 0 < radius := exists_radius.choose_spec.1

theorem radius_eq : radius ^ 2 + radius ^ 3 = 1 := exists_radius.choose_spec.2

/-- A point of the trefoil. -/
def basePoint : ℂ × ℂ := (Complex.I * Real.sqrt (radius ^ 3), radius)

theorem basePoint_fst_ne_zero : basePoint.1 ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (pow_pos radius_pos 3)).ne')

theorem basePoint_snd_ne_zero : basePoint.2 ≠ 0 := Complex.ofReal_ne_zero.2 radius_pos.ne'

theorem norm_basePoint : ‖basePoint.1‖ ^ 2 + ‖basePoint.2‖ ^ 2 = 1 := by
  simp only [basePoint, norm_mul, Complex.norm_I, Complex.norm_real, one_mul, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (pow_pos radius_pos 3).le]
  linarith [radius_eq]

theorem poly_basePoint : poly basePoint = 0 := by
  have hs : (Real.sqrt (radius ^ 3) : ℂ) ^ 2 = radius ^ 3 := by
    exact_mod_cast Real.sq_sqrt (pow_pos radius_pos 3).le
  simp only [poly, basePoint, mul_pow, Complex.I_sq, hs]
  ring

theorem contDiff_turn_left (p : ℂ × ℂ) : ContDiff ℝ ∞ fun t => turn t p :=
  contDiff_turn.comp (contDiff_id.prodMk contDiff_const)

/-- The trefoil: the torus knot `(i a e^{3it}, b e^{2it})` with `a² = b³` in the unit sphere of
`ℂ²`. -/
def trefoil : Knot.Link (𝓡 3) S3 1 where
  toFun _ t := toSphere (turn t basePoint) (norm_turn t norm_basePoint)
  contMDiff' _ := (coord.contDiff.comp (contDiff_turn_left _)).contMDiff.codRestrict_sphere _
  periodic' _ t := Subtype.ext (congrArg coord (turn_add_two_pi t _))
  mfderiv_ne_zero' _ t h := by
    have hd := mfderiv_coe_comp_curve
      (fun t => toSphere (turn t basePoint) (norm_turn t norm_basePoint)) t
      (((coord.contDiff.comp (contDiff_turn_left _)).contMDiff.codRestrict_sphere _
        t).mdifferentiableAt (by simp))
    rw [h] at hd
    have hd' := (coord.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_turn basePoint t)).deriv
    have h0 : coord (Complex.I • euler (turn t basePoint)) = 0 :=
      hd'.symm.trans (hd.symm.trans (map_zero _))
    simpa [euler, turn, basePoint_snd_ne_zero] using congrArg Prod.snd (coord.map_eq_zero_iff.1 h0)
  injective' i j s t h := ⟨Subsingleton.elim i j, exists_int_of_turn_eq basePoint_fst_ne_zero
    basePoint_snd_ne_zero (coord.injective (congrArg Subtype.val h))⟩

theorem mem_boundary_iff (x : fibre) : x ∈ (𝓡∂ 2).boundary fibre ↔ poly x = 0 := by
  show (𝓡∂ 2).IsBoundaryPoint x ↔ _
  rw [(𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint, isInteriorPoint_iff, not_lt]
  refine ⟨fun h => Complex.ext (le_antisymm h x.2.2.2) x.2.2.1, fun h => ?_⟩
  rw [h, Complex.zero_re]

/-- The zeros of `z² + w³` in the unit sphere lie on the trefoil. -/
theorem exists_turn_eq {p : ℂ × ℂ} (hp : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1) (h : poly p = 0) :
    ∃ t, turn t basePoint = p := by
  have hz : p.1 ^ 2 = -p.2 ^ 3 := eq_neg_of_add_eq_zero_left h
  have hw : ‖p.2‖ = radius := by
    have h1 : ‖p.1‖ ^ 2 = ‖p.2‖ ^ 3 := by rw [← norm_pow, hz, norm_neg, norm_pow]
    have h2 : ‖p.2‖ ^ 2 + ‖p.2‖ ^ 3 = radius ^ 2 + radius ^ 3 := by
      rw [radius_eq, ← h1, add_comm, hp]
    have hr := radius_pos
    have h3 : (‖p.2‖ - radius) *
        (‖p.2‖ + radius + ‖p.2‖ ^ 2 + ‖p.2‖ * radius + radius ^ 2) = 0 := by
      linear_combination h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (by positivity))
  set α := Complex.arg p.2
  -- the rotations by `α / 2` and by `α / 2 + π` have the right second coordinate
  have e2 : ∀ k : ℕ, (turn (α / 2 + k * Real.pi) basePoint).2 = p.2 := fun k => by
    have h1 : Complex.exp ((α / 2 + k * Real.pi : ℝ) * (2 * Complex.I)) =
        Complex.exp (α * Complex.I) :=
      Complex.exp_eq_exp_iff_exists_int.2 ⟨k, by push_cast; ring⟩
    have h2 := Complex.norm_mul_exp_arg_mul_I p.2
    rw [hw] at h2
    show Complex.exp _ * (radius : ℂ) = p.2
    rw [h1, mul_comm, h2]
  have hsq : p.1 ^ 2 = (turn (α / 2) basePoint).1 ^ 2 := by
    have h1 := poly_turn (α / 2) basePoint
    have h2 := e2 0
    rw [Nat.cast_zero, zero_mul, add_zero] at h2
    rw [poly_basePoint, mul_zero, poly, h2] at h1
    linear_combination hz - h1
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h1 | h1
  · exact ⟨α / 2, Prod.ext h1.symm (by simpa using e2 0)⟩
  · refine ⟨α / 2 + Real.pi, Prod.ext ?_ (by simpa using e2 1)⟩
    have e3 : Complex.exp ((α / 2 + Real.pi : ℝ) * (3 * Complex.I)) =
        -Complex.exp ((α / 2 : ℝ) * (3 * Complex.I)) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, show (Real.pi : ℂ) * (3 * Complex.I) =
        Real.pi * Complex.I + 2 * Real.pi * Complex.I by ring, Complex.exp_add,
        Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I]
      ring
    rw [h1]
    simp only [turn, e3]
    ring

/-- The boundary of the surface is the trefoil. -/
theorem image_boundary : embed '' (𝓡∂ 2).boundary fibre = trefoil.carrier := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, ht⟩ := exists_turn_eq x.2.1 ((mem_boundary_iff x).1 hx)
    exact mem_iUnion.2 ⟨0, t, Subtype.ext (congrArg coord ht)⟩
  · intro hq
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
    have h0 : poly (turn t basePoint) = 0 := by rw [poly_turn, poly_basePoint, mul_zero]
    have h : turn t basePoint ∈ fibre := ⟨norm_turn t norm_basePoint, by simp [h0], by simp [h0]⟩
    exact ⟨⟨_, h⟩, (mem_boundary_iff _).2 h0, rfl⟩

/-- At a point of the trefoil, an outward vector of the surface followed by the velocity of the
trefoil is a positive basis. -/
theorem orientation_of_velocity (x : fibre) (i : Fin 1) (t : ℝ)
    (b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (hxt : embed x = trefoil i t)
    (hout : Manifold.IsOutwardPointing (𝓡∂ 2) x (b 0))
    (hvel : (mfderiv (𝓡∂ 2) (𝓡 3) embed x (b 1) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (trefoil i) t (1 : ℝ)) :
    (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation =
      orientation.toFun x := by
  have hx : (x : ℂ × ℂ) = turn t basePoint := coord.injective (congrArg Subtype.val hxt)
  refine orientation_boundary (by rw [hx, poly_turn, poly_basePoint, mul_zero]) b hout
    (coord.injective ?_)
  have hd := mfderiv_coe_comp_curve (trefoil i) t
    ((trefoil.contMDiff i t).mdifferentiableAt (by simp))
  have hd' := (coord.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_turn basePoint t)).deriv
  refine (mfderiv_coe_embed x (b 1)).symm.trans (Eq.trans ?_ (hd.trans (hd'.trans ?_)))
  · refine (congrArg (fun v : EuclideanSpace ℝ (Fin 3) =>
      (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) (embed x) v : E4)) hvel).trans ?_
    exact congrArg (fun p : S3 => (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) p
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (trefoil i) t (1 : ℝ)) : E4)) hxt
  · rw [hx]
    rfl

end TrefoilFibre

end

/-
The nearest-point retraction of hyperbolic 3-space onto a convex set is distance decreasing.
-/
import Canon.Lemmas.Kleinian.NearestPoint.Basic

/-!
# The nearest-point retraction does not increase distances

For unit future vectors `u`, `v` with nearest vectors `p`, `q` in a convex future cone the pairing
of `p` and `q` is at most that of `u` and `v`.  On the hyperboloid this says that the nearest-point
retraction of hyperbolic 3-space onto the convex set cut out by the cone is 1-Lipschitz.

## Main results

* `Kleinian.IsNearest.pairing_le_pairing`: the contraction inequality.
* `Kleinian.sheetVector_retract`: the retraction in coordinates.
* `Kleinian.lipschitzWith_retract`: the retraction of hyperbolic 3-space is 1-Lipschitz.
-/

noncomputable section

open Set Filter Topology
open UpperHalfSpace (minkowskiPairing minkowskiPairing_comm minkowskiPairing_self_neg
  minkowskiPairing_add_left minkowskiPairing_add_right minkowskiPairing_sub_left
  minkowskiPairing_sub_right minkowskiPairing_smul_left minkowskiPairing_smul_right)
open Hyperbolic.UpperHalfSpace (sheetVector)

namespace Kleinian

variable {C : Set (Fin 4 → ℝ)} {u v p q : Fin 4 → ℝ}

/-- The Cauchy–Schwarz inequality on the orthogonal complement of a timelike vector, where the
pairing is negative definite. -/
theorem sq_pairing_le_of_orthogonal {x y : Fin 4 → ℝ} (hp : 0 < minkowskiPairing p p)
    (hx : minkowskiPairing x p = 0) (hy : minkowskiPairing y p = 0) :
    minkowskiPairing x y ^ 2 ≤ minkowskiPairing x x * minkowskiPairing y y := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [minkowskiPairing]
  have hxx := minkowskiPairing_self_neg hx0 hp hx
  set w := minkowskiPairing x y • x - minkowskiPairing x x • y with hw
  have hwp : minkowskiPairing w p = 0 := by
    simp [hw, minkowskiPairing_sub_left, minkowskiPairing_smul_left, hx, hy]
  have hww : minkowskiPairing w w ≤ 0 := by
    rcases eq_or_ne w 0 with e | e
    · simp [e, minkowskiPairing]
    · exact (minkowskiPairing_self_neg e hp hwp).le
  simp only [hw, minkowskiPairing_sub_left, minkowskiPairing_sub_right, minkowskiPairing_smul_left,
    minkowskiPairing_smul_right, minkowskiPairing_comm y x] at hww
  by_contra hlt
  push Not at hlt
  nlinarith [mul_pos (neg_pos.2 hxx) (sub_pos.2 hlt)]

/-- The scalar estimate behind the contraction inequality. -/
private theorem le_bound {a b c D S σ τ : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hσ : 0 ≤ σ)
    (hτ : 0 ≤ τ) (hD : 0 < D)
    (key : (D * (D * S - c * (σ * τ))) ^ 2 ≤
      (D ^ 2 * (1 - a ^ 2) + D * σ ^ 2) * (D ^ 2 * (1 - b ^ 2) + D * τ ^ 2))
    (hy : D ^ 2 * (1 - b ^ 2) + D * τ ^ 2 ≤ 0) :
    c ≤ a * b * c + a * τ + b * σ + S := by
  have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  -- both factors are bounded by what they are without the square
  have h2 : (D ^ 2 * (1 - a ^ 2) + D * σ ^ 2) * (D ^ 2 * (1 - b ^ 2) + D * τ ^ 2) ≤
      (D ^ 2 * (a ^ 2 - 1)) * (D ^ 2 * (b ^ 2 - 1)) := by
    rw [← neg_mul_neg]
    refine mul_le_mul ?_ ?_ (neg_nonneg.2 hy) ?_
    · linarith [mul_nonneg hD.le (sq_nonneg σ)]
    · linarith [mul_nonneg hD.le (sq_nonneg τ)]
    · exact mul_nonneg (sq_nonneg D) (sub_nonneg.2 (one_le_pow₀ ha))
  have h3 : (D ^ 2 * (a ^ 2 - 1)) * (D ^ 2 * (b ^ 2 - 1)) ≤ (D ^ 2 * (a * b - 1)) ^ 2 := by
    linarith [mul_nonneg (sq_nonneg (D ^ 2)) (sq_nonneg (a - b))]
  have habs := abs_le_of_sq_le_sq (key.trans (h2.trans h3))
    (mul_nonneg (sq_nonneg D) (sub_nonneg.2 hab))
  have h4 : -(D * (a * b - 1)) ≤ D * S - c * (σ * τ) :=
    le_of_mul_le_mul_left (by linarith [(abs_le.1 habs).1]) hD
  have h5 : -(a * b - 1) ≤ S := by
    refine le_of_mul_le_mul_left ?_ hD
    linarith [mul_nonneg (zero_le_one.trans hc) (mul_nonneg hσ hτ)]
  linarith [mul_nonneg (zero_le_one.trans ha) hτ, mul_nonneg (zero_le_one.trans hb) hσ,
    mul_le_mul_of_nonneg_right hab (sub_nonneg.2 hc)]

/-- **The contraction inequality**: nearest vectors pair at most as much as the vectors do. -/
theorem IsNearest.pairing_le_pairing (hC : IsFutureCone C) (hu : minkowskiPairing u u = 1)
    (hu0 : 0 < u 0) (hv : minkowskiPairing v v = 1) (hv0 : 0 < v 0) (hp : IsNearest C u p)
    (hq : IsNearest C v q) : minkowskiPairing p q ≤ minkowskiPairing u v := by
  have one_le : ∀ {x y : Fin 4 → ℝ}, minkowskiPairing x x = 1 → 0 < x 0 →
      minkowskiPairing y y = 1 → 0 < y 0 → 1 ≤ minkowskiPairing x y := fun {x y} hx hx0 hy hy0 => by
    have h := sq_le_minkowskiPairing_sq hx y
    have hp := UpperHalfSpace.minkowskiPairing_pos (hx.symm ▸ zero_le_one) hx0
      (hy.symm ▸ one_pos) hy0
    nlinarith
  have ha : 1 ≤ minkowskiPairing u p := one_le hu hu0 hp.unit (hp.zero_pos hC)
  have hb : 1 ≤ minkowskiPairing v q := one_le hv hv0 hq.unit (hq.zero_pos hC)
  have hc : 1 ≤ minkowskiPairing p q := one_le hp.unit (hp.zero_pos hC) hq.unit (hq.zero_pos hC)
  have huv : 1 ≤ minkowskiPairing u v := one_le hu hu0 hv hv0
  rcases hc.eq_or_lt with h1 | h1
  · exact h1 ▸ huv
  set a := minkowskiPairing u p with ha'
  set b := minkowskiPairing v q with hb'
  set c := minkowskiPairing p q with hc'
  set σ := minkowskiPairing u q - a * c
  set τ := minkowskiPairing v p - b * c
  have hσ : 0 ≤ σ := sub_nonneg.2 (hp.le q hq.mem)
  have hτ : 0 ≤ τ := sub_nonneg.2 (by simpa [hc', minkowskiPairing_comm q p] using hq.le p hp.mem)
  set D := c ^ 2 - 1
  have hD : 0 < D := by simp only [D]; nlinarith
  set s := u - a • p
  set s' := v - b • q
  set S := minkowskiPairing s s'
  have hS : minkowskiPairing u v = a * b * c + a * τ + b * σ + S := by
    simp only [S, s, s', σ, τ, minkowskiPairing_sub_left, minkowskiPairing_sub_right,
      minkowskiPairing_smul_left, minkowskiPairing_smul_right, minkowskiPairing_comm p v, ← hc']
    ring
  -- the parts of `s` and `s'` orthogonal to both nearest vectors
  set x := D • s + σ • (q - c • p)
  set y := D • s' + τ • (p - c • q)
  have hxp : minkowskiPairing x p = 0 := by
    simp only [x, s, minkowskiPairing_add_left, minkowskiPairing_sub_left,
      minkowskiPairing_smul_left, hp.unit, minkowskiPairing_comm q p, ← ha', ← hc']
    ring
  have hyp : minkowskiPairing y p = 0 := by
    simp only [y, s', minkowskiPairing_add_left, minkowskiPairing_sub_left,
      minkowskiPairing_smul_left, hp.unit, minkowskiPairing_comm q p, ← hc', τ, D]
    ring
  have hxx : minkowskiPairing x x = D ^ 2 * (1 - a ^ 2) + D * σ ^ 2 := by
    simp only [x, s, minkowskiPairing_add_left, minkowskiPairing_sub_left,
      minkowskiPairing_add_right, minkowskiPairing_sub_right, minkowskiPairing_smul_left,
      minkowskiPairing_smul_right, hu, hp.unit, hq.unit, minkowskiPairing_comm q p,
      minkowskiPairing_comm p u, minkowskiPairing_comm q u, ← ha', ← hc', σ, D]
    ring
  have hyy : minkowskiPairing y y = D ^ 2 * (1 - b ^ 2) + D * τ ^ 2 := by
    simp only [y, s', minkowskiPairing_add_left, minkowskiPairing_sub_left,
      minkowskiPairing_add_right, minkowskiPairing_sub_right, minkowskiPairing_smul_left,
      minkowskiPairing_smul_right, hv, hp.unit, hq.unit, minkowskiPairing_comm q p,
      minkowskiPairing_comm p v, minkowskiPairing_comm q v, ← hb', ← hc', τ, D]
    ring
  have hxy : minkowskiPairing x y = D * (D * S - c * (σ * τ)) := by
    simp only [x, y, S, s, s', minkowskiPairing_add_left, minkowskiPairing_sub_left,
      minkowskiPairing_add_right, minkowskiPairing_sub_right, minkowskiPairing_smul_left,
      minkowskiPairing_smul_right, hp.unit, hq.unit, minkowskiPairing_comm q p,
      minkowskiPairing_comm p v, minkowskiPairing_comm q v, ← ha', ← hb', ← hc', σ, τ, D]
    ring
  have key := sq_pairing_le_of_orthogonal (hp.unit.symm ▸ one_pos) hxp hyp
  rw [hxy, hxx, hyy] at key
  have hy0 : minkowskiPairing y y ≤ 0 := by
    rcases eq_or_ne y 0 with e | e
    · simp [e, minkowskiPairing]
    · exact (minkowskiPairing_self_neg e (hp.unit.symm ▸ one_pos) hyp).le
  rw [hyy] at hy0
  rw [hS]
  exact le_bound ha hb hc hσ hτ hD key hy0

/-- The point of hyperbolic 3-space whose vector is the nearest vector of `u`. -/
def retract (C : Set (Fin 4 → ℝ)) (u : Fin 4 → ℝ) : Hyperbolic.UpperHalfSpace :=
  @Function.invFun _ _ ⟨Hyperbolic.UpperHalfSpace.mk 0 1 one_pos⟩ sheetVector (nearest C u)

/-- The vector of the retracted point is the nearest vector. -/
theorem sheetVector_retract (hC : IsFutureCone C) (h : u ∈ sees C) :
    sheetVector (retract C u) = nearest C u :=
  have hn := isNearest_nearest (exists_isNearest hC h.1 h.2.1 h.2.2.1 h.2.2.2)
  Function.invFun_eq (Hyperbolic.UpperHalfSpace.exists_sheetVector_eq hn.unit (hn.zero_pos hC))

/-- The vector of the retracted point is nearest. -/
theorem isNearest_retract (hC : IsFutureCone C) (h : u ∈ sees C) :
    IsNearest C u (sheetVector (retract C u)) :=
  sheetVector_retract hC h ▸ isNearest_nearest (exists_isNearest hC h.1 h.2.1 h.2.2.1 h.2.2.2)

/-- The retraction is continuous on the vectors that see the cone. -/
theorem continuousOn_retract (hC : IsFutureCone C) : ContinuousOn (retract C) (sees C) :=
  continuousOn_iff_continuous_domRestrict.2 <|
    Hyperbolic.UpperHalfSpace.continuous_of_continuous_sheetVector <| by
      refine (continuousOn_iff_continuous_domRestrict.1 (continuousOn_nearest hC)).congr fun u => ?_
      exact (sheetVector_retract hC u.2).symm

/-- Every point of hyperbolic 3-space sees the cone. -/
theorem sheetVector_mem_sees (C : Set (Fin 4 → ℝ)) (X : Hyperbolic.UpperHalfSpace) :
    sheetVector X ∈ sees C := by
  have h1 := Hyperbolic.UpperHalfSpace.sheetVector_self X
  have h0 := Hyperbolic.UpperHalfSpace.sheetVector_zero_pos X
  exact ⟨fun e => by simp [e] at h0, h1.symm ▸ zero_le_one, h0.le, Or.inl (h1.symm ▸ one_pos)⟩

/-- The retraction fixes the convex set. -/
theorem retract_sheetVector_of_mem (hC : IsFutureCone C) {X : Hyperbolic.UpperHalfSpace}
    (hX : sheetVector X ∈ C) : retract C (sheetVector X) = X := by
  have hs := sheetVector_mem_sees C X
  refine Hyperbolic.UpperHalfSpace.sheetVector_injective ?_
  exact (isNearest_retract hC hs).unique hC
    (isNearest_self hX (Hyperbolic.UpperHalfSpace.sheetVector_self X)) hs.1 hs.2.1 hs.2.2.1

/-- **The nearest-point retraction of hyperbolic 3-space is 1-Lipschitz.** -/
theorem lipschitzWith_retract (hC : IsFutureCone C) :
    LipschitzWith 1 fun X => retract C (sheetVector X) := by
  refine LipschitzWith.of_dist_le_mul fun X Y => ?_
  rw [NNReal.coe_one, one_mul]
  refine (Real.cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg).1 ?_
  rw [Hyperbolic.UpperHalfSpace.cosh_dist_eq_pairing,
    Hyperbolic.UpperHalfSpace.cosh_dist_eq_pairing]
  exact (isNearest_retract hC (sheetVector_mem_sees C X)).pairing_le_pairing hC
    (Hyperbolic.UpperHalfSpace.sheetVector_self X)
    (Hyperbolic.UpperHalfSpace.sheetVector_zero_pos X)
    (Hyperbolic.UpperHalfSpace.sheetVector_self Y)
    (Hyperbolic.UpperHalfSpace.sheetVector_zero_pos Y)
    (isNearest_retract hC (sheetVector_mem_sees C Y))

end Kleinian

/-
Associativity of the connected sum of knots.
-/
import Canon.Lemmas.Knot.ConnectedSumUnique

/-!
# The connected sum is associative

Three knots have a triple connected sum in which both bracketings are visible at once.  Every knot
is isotopic to a *corner-capped* knot: the plane circle `t ↦ (cos t, sin t, 0)` except over one
open quadrant of the plane, where the knot stays over that quadrant.  Such a representative is
obtained from a right-capped one by a Möbius map that preserves the circle and squeezes the
half-space `x < 0` into a ball, followed by an eighth of a turn about the `z`-axis.  Quarter turns
put three corner-capped knots over three different quadrants of the same circle.  The plane
`x = 0` then separates the first two from the third, the plane `y = 0` separates the first from
the last two, and a quarter turn carries one plane to the other.

Together with the uniqueness of the connected sum this gives the associativity of the connected
sum as a relation between isotopy classes, and it shows that the connected sum of a finite list
of knots depends neither on the bracketing nor on the order of the list.

## Main results

* `Knot.exists_isotopic_isCornerCapped`: corner-capped representatives exist.
* `Knot.exists_isConnectedSum_assoc`: a common triple sum for both bracketings.
* `Knot.IsConnectedSum.assoc`, `Knot.IsConnectedSum.assoc_symm`: associativity.
* `Knot.isIteratedConnectedSum_cons`, `Knot.isIteratedConnectedSum_append`,
  `Knot.isIteratedConnectedSum_concat`: the connected sum of a list, split at any place.
* `Knot.IsIteratedConnectedSum.perm`: the connected sum of a list does not depend on the order.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-! ### Turning a curve about the third axis -/

/-- The closed curve `k` turned by the angle `θ` about the `z`-axis, with its parameter shifted
by `θ`: the plane circle, with its standard parametrization, is turned into itself. -/
def turnCurve (θ : ℝ) (k : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun t => rotZ θ (k (t - θ))

/-- Turning the standard parametrization of the plane circle gives it back. -/
theorem turnCurve_unknotCurve (θ : ℝ) : turnCurve θ unknotCurve = unknotCurve := by
  funext t
  have hc : Real.cos t = Real.cos θ * Real.cos (t - θ) - Real.sin θ * Real.sin (t - θ) := by
    rw [← Real.cos_add]; congr 1; ring
  have hs : Real.sin t = Real.sin θ * Real.cos (t - θ) + Real.cos θ * Real.sin (t - θ) := by
    rw [← Real.sin_add]; congr 1; ring
  show rotZ θ (unknotCurve (t - θ)) = unknotCurve t
  rw [rotZ_apply]
  ext i
  fin_cases i
  · exact hc.symm
  · exact hs.symm
  · rfl

/-- Turning back undoes a turn. -/
theorem turnCurve_neg_turnCurve (θ : ℝ) (k : ℝ → EuclideanSpace ℝ (Fin 3)) :
    turnCurve (-θ) (turnCurve θ k) = k := by
  funext t
  show rotZ (-θ) (rotZ θ (k (t - -θ - θ))) = k t
  rw [rotZ_neg_rotZ]
  congr 1
  ring

/-- Turning undoes a turn back. -/
theorem turnCurve_turnCurve_neg (θ : ℝ) (k : ℝ → EuclideanSpace ℝ (Fin 3)) :
    turnCurve θ (turnCurve (-θ) k) = k := by
  have h := turnCurve_neg_turnCurve (-θ) k
  rwa [neg_neg] at h

/-- The quarter turn about the `z`-axis is `(x, y, z) ↦ (-y, x, z)`. -/
theorem rotZ_pi_div_two (p : EuclideanSpace ℝ (Fin 3)) :
    rotZ (Real.pi / 2) p = !₂[-p 1, p 0, p 2] := by
  rw [rotZ_apply]
  ext i; fin_cases i <;> simp

/-- The quarter turn back about the `z`-axis is `(x, y, z) ↦ (y, -x, z)`. -/
theorem rotZ_neg_pi_div_two (p : EuclideanSpace ℝ (Fin 3)) :
    rotZ (-(Real.pi / 2)) p = !₂[p 1, -p 0, p 2] := by
  rw [rotZ_apply]
  ext i; fin_cases i <;> simp

namespace Link

variable {n : ℕ}

/-- The link `K` turned by the angle `θ` about the `z`-axis, with the parameter of every component
shifted by `θ`. -/
def turn (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (θ : ℝ) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  (K.rotZ θ).reparam (fun _ t => t - θ) (fun _ => contDiff_id.sub contDiff_const)
    (fun _ t => by
      have hd : HasDerivAt (fun t : ℝ => t - θ) 1 t := (hasDerivAt_id t).sub_const θ
      rw [hd.deriv]
      exact one_pos)
    (fun _ t => by ring)

/-- The components of a turned link. -/
theorem turn_apply (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (θ : ℝ) (i : Fin n) : K.turn θ i = turnCurve θ (K i) := rfl

/-- A turned link is isotopic to the link it comes from. -/
theorem turn_isotopic (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (θ : ℝ) : (K.turn θ).IsotopicB K :=
  ((K.isotopic_rotZ θ).trans (isotopic_reparam _ _ _ _ _)).symm

end Link

/-! ### Corner-capped curves -/

/-- A closed curve `k` in `ℝ³` is *corner-capped*, for the signs `a` and `b` (two numbers `±1`
naming a quadrant of the plane), if it runs along the plane circle `t ↦ (cos t, sin t, 0)` at all
parameters outside a window `a cos t > c`, `b sin t > c` with `c > 0`, and if at the parameters
with `a cos t > 0` and `b sin t > 0` it lies in the region `a x > 0`, `b y > 0`.  So the curve is
the circle except over one open quadrant, where it stays over that quadrant. -/
def IsCornerCapped (a b : ℝ) (k : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ c > 0, (∀ t, ¬(c < a * Real.cos t ∧ c < b * Real.sin t) → k t = unknotCurve t) ∧
    ∀ t, 0 < a * Real.cos t → 0 < b * Real.sin t → 0 < a * (k t) 0 ∧ 0 < b * (k t) 1

/-- A corner-capped curve is the circle at the parameters where `a cos t ≤ 0`. -/
theorem IsCornerCapped.eq_of_cos {a b : ℝ} {k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsCornerCapped a b k) {t : ℝ} (ht : a * Real.cos t ≤ 0) : k t = unknotCurve t := by
  obtain ⟨c, hc, hcap, -⟩ := h
  exact hcap t fun h' => by linarith [h'.1]

/-- A corner-capped curve is the circle at the parameters where `b sin t ≤ 0`. -/
theorem IsCornerCapped.eq_of_sin {a b : ℝ} {k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsCornerCapped a b k) {t : ℝ} (ht : b * Real.sin t ≤ 0) : k t = unknotCurve t := by
  obtain ⟨c, hc, hcap, -⟩ := h
  exact hcap t fun h' => by linarith [h'.2]

/-- A curve that is corner-capped over a quadrant on the left is right-capped. -/
theorem IsCornerCapped.isRightCapped {b : ℝ} {k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsCornerCapped (-1) b k) : IsRightCapped k := by
  obtain ⟨c, hc, hcap, hreg⟩ := id h
  refine ⟨-c, by linarith, fun t ht => hcap t fun h' => by linarith [h'.1], fun t ht => ?_⟩
  by_cases hb : 0 < b * Real.sin t
  · have := (hreg t (by linarith) hb).1
    linarith
  · rw [h.eq_of_sin (not_lt.1 hb)]
    exact ht

/-- A curve that is corner-capped over a quadrant on the right is left-capped. -/
theorem IsCornerCapped.isLeftCapped {b : ℝ} {k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsCornerCapped 1 b k) : IsLeftCapped k := by
  obtain ⟨c, hc, hcap, hreg⟩ := id h
  refine ⟨c, hc, fun t ht => hcap t fun h' => by linarith [h'.1], fun t ht => ?_⟩
  by_cases hb : 0 < b * Real.sin t
  · have := (hreg t (by linarith) hb).1
    linarith
  · rw [h.eq_of_sin (not_lt.1 hb)]
    exact ht

/-- A quarter turn carries a corner-capped curve to the curve capped over the next quadrant. -/
theorem IsCornerCapped.quarterTurn {a b : ℝ} {k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsCornerCapped a b k) : IsCornerCapped (-b) a (turnCurve (Real.pi / 2) k) := by
  obtain ⟨c, hc, hcap, hreg⟩ := h
  have hcos : ∀ t : ℝ, Real.cos (t - Real.pi / 2) = Real.sin t := fun t => by
    rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hsin : ∀ t : ℝ, Real.sin (t - Real.pi / 2) = -Real.cos t := fun t => by
    rw [Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  refine ⟨c, hc, fun t ht => ?_, fun t h1 h2 => ?_⟩
  · have h0 : k (t - Real.pi / 2) = unknotCurve (t - Real.pi / 2) := by
      refine hcap _ fun h' => ht ⟨?_, ?_⟩
      · have := h'.2
        rw [hsin] at this
        linarith
      · have := h'.1
        rw [hcos] at this
        exact this
    show rotZ (Real.pi / 2) (k (t - Real.pi / 2)) = unknotCurve t
    rw [h0]
    exact congrFun (turnCurve_unknotCurve (Real.pi / 2)) t
  · have h0 := hreg (t - Real.pi / 2) (by rw [hcos]; exact h2) (by rw [hsin]; linarith)
    show 0 < -b * (rotZ (Real.pi / 2) (k (t - Real.pi / 2))) 0 ∧
      0 < a * (rotZ (Real.pi / 2) (k (t - Real.pi / 2))) 1
    rw [rotZ_pi_div_two]
    refine ⟨?_, h0.1⟩
    have : (!₂[-(k (t - Real.pi / 2)) 1, (k (t - Real.pi / 2)) 0, (k (t - Real.pi / 2)) 2] :
        EuclideanSpace ℝ (Fin 3)) 0 = -(k (t - Real.pi / 2)) 1 := rfl
    rw [this]
    linarith [h0.2]

/-- A quarter turn back carries a corner-capped curve to the curve capped over the previous
quadrant. -/
theorem IsCornerCapped.quarterTurn_neg {a b : ℝ} {k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsCornerCapped a b k) : IsCornerCapped b (-a) (turnCurve (-(Real.pi / 2)) k) := by
  obtain ⟨c, hc, hcap, hreg⟩ := h
  have hcos : ∀ t : ℝ, Real.cos (t - -(Real.pi / 2)) = -Real.sin t := fun t => by
    rw [sub_neg_eq_add, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hsin : ∀ t : ℝ, Real.sin (t - -(Real.pi / 2)) = Real.cos t := fun t => by
    rw [sub_neg_eq_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  refine ⟨c, hc, fun t ht => ?_, fun t h1 h2 => ?_⟩
  · have h0 : k (t - -(Real.pi / 2)) = unknotCurve (t - -(Real.pi / 2)) := by
      refine hcap _ fun h' => ht ⟨?_, ?_⟩
      · have := h'.2
        rw [hsin] at this
        exact this
      · have := h'.1
        rw [hcos] at this
        linarith
    show rotZ (-(Real.pi / 2)) (k (t - -(Real.pi / 2))) = unknotCurve t
    rw [h0]
    exact congrFun (turnCurve_unknotCurve (-(Real.pi / 2))) t
  · have h0 := hreg (t - -(Real.pi / 2)) (by rw [hcos]; linarith) (by rw [hsin]; exact h1)
    show 0 < b * (rotZ (-(Real.pi / 2)) (k (t - -(Real.pi / 2)))) 0 ∧
      0 < -a * (rotZ (-(Real.pi / 2)) (k (t - -(Real.pi / 2)))) 1
    rw [rotZ_neg_pi_div_two]
    refine ⟨h0.2, ?_⟩
    have : (!₂[(k (t - -(Real.pi / 2))) 1, -(k (t - -(Real.pi / 2))) 0,
        (k (t - -(Real.pi / 2))) 2] : EuclideanSpace ℝ (Fin 3)) 1 =
        -(k (t - -(Real.pi / 2))) 0 := rfl
    rw [this]
    linarith [h0.1]

/-- A curve that follows, at each parameter, one of two right-capped curves is right-capped. -/
theorem IsRightCapped.of_forall_eq_or {k₁ k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : IsRightCapped k₁) (h₂ : IsRightCapped k₂) (h : ∀ t, k t = k₁ t ∨ k t = k₂ t) :
    IsRightCapped k := by
  obtain ⟨c₁, hc₁, hcap₁, hrest₁⟩ := h₁
  obtain ⟨c₂, hc₂, hcap₂, hrest₂⟩ := h₂
  refine ⟨max c₁ c₂, max_lt hc₁ hc₂, fun t ht => ?_, fun t ht => ?_⟩
  · rcases h t with h' | h'
    · rw [h']; exact hcap₁ t (lt_of_le_of_lt (le_max_left _ _) ht)
    · rw [h']; exact hcap₂ t (lt_of_le_of_lt (le_max_right _ _) ht)
  · rcases h t with h' | h'
    · rw [h']; exact hrest₁ t ht
    · rw [h']; exact hrest₂ t ht

/-- A curve that follows, at each parameter, one of two left-capped curves is left-capped. -/
theorem IsLeftCapped.of_forall_eq_or {k₁ k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : IsLeftCapped k₁) (h₂ : IsLeftCapped k₂) (h : ∀ t, k t = k₁ t ∨ k t = k₂ t) :
    IsLeftCapped k := by
  obtain ⟨c₁, hc₁, hcap₁, hrest₁⟩ := h₁
  obtain ⟨c₂, hc₂, hcap₂, hrest₂⟩ := h₂
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun t ht => ?_, fun t ht => ?_⟩
  · rcases h t with h' | h'
    · rw [h']; exact hcap₁ t (lt_of_lt_of_le ht (min_le_left _ _))
    · rw [h']; exact hcap₂ t (lt_of_lt_of_le ht (min_le_right _ _))
  · rcases h t with h' | h'
    · rw [h']; exact hrest₁ t ht
    · rw [h']; exact hrest₂ t ht

/-! ### Corner-capped representatives -/

/-- The Möbius map `SumUnique.push (1 / 2)` carries the half-space `x < 0` into the region
`|y| < -x`. -/
theorem abs_push_apply_one_lt {v : EuclideanSpace ℝ (Fin 3)} (hv : v 0 < 0) :
    |SumUnique.push (1 / 2) v 1| < -SumUnique.push (1 / 2) v 0 := by
  have hD : 0 < SumUnique.den (1 / 2) v :=
    SumUnique.den_pos_of_apply_zero_neg (by norm_num) hv
  rw [SumUnique.push_apply_zero, SumUnique.push_apply_one, abs_lt]
  constructor
  · rw [neg_neg, div_lt_div_iff_of_pos_right hD]
    nlinarith [sq_nonneg (v 1 + 3 / 4), sq_nonneg (v 0), sq_nonneg (v 2)]
  · rw [← neg_div, div_lt_div_iff_of_pos_right hD]
    nlinarith [sq_nonneg (v 1 - 3 / 4), sq_nonneg (v 0), sq_nonneg (v 2)]

/-- A right-capped knot is isotopic to its image under each of the Möbius maps `SumUnique.push l`
with `0 ≤ l < 1`, reparametrised by `SumUnique.angle l`. -/
theorem exists_isotopic_push
    (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hk : IsRightCapped (k 0)) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) :
    ∃ k' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      k.IsotopicB k' ∧ k' 0 = fun t => SumUnique.push l (k 0 (SumUnique.angle l t)) := by
  obtain ⟨Γ, c, -, hΓ, hper, hderiv, hinj, -, -, h0, h1⟩ := SumUnique.capIsotopic_push k hk hl0 hl1
  have hcurve : ContDiff ℝ ∞ (Γ 1) := hΓ.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨Link.ofContDiff (fun _ => Γ 1) (fun _ => hcurve) (fun _ => hper 1) (fun _ => hderiv 1)
    (fun i j s t h => ⟨Subsingleton.elim i j, hinj 1 s t h⟩), ?_, h1⟩
  refine Link.isotopic_of_curveFamily k _ (fun u _ => Γ u) (fun _ => hΓ) (fun u _ _ => hper u)
    (fun u _ _ t => hderiv u t) (fun u _ i j s t h => ⟨Subsingleton.elim i j, hinj u s t h⟩)
    (fun i t => ?_) (fun i t => rfl)
  rw [Subsingleton.elim i 0, h0]

/-- **The push of a right-capped curve is corner-capped.**  Let `k` be a right-capped curve.
Moved by the Möbius map `SumUnique.push (1 / 2)`, reparametrised accordingly and turned by an
eighth of a turn, it is corner-capped over the quadrant `x < 0`, `y < 0`. -/
theorem IsRightCapped.isCornerCapped_push {k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsRightCapped k) :
    IsCornerCapped (-1) (-1) (turnCurve (Real.pi / 4) fun s =>
      SumUnique.push (1 / 2) (k (SumUnique.angle (1 / 2) s))) := by
  obtain ⟨c, hc, hcap, hrest⟩ := h
  have hl : |(1 / 2 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = √2 / 2 := ⟨_, rfl⟩
  have hcos4 : Real.cos (Real.pi / 4) = r := by rw [Real.cos_pi_div_four, hr]
  have hsin4 : Real.sin (Real.pi / 4) = r := by rw [Real.sin_pi_div_four, hr]
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr2 : r * r = 1 / 2 := by
    rw [hr]
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith
  have hr1 : r < 8 / 11 := by nlinarith
  -- the parameters at which the pushed curve is on the circle
  have hA : ∀ s : ℝ, c < Real.cos (SumUnique.angle (1 / 2) (s - Real.pi / 4)) →
      turnCurve (Real.pi / 4)
        (fun s => SumUnique.push (1 / 2) (k (SumUnique.angle (1 / 2) s))) s = unknotCurve s := by
    intro s hs
    show rotZ (Real.pi / 4)
      (SumUnique.push (1 / 2) (k (SumUnique.angle (1 / 2) (s - Real.pi / 4)))) = unknotCurve s
    have h0 : k (SumUnique.angle (1 / 2) (s - Real.pi / 4)) =
        unknotCurve (SumUnique.angle (1 / 2) (s - Real.pi / 4)) := hcap _ hs
    rw [h0, SumUnique.push_unknotCurve_angle hl]
    exact congrFun (turnCurve_unknotCurve (Real.pi / 4)) s
  -- the other parameters lie in the window, and there the curve is over the quadrant
  have hB : ∀ s : ℝ, Real.cos (SumUnique.angle (1 / 2) (s - Real.pi / 4)) ≤ c →
      (Real.cos s < -(1 / 10) ∧ Real.sin s < -(1 / 10)) ∧
        turnCurve (Real.pi / 4)
          (fun s => SumUnique.push (1 / 2) (k (SumUnique.angle (1 / 2) s))) s 0 < 0 ∧
        turnCurve (Real.pi / 4)
          (fun s => SumUnique.push (1 / 2) (k (SumUnique.angle (1 / 2) s))) s 1 < 0 := by
    intro s hs
    have hx : Real.cos (s - Real.pi / 4) = (Real.cos s + Real.sin s) * r := by
      rw [Real.cos_sub, hcos4, hsin4]
      ring
    have h5 := SumUnique.one_add_two_mul_cos_add_sq_pos hl (s - Real.pi / 4)
    have hneg : ((1 + (1 / 2 : ℝ) ^ 2) * Real.cos (s - Real.pi / 4) + 2 * (1 / 2)) /
        (1 + 2 * (1 / 2) * Real.cos (s - Real.pi / 4) + (1 / 2 : ℝ) ^ 2) < 0 := by
      rw [← SumUnique.cos_angle hl]
      linarith
    have hnum : (1 + (1 / 2 : ℝ) ^ 2) * Real.cos (s - Real.pi / 4) + 2 * (1 / 2) < 0 := by
      by_contra hcon
      have := div_nonneg (not_lt.1 hcon) h5.le
      linarith
    rw [hx] at hnum
    have hy : Real.cos s + Real.sin s < -(11 / 10) := by
      by_contra hcon
      have h1 : -(11 / 10) * r ≤ (Real.cos s + Real.sin s) * r :=
        mul_le_mul_of_nonneg_right (not_lt.1 hcon) hr0.le
      nlinarith
    refine ⟨⟨by linarith [Real.neg_one_le_sin s], by linarith [Real.neg_one_le_cos s]⟩, ?_⟩
    have hk0 : (k (SumUnique.angle (1 / 2) (s - Real.pi / 4))) 0 < 0 := hrest _ (by linarith)
    have hp := abs_lt.1 (abs_push_apply_one_lt hk0)
    show rotZ (Real.pi / 4)
        (SumUnique.push (1 / 2) (k (SumUnique.angle (1 / 2) (s - Real.pi / 4)))) 0 < 0 ∧
      rotZ (Real.pi / 4)
        (SumUnique.push (1 / 2) (k (SumUnique.angle (1 / 2) (s - Real.pi / 4)))) 1 < 0
    rw [rotZ_apply_zero, rotZ_apply_one, hcos4, hsin4]
    constructor
    · nlinarith [hp.1, hp.2]
    · nlinarith [hp.1, hp.2]
  refine ⟨1 / 10, by norm_num, fun s hs => ?_, fun s h1 h2 => ?_⟩
  · by_cases hct : c < Real.cos (SumUnique.angle (1 / 2) (s - Real.pi / 4))
    · exact hA s hct
    · exact absurd ⟨by linarith [(hB s (not_lt.1 hct)).1.1],
        by linarith [(hB s (not_lt.1 hct)).1.2]⟩ hs
  · by_cases hct : c < Real.cos (SumUnique.angle (1 / 2) (s - Real.pi / 4))
    · rw [hA s hct, unknotCurve_apply_zero, unknotCurve_apply_one]
      exact ⟨h1, h2⟩
    · obtain ⟨-, h3, h4⟩ := hB s (not_lt.1 hct)
      exact ⟨by linarith, by linarith⟩

/-- **Corner-capped representatives.**  Every knot in `ℝ³` is isotopic to a knot which is the
plane circle except over the quadrant `x < 0`, `y < 0`, where it stays over that quadrant. -/
theorem exists_isotopic_isCornerCapped
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      k.IsotopicB K ∧ IsCornerCapped (-1) (-1) (k 0) := by
  obtain ⟨k, hk, hcapped⟩ := exists_isotopic_isRightCapped K
  obtain ⟨k', hk', e⟩ := exists_isotopic_push k hcapped (l := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨k'.turn (Real.pi / 4), ((k'.turn_isotopic _).trans hk'.symm).trans hk, ?_⟩
  rw [Link.turn_apply, e]
  exact hcapped.isCornerCapped_push

/-! ### A common triple sum -/

/-- Three knots with corner-capped representatives have a triple connected sum which is at the
same time a sum of the first two with the third and a sum of the first with the last two.  The
three representatives are placed over three quadrants of the same circle. -/
theorem exists_isConnectedSum_assoc_of_isCornerCapped
    {K₁ K₂ K₃ P Q R : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hP : P.IsotopicB K₁) (hQ : Q.IsotopicB K₂) (hR : R.IsotopicB K₃)
    (cP : IsCornerCapped (-1) (-1) (P 0)) (cQ : IsCornerCapped (-1) (-1) (Q 0))
    (cR : IsCornerCapped (-1) (-1) (R 0)) :
    ∃ A B T : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsConnectedSum K₁ K₂ A ∧ IsConnectedSum A K₃ T ∧ IsConnectedSum K₂ K₃ B ∧
        IsConnectedSum K₁ B T := by
  -- the turned copies
  have cQp : IsCornerCapped 1 (-1) ((Q.turn (Real.pi / 2)) 0) := by
    have := cQ.quarterTurn
    rwa [neg_neg] at this
  have cRp : IsCornerCapped 1 (-1) ((R.turn (Real.pi / 2)) 0) := by
    have := cR.quarterTurn
    rwa [neg_neg] at this
  have cRpp : IsCornerCapped 1 1 (((R.turn (Real.pi / 2)).turn (Real.pi / 2)) 0) := by
    have := cRp.quarterTurn
    rwa [neg_neg] at this
  have cPm : IsCornerCapped (-1) 1 ((P.turn (-(Real.pi / 2))) 0) := by
    have := cP.quarterTurn_neg
    rwa [neg_neg] at this
  -- the sum of the first two
  obtain ⟨s', hs', ps'⟩ := exists_isSumPosition_of_capped P (Q.turn (Real.pi / 2))
    cP.isRightCapped cQp.isLeftCapped
  have hs : ∀ t, (s'.turn (-(Real.pi / 2))) 0 t =
      if Real.cos (t - -(Real.pi / 2)) ≤ 0 then (P.turn (-(Real.pi / 2))) 0 t else Q 0 t := by
    intro t
    show rotZ (-(Real.pi / 2)) (s' 0 (t - -(Real.pi / 2))) = _
    rw [hs']
    split_ifs with h
    · rfl
    · exact congrFun (turnCurve_neg_turnCurve (Real.pi / 2) (Q 0)) t
  have cs : IsRightCapped ((s'.turn (-(Real.pi / 2))) 0) := by
    refine IsRightCapped.of_forall_eq_or cPm.isRightCapped cQ.isRightCapped fun t => ?_
    rw [hs]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨T', hT', pT'⟩ := exists_isSumPosition_of_capped (s'.turn (-(Real.pi / 2)))
    (R.turn (Real.pi / 2)) cs cRp.isLeftCapped
  -- the sum of the last two
  obtain ⟨u', hu', pu'⟩ := exists_isSumPosition_of_capped Q (R.turn (Real.pi / 2))
    cQ.isRightCapped cRp.isLeftCapped
  have hu : ∀ t, (u'.turn (Real.pi / 2)) 0 t =
      if Real.cos (t - Real.pi / 2) ≤ 0 then (Q.turn (Real.pi / 2)) 0 t
      else ((R.turn (Real.pi / 2)).turn (Real.pi / 2)) 0 t := by
    intro t
    show rotZ (Real.pi / 2) (u' 0 (t - Real.pi / 2)) = _
    rw [hu']
    split_ifs with h <;> rfl
  have cu : IsLeftCapped ((u'.turn (Real.pi / 2)) 0) := by
    refine IsLeftCapped.of_forall_eq_or cQp.isLeftCapped cRpp.isLeftCapped fun t => ?_
    rw [hu]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨T'', hT'', pT''⟩ := exists_isSumPosition_of_capped P (u'.turn (Real.pi / 2))
    cP.isRightCapped cu
  -- the two triple sums agree up to a quarter turn
  have hcos : ∀ t : ℝ, Real.cos (t - Real.pi / 2) = Real.sin t := fun t => by
    rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hTT : T'' = T'.turn (Real.pi / 2) := by
    ext i t
    rw [Subsingleton.elim i 0]
    have h1 : (T'.turn (Real.pi / 2)) 0 t = rotZ (Real.pi / 2) (T' 0 (t - Real.pi / 2)) := rfl
    have h2 : rotZ (Real.pi / 2) ((s'.turn (-(Real.pi / 2))) 0 (t - Real.pi / 2)) = s' 0 t :=
      congrFun (turnCurve_turnCurve_neg (Real.pi / 2) (s' 0)) t
    have h3 : rotZ (Real.pi / 2) ((R.turn (Real.pi / 2)) 0 (t - Real.pi / 2)) =
        ((R.turn (Real.pi / 2)).turn (Real.pi / 2)) 0 t := rfl
    rw [h1, hT', hT'', hu, hcos]
    by_cases hc : Real.cos t ≤ 0 <;> by_cases hsn : Real.sin t ≤ 0
    · rw [if_pos hc, if_pos hsn, h2, hs', if_pos hc]
    · rw [if_pos hc, if_neg hsn, h3, cP.eq_of_sin (by linarith), cRpp.eq_of_cos (by linarith)]
    · rw [if_neg hc, if_pos hsn, if_pos hsn, h2, hs', if_neg hc]
    · rw [if_neg hc, if_neg hsn, if_neg hsn, h3]
  have iT : T''.IsotopicB T' := by
    rw [hTT]
    exact T'.turn_isotopic _
  refine ⟨s'.turn (-(Real.pi / 2)), u'.turn (Real.pi / 2), T', ?_, ?_, ?_, ?_⟩
  · exact (IsConnectedSum.of_isSumPosition ps').congr hP
      ((Q.turn_isotopic _).trans hQ) (s'.turn_isotopic _).symm
  · exact (IsConnectedSum.of_isSumPosition pT').congr (Link.IsotopicB.refl _)
      ((R.turn_isotopic _).trans hR) (Link.IsotopicB.refl _)
  · exact (IsConnectedSum.of_isSumPosition pu').congr hQ
      ((R.turn_isotopic _).trans hR) (u'.turn_isotopic _).symm
  · exact (IsConnectedSum.of_isSumPosition pT'').congr hP (Link.IsotopicB.refl _) iT

/-- **A common triple sum for both bracketings.**  Any three knots `K₁`, `K₂`, `K₃` in `ℝ³` have
connected sums `A` of `K₁` and `K₂` and `B` of `K₂` and `K₃`, and a knot `T` which is both a
connected sum of `A` and `K₃` and a connected sum of `K₁` and `B`. -/
theorem exists_isConnectedSum_assoc
    (K₁ K₂ K₃ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ A B T : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsConnectedSum K₁ K₂ A ∧ IsConnectedSum A K₃ T ∧ IsConnectedSum K₂ K₃ B ∧
        IsConnectedSum K₁ B T := by
  obtain ⟨P, hP, cP⟩ := exists_isotopic_isCornerCapped K₁
  obtain ⟨Q, hQ, cQ⟩ := exists_isotopic_isCornerCapped K₂
  obtain ⟨R, hR, cR⟩ := exists_isotopic_isCornerCapped K₃
  exact exists_isConnectedSum_assoc_of_isCornerCapped hP hQ hR cP cQ cR

/-! ### Associativity, and sums of lists -/

/-- **The connected sum is associative.**  A connected sum of `A` and `K₃`, where `A` is a
connected sum of `K₁` and `K₂`, is a connected sum of `K₁` and of some connected sum of `K₂` and
`K₃`. -/
theorem IsConnectedSum.assoc
    {K₁ K₂ K₃ A K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : IsConnectedSum K₁ K₂ A) (h₂ : IsConnectedSum A K₃ K) :
    ∃ B, IsConnectedSum K₂ K₃ B ∧ IsConnectedSum K₁ B K := by
  obtain ⟨A', B, T, a₁, a₂, a₃, a₄⟩ := exists_isConnectedSum_assoc K₁ K₂ K₃
  have hT : T.IsotopicB K :=
    (a₂.congr (a₁.isotopic h₁) (Link.IsotopicB.refl K₃) (Link.IsotopicB.refl T)).isotopic h₂
  exact ⟨B, a₃, a₄.congr (Link.IsotopicB.refl K₁) (Link.IsotopicB.refl B) hT⟩

/-- The connected sum is associative, from the right bracketing to the left one: a connected sum
of `K₁` and `B`, where `B` is a connected sum of `K₂` and `K₃`, is a connected sum of some
connected sum of `K₁` and `K₂` with `K₃`. -/
theorem IsConnectedSum.assoc_symm
    {K₁ K₂ K₃ B K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : IsConnectedSum K₂ K₃ B) (h₂ : IsConnectedSum K₁ B K) :
    ∃ A, IsConnectedSum K₁ K₂ A ∧ IsConnectedSum A K₃ K := by
  obtain ⟨A, B', T, a₁, a₂, a₃, a₄⟩ := exists_isConnectedSum_assoc K₁ K₂ K₃
  have hT : T.IsotopicB K :=
    (a₄.congr (Link.IsotopicB.refl K₁) (a₃.isotopic h₁) (Link.IsotopicB.refl T)).isotopic h₂
  exact ⟨A, a₁, a₂.congr (Link.IsotopicB.refl A) (Link.IsotopicB.refl K₃) hT⟩

/-- The connected sum of a list with a first entry `P`, whatever the length of the list: it is a
connected sum of `P` and of a connected sum of the rest. -/
theorem isIteratedConnectedSum_cons
    {P K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {Ps : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)} :
    IsIteratedConnectedSum (P :: Ps) K ↔
      ∃ K', IsIteratedConnectedSum Ps K' ∧ IsConnectedSum P K' K := by
  cases Ps with
  | nil =>
    constructor
    · intro h
      exact ⟨unknot, Link.IsotopicB.refl unknot,
        isConnectedSum_unknot_right_iff.2 (isIteratedConnectedSum_singleton.1 h).symm⟩
    · rintro ⟨K', hK', hs⟩
      exact (isConnectedSum_unknot_right_iff.1
        (hs.congr (Link.IsotopicB.refl P) hK' (Link.IsotopicB.refl K))).symm
  | cons Q Qs => exact Iff.rfl

/-- **The bracketing is immaterial.**  A knot is a connected sum of the concatenation of two
lists exactly when it is a connected sum of a connected sum of the first list and a connected sum
of the second. -/
theorem isIteratedConnectedSum_append
    {Ps Qs : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsIteratedConnectedSum (Ps ++ Qs) K ↔
      ∃ A B, IsIteratedConnectedSum Ps A ∧ IsIteratedConnectedSum Qs B ∧
        IsConnectedSum A B K := by
  induction Ps generalizing K with
  | nil =>
    rw [List.nil_append]
    constructor
    · intro h
      exact ⟨unknot, K, Link.IsotopicB.refl unknot, h, isConnectedSum_unknot_left K⟩
    · rintro ⟨A, B, hA, hB, hs⟩
      exact hB.congr (isConnectedSum_unknot_left_iff.1
        (hs.congr hA (Link.IsotopicB.refl B) (Link.IsotopicB.refl K)))
  | cons P Ps ih =>
    rw [List.cons_append, isIteratedConnectedSum_cons]
    constructor
    · rintro ⟨L, hL, hs⟩
      obtain ⟨A', B, hA', hB, hs'⟩ := ih.1 hL
      obtain ⟨A, hA, hs''⟩ := IsConnectedSum.assoc_symm hs' hs
      exact ⟨A, B, isIteratedConnectedSum_cons.2 ⟨A', hA', hA⟩, hB, hs''⟩
    · rintro ⟨A, B, hA, hB, hs⟩
      obtain ⟨A', hA', hsA⟩ := isIteratedConnectedSum_cons.1 hA
      obtain ⟨L, hL, hs'⟩ := IsConnectedSum.assoc hsA hs
      exact ⟨L, ih.2 ⟨A', B, hA', hB, hL⟩, hs'⟩

/-- The connected sum of a list with a last entry `P`: it is a connected sum of a connected sum
of the entries before it and `P`.  So bracketing from the left gives the same sums as bracketing
from the right. -/
theorem isIteratedConnectedSum_concat
    {P K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {Ps : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)} :
    IsIteratedConnectedSum (Ps ++ [P]) K ↔
      ∃ K', IsIteratedConnectedSum Ps K' ∧ IsConnectedSum K' P K := by
  rw [isIteratedConnectedSum_append]
  constructor
  · rintro ⟨A, B, hA, hB, hs⟩
    exact ⟨A, hA, hs.congr (Link.IsotopicB.refl A) (isIteratedConnectedSum_singleton.1 hB)
      (Link.IsotopicB.refl K)⟩
  · rintro ⟨K', hK', hs⟩
    exact ⟨K', P, hK', Link.IsotopicB.refl P, hs⟩

/-- **The order is immaterial.**  A connected sum of the knots of a list is a connected sum of the
knots of every rearrangement of the list. -/
theorem IsIteratedConnectedSum.perm
    {Ps Qs : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsIteratedConnectedSum Ps K) (hp : Ps.Perm Qs) : IsIteratedConnectedSum Qs K := by
  induction hp generalizing K with
  | nil => exact h
  | cons P _ ih =>
    obtain ⟨K', hK', hs⟩ := isIteratedConnectedSum_cons.1 h
    exact isIteratedConnectedSum_cons.2 ⟨K', ih hK', hs⟩
  | swap P Q L =>
    obtain ⟨M, hM, hs⟩ := isIteratedConnectedSum_cons.1 h
    obtain ⟨N, hN, hs'⟩ := isIteratedConnectedSum_cons.1 hM
    obtain ⟨A, hA, hs''⟩ := IsConnectedSum.assoc_symm hs' hs
    obtain ⟨B, hB, hs'''⟩ := IsConnectedSum.assoc hA.comm hs''
    exact isIteratedConnectedSum_cons.2 ⟨B, isIteratedConnectedSum_cons.2 ⟨N, hN, hB⟩, hs'''⟩
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)

/-- Two rearrangements of a list of knots have the same connected sums. -/
theorem isIteratedConnectedSum_congr_perm
    {Ps Qs : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hp : Ps.Perm Qs) :
    IsIteratedConnectedSum Ps K ↔ IsIteratedConnectedSum Qs K :=
  ⟨fun h => h.perm hp, fun h => h.perm hp.symm⟩

end Knot

/-
The density of a diagram on the levels of a plane of feet, as a step function of the level.
-/
import Canon.Lemmas.Jacobi.Strands.Plane.Basic
import Canon.Lemmas.Jacobi.Strands.Sweep.Steps

/-!
# The density on the levels

On a plane of feet the configurations with given slopes form a line, which meets the zero set of an
affine function at one point.  The signed product of the densities times the oriented weight there
is the density of the crossing.  On the levels of the second parameter it is a step function of
the level: at each zero of a constraint it drops to zero and rises again, and the two halves
together are the jump of the end density.

## Main definitions

* `Jacobi.Strands.crossDensity`: the density at the crossing of a zero set.
* `Jacobi.Strands.levelTime`, `Jacobi.Strands.levelSize`: the jumps of the density of the levels.

## Main results

* `Jacobi.Strands.stepOn_signs`: functions of the signs of affine functions.
* `Jacobi.Strands.stepOn_crossDensity`
* `Jacobi.Strands.sum_levelSize`: the jumps are those of the end density.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Jacobi.Strands

section Signs

variable {C : Type*} [Fintype C] (F : (C → SignType) → ℝ) (a b : C → ℝ)

/-- The value after (`true`) or minus the value before (`false`) the time zero, shared among the
functions vanishing there. -/
def halfJump (a b : C → ℝ) (after : Bool) : ℝ :=
  (tightCount a b : ℝ)⁻¹ *
    if after then F (sideSigns a b 1) else -F (sideSigns a b (-1))

theorem halfJump_add : halfJump F a b true + halfJump F a b false =
    (tightCount a b : ℝ)⁻¹ * jump F a b := by
  simp [halfJump, jump, mul_add, sub_eq_add_neg]

/-- The value just after a time is the first value and the jumps up to it. -/
theorem apply_sideSigns_eq (t : ℝ) :
    F (sideSigns (atTime a b t) b 1) = F (farSigns a b (-1)) +
      ∑ c ∈ Finset.univ.filter (fun c => b c ≠ 0 ∧ -a c / b c ≤ t),
        (tightCount (atTime a b (-a c / b c)) b : ℝ)⁻¹ * jump F (atTime a b (-a c / b c)) b := by
  -- the functions vanishing later are frozen at the time `t`
  set late : C → Prop := fun c => b c ≠ 0 ∧ t < -a c / b c with hlate
  set a' : C → ℝ := fun c => if late c then atTime a b t c else a c with ha'
  set b' : C → ℝ := fun c => if late c then 0 else b c with hb'
  have hsign : ∀ τ ≤ t, ∀ c, late c →
      atTime a b τ c ≠ 0 ∧ SignType.sign (atTime a b τ c) = -SignType.sign (b c) := by
    intro τ hτ c hc
    have e : atTime a b τ c = b c * (τ - -a c / b c) := by
      simp only [atTime]
      field_simp [hc.1]
      ring
    have hneg : τ - -a c / b c < 0 := by linarith [hc.2]
    rw [e]
    exact ⟨mul_ne_zero hc.1 hneg.ne, by rw [sign_mul, sign_neg hneg, mul_neg, mul_one]⟩
  have hfilter : Finset.univ.filter (fun c => b' c ≠ 0) =
      Finset.univ.filter (fun c => b c ≠ 0 ∧ -a c / b c ≤ t) := by
    refine Finset.filter_congr fun c _ => ?_
    simp only [hb', hlate]
    split_ifs with h
    · simp [h.1, h.2.not_ge]
    · exact ⟨fun hb => ⟨hb, not_lt.1 fun hlt => h ⟨hb, hlt⟩⟩, fun h' => h'.1⟩
  have hside : ∀ τ ≤ t, ∀ s : SignType, sideSigns (atTime a' b' τ) b' s =
      sideSigns (atTime a b τ) b s := fun τ hτ s => by
    funext c
    by_cases h : late c
    · have e : atTime a' b' τ c = atTime a b t c := by simp [atTime, ha', hb', h]
      simp only [sideSigns, e, (hsign t le_rfl c h).1, (hsign τ hτ c h).1, if_false,
        (hsign t le_rfl c h).2, (hsign τ hτ c h).2]
    · simp only [sideSigns, atTime, ha', hb', h, if_false]
      congr
  have hcount : ∀ τ ≤ t, tightCount (atTime a' b' τ) b' = tightCount (atTime a b τ) b :=
    fun τ hτ => congrArg Finset.card (Finset.filter_congr fun c _ => by
      by_cases h : late c
      · simp [hb', h, (hsign τ hτ c h).1]
      · simp [atTime, ha', hb', h])
  have hplus : farSigns a' b' 1 = sideSigns (atTime a b t) b 1 := by
    funext c
    by_cases h : late c
    · simp [farSigns, sideSigns, ha', hb', h, (hsign t le_rfl c h).1]
    by_cases hb : b c = 0
    · by_cases hz : a c = 0 <;> simp [farSigns, sideSigns, atTime, ha', hb', h, hb, hz]
    have hle : -a c / b c ≤ t := not_lt.1 fun hlt => h ⟨hb, hlt⟩
    have e : atTime a b t c = b c * (t - -a c / b c) := by
      simp only [atTime]
      field_simp
      ring
    rcases eq_or_lt_of_le hle with hz | hz
    · have hz' : atTime a b t c = 0 := by rw [e, hz, sub_self, mul_zero]
      simp [farSigns, sideSigns, hb', h, hb, hz']
    · have hpos : 0 < t - -a c / b c := by linarith
      simp [farSigns, sideSigns, hb', h, hb, e, hpos.ne', sign_mul, sign_pos hpos]
  have hminus : farSigns a' b' (-1) = farSigns a b (-1) := by
    funext c
    by_cases h : late c
    · simp [farSigns, ha', hb', h, h.1, (hsign t le_rfl c h).2]
    · simp [farSigns, ha', hb', h]
  have key := sum_jump_eq F a' b'
  rw [hfilter, hplus, hminus] at key
  rw [eq_add_of_sub_eq' key.symm]
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨hb, hle⟩ := (Finset.mem_filter.1 hc).2
  have hnot : ¬late c := fun h => h.2.not_ge hle
  have e : -a' c / b' c = -a c / b c := by simp [ha', hb', hnot]
  rw [smul_eq_mul, e, hcount _ hle]
  simp only [jump, hside _ hle]

/-- The time and the size of the halves of the jumps of a function of signs of affine functions. -/
theorem stepOn_signs (hF : ∀ σ, (∃ c, σ c = 0) → F σ = 0) :
    Sweep.StepOn
      {t | ∀ k : C × Bool, (if b k.1 = 0 then 0 else
        halfJump F (atTime a b (-a k.1 / b k.1)) b k.2) ≠ 0 → -a k.1 / b k.1 ≠ t}
      (fun t => F fun c => SignType.sign (atTime a b t c)) Finset.univ
      (fun k : C × Bool => -a k.1 / b k.1)
      (fun k : C × Bool => if b k.1 = 0 then 0 else
        halfJump F (atTime a b (-a k.1 / b k.1)) b k.2) := by
  refine ⟨F (farSigns a b (-1)), fun t ht => ?_⟩
  have hsum : Sweep.stepSum Finset.univ (fun k : C × Bool => -a k.1 / b k.1)
      (fun k : C × Bool => if b k.1 = 0 then 0 else
        halfJump F (atTime a b (-a k.1 / b k.1)) b k.2) t =
      ∑ c ∈ Finset.univ.filter (fun c => b c ≠ 0 ∧ -a c / b c ≤ t),
        (tightCount (atTime a b (-a c / b c)) b : ℝ)⁻¹ * jump F (atTime a b (-a c / b c)) b := by
    rw [Sweep.stepSum, Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hb : b c = 0
    · simp [hb]
    by_cases hle : -a c / b c ≤ t
    · simp [hb, hle, ← halfJump_add]
    · simp [hb, hle]
  rw [hsum, ← apply_sideSigns_eq]
  by_cases hz : ∃ c, b c ≠ 0 ∧ atTime a b t c = 0
  · obtain ⟨c, hb, hc⟩ := hz
    have hzc := (atTime_eq_zero_iff a b hb).1 hc
    have h := ht (c, true)
    simp only [ne_eq, if_neg hb] at h
    have hhalf : halfJump F (atTime a b t) b true = 0 := by
      rw [hzc]
      exact by_contra fun hne => h hne hzc.symm
    have hpos : (tightCount (atTime a b t) b : ℝ) ≠ 0 := Nat.cast_ne_zero.2
      (Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc, hb⟩⟩).ne'
    simp only [halfJump, if_true, mul_eq_zero, inv_eq_zero, hpos, false_or] at hhalf
    change F (fun c => SignType.sign (atTime a b t c)) = F (sideSigns (atTime a b t) b 1)
    rw [hhalf, hF _ ⟨c, by simp [hc]⟩]
  · push Not at hz
    refine congrArg F (funext fun c => ?_)
    rw [sideSigns]
    split_ifs with hc
    · by_cases hb : b c = 0
      · simp [hb, hc]
      · exact absurd hc (hz c hb)
    · rfl

omit [Fintype C] in
/-- A rescaling of the rates changes the sides by its sign. -/
theorem sideSigns_div {r : ℝ} (s : SignType) :
    sideSigns a (fun c => b c / r) s = sideSigns a b (s * SignType.sign r) := by
  have hr : SignType.sign r⁻¹ = SignType.sign r := by
    rcases lt_trichotomy r 0 with h | rfl | h
    · rw [sign_neg h, sign_neg (inv_lt_zero.2 h)]
    · simp
    · rw [sign_pos h, sign_pos (inv_pos.2 h)]
  funext c
  simp only [sideSigns]
  split_ifs
  · rw [div_eq_mul_inv, sign_mul, hr, mul_assoc, mul_comm (SignType.sign (b c))]
  · rfl

omit [Fintype C] in
/-- A rescaling of the rates changes the jump by its sign. -/
theorem jump_div {r : ℝ} (hr : r ≠ 0) :
    jump F a (fun c => b c / r) = Real.sign r * jump F a b := by
  rcases lt_or_gt_of_ne hr with h | h
  · simp [jump, sideSigns_div, sign_neg h, Real.sign_of_neg h]
  · simp [jump, sideSigns_div, sign_pos h, Real.sign_of_pos h]

theorem tightCount_div {r : ℝ} (hr : r ≠ 0) :
    tightCount a (fun c => b c / r) = tightCount a b := by
  simp [tightCount, hr]

end Signs

variable {t s n : ℕ} (p v w : Feet n) (col : Fin s → Fin n) (D : Diagram (Fin t) (Fin s))
  (T : Finset (HalfEdge (Fin t) (Fin s))) (Φ : (LegPair col → SignType) → ℝ)

/-- The second parameter less a level. -/
def levelMap (τ : ℝ) : PlaneCoord t s →ᵃ[ℝ] ℝ :=
  planeCoordinate (Sum.inr 1) - AffineMap.const ℝ (PlaneCoord t s) τ

theorem levelMap_apply (τ : ℝ) (x : PlaneCoord t s) : levelMap τ x = x (Sum.inr 1) - τ := rfl

/-- The rate of the second parameter. -/
def levelRate (u : HalfEdge (Fin t) (Fin s) → ℝ) : ℝ :=
  (planeSystem p v w col D T).direction u (Sum.inr 1)

theorem linear_levelMap (τ : ℝ) (y : PlaneCoord t s) : (levelMap τ).linear y = y (Sum.inr 1) := by
  simp [levelMap, planeCoordinate]

theorem levelRate_eq_det (τ : ℝ) (u : HalfEdge (Fin t) (Fin s) → ℝ) :
    levelRate p v w col D T u =
      ((planeSystem p v w col D T).borderedMatrix (levelMap τ) u).det := by
  rw [← LineSystem.linear_direction, linear_levelMap, levelRate]

/-- The signed product of the densities times the oriented weight where `γ` vanishes. -/
def crossDensity (γ : PlaneCoord t s →ᵃ[ℝ] ℝ) (u : HalfEdge (Fin t) (Fin s) → ℝ) : ℝ :=
  -(slopeProduct D T u * Real.sign ((planeSystem p v w col D T).borderedMatrix γ u).det *
    orientedWeight col T Φ fun c =>
      SignType.sign (planeConstraint p v w col D c ((planeSystem p v w col D T).crossing γ u)))

/-- The level of the zero of a constraint. -/
def levelTime (u : HalfEdge (Fin t) (Fin s) → ℝ) (k : Constraint t col × Bool) : ℝ :=
  (planeSystem p v w col D T).crossing (planeConstraint p v w col D k.1) u (Sum.inr 1)

/-- The size of a half of the jump of the density of the levels at the zero of a constraint. -/
def levelSize (u : HalfEdge (Fin t) (Fin s) → ℝ) (k : Constraint t col × Bool) : ℝ :=
  if constraintRate p v w col D T u k.1 = 0 then 0 else
    -(slopeProduct D T u * Real.sign (levelRate p v w col D T u)) *
      halfJump (orientedWeight col T Φ) (crossingValue p v w col D T k.1 u)
        (fun c => constraintRate p v w col D T u c / levelRate p v w col D T u) k.2

section Affine

variable {p v w col D T} {u : HalfEdge (Fin t) (Fin s) → ℝ}
  (hr : levelRate p v w col D T u ≠ 0)
include hr

theorem det_levelMap_ne_zero (τ : ℝ) :
    ((planeSystem p v w col D T).borderedMatrix (levelMap τ) u).det ≠ 0 :=
  levelRate_eq_det p v w col D T τ u ▸ hr

/-- **The crossing of a level moves affinely with the level.** -/
theorem crossing_levelMap (τ : ℝ) :
    (planeSystem p v w col D T).crossing (levelMap τ) u =
      (planeSystem p v w col D T).crossing (levelMap 0) u +
        (τ / levelRate p v w col D T u) • (planeSystem p v w col D T).direction u := by
  obtain ⟨hx, hτ⟩ := LineSystem.onLine_crossing (det_levelMap_ne_zero hr τ)
  have e := LineSystem.eq_crossing_add (det_levelMap_ne_zero hr 0) hx
  rw [levelMap_apply, sub_eq_zero] at hτ
  rw [levelMap_apply, hτ, sub_zero, ← levelRate_eq_det] at e
  exact e

/-- The constraints along the levels. -/
theorem planeConstraint_crossing_levelMap (τ : ℝ) (c : Constraint t col) :
    planeConstraint p v w col D c ((planeSystem p v w col D T).crossing (levelMap τ) u) =
      atTime (fun c => planeConstraint p v w col D c
        ((planeSystem p v w col D T).crossing (levelMap 0) u))
        (fun c => constraintRate p v w col D T u c / levelRate p v w col D T u) τ c := by
  rw [crossing_levelMap hr, SlopeSystem.affine_add_smul, atTime, constraintRate]
  ring

/-- A crossing of a constraint is the crossing of its level. -/
theorem crossing_eq_crossing_levelMap {c : PlaneCoord t s →ᵃ[ℝ] ℝ}
    (hc : ((planeSystem p v w col D T).borderedMatrix c u).det ≠ 0) :
    (planeSystem p v w col D T).crossing (levelMap
      ((planeSystem p v w col D T).crossing c u (Sum.inr 1))) u =
      (planeSystem p v w col D T).crossing c u :=
  (LineSystem.eq_crossing (det_levelMap_ne_zero hr _) (LineSystem.onLine_crossing hc).1
    (by rw [levelMap_apply, sub_self])).symm

/-- The time of a constraint as a zero of an affine function of the level. -/
theorem levelTime_eq {k : Constraint t col × Bool}
    (hk : constraintRate p v w col D T u k.1 ≠ 0) :
    levelTime p v w col D T u k =
      -planeConstraint p v w col D k.1 ((planeSystem p v w col D T).crossing (levelMap 0) u) /
        (constraintRate p v w col D T u k.1 / levelRate p v w col D T u) := by
  have hdet : ((planeSystem p v w col D T).borderedMatrix
      (planeConstraint p v w col D k.1) u).det ≠ 0 := by
    rwa [← LineSystem.linear_direction]
  refine (atTime_eq_zero_iff
    (fun c => planeConstraint p v w col D c
      ((planeSystem p v w col D T).crossing (levelMap 0) u))
    (fun c => constraintRate p v w col D T u c / levelRate p v w col D T u) (c := k.1)
    (div_ne_zero hk hr)).1 ?_
  rw [← planeConstraint_crossing_levelMap hr, levelTime, crossing_eq_crossing_levelMap hr hdet]
  exact (LineSystem.onLine_crossing hdet).2

end Affine

/-- **The density of the levels is a step function of the level.** -/
theorem stepOn_crossDensity (u : HalfEdge (Fin t) (Fin s) → ℝ) :
    Sweep.StepOn
      {τ | ∀ k, levelSize p v w col D T Φ u k ≠ 0 → levelTime p v w col D T u k ≠ τ}
      (fun τ => crossDensity p v w col D T Φ (levelMap τ) u) Finset.univ
      (levelTime p v w col D T u) (levelSize p v w col D T Φ u) := by
  by_cases hr : levelRate p v w col D T u = 0
  · refine ⟨0, fun τ _ => ?_⟩
    simp [crossDensity, ← levelRate_eq_det, hr, Sweep.stepSum, levelSize]
  set κ := -(slopeProduct D T u * Real.sign (levelRate p v w col D T u))
  set a := fun c => planeConstraint p v w col D c
    ((planeSystem p v w col D T).crossing (levelMap 0) u)
  set b := fun c => constraintRate p v w col D T u c / levelRate p v w col D T u
  have hb : ∀ c, b c = 0 ↔ constraintRate p v w col D T u c = 0 := fun c => by simp [b, hr]
  have hsize : ∀ k, levelSize p v w col D T Φ u k = κ * (if b k.1 = 0 then 0 else
      halfJump (orientedWeight col T Φ) (atTime a b (-a k.1 / b k.1)) b k.2) := fun k => by
    by_cases hk : constraintRate p v w col D T u k.1 = 0
    · simp [levelSize, hk, (hb k.1).2 hk]
    rw [levelSize, if_neg hk, if_neg (mt (hb k.1).1 hk), ← levelTime_eq hr hk]
    have e : atTime a b (levelTime p v w col D T u k) = crossingValue p v w col D T k.1 u := by
      funext c
      rw [← planeConstraint_crossing_levelMap hr, levelTime, crossing_eq_crossing_levelMap hr]
      · rfl
      · rwa [← LineSystem.linear_direction]
    rw [e]
  have hκ : κ ≠ 0 ∨ κ = 0 := em' _
  obtain ⟨d, hd⟩ := stepOn_signs (orientedWeight col T Φ) a b fun σ hσ => if_pos hσ
  refine ⟨κ * d, fun τ hτ => ?_⟩
  have hval : crossDensity p v w col D T Φ (levelMap τ) u =
      κ * orientedWeight col T Φ fun c => SignType.sign (atTime a b τ c) := by
    have e : (fun c => SignType.sign (atTime a b τ c)) = fun c => SignType.sign
        (planeConstraint p v w col D c ((planeSystem p v w col D T).crossing (levelMap τ) u)) :=
      funext fun c => congrArg _ (planeConstraint_crossing_levelMap hr τ c).symm
    rw [e, crossDensity, ← levelRate_eq_det, neg_mul]
  have hsum : Sweep.stepSum Finset.univ (levelTime p v w col D T u)
      (levelSize p v w col D T Φ u) τ =
      κ * Sweep.stepSum Finset.univ (fun k : Constraint t col × Bool => -a k.1 / b k.1)
        (fun k => if b k.1 = 0 then 0 else
          halfJump (orientedWeight col T Φ) (atTime a b (-a k.1 / b k.1)) b k.2) τ := by
    rw [Sweep.stepSum, Sweep.stepSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsize k]
    by_cases hk : b k.1 = 0
    · simp [hk]
    · rw [levelTime_eq hr (mt (hb k.1).2 hk)]
      simp only [hk, if_false, mul_ite, mul_zero, a, b]
  change crossDensity p v w col D T Φ (levelMap τ) u = _
  rw [hval, hsum, ← mul_add]
  rcases hκ with hκ | hκ
  · refine congrArg (κ * ·) (hd τ fun k hk => ?_)
    have hk' : b k.1 ≠ 0 := fun e => hk (if_pos e)
    have := hτ k (by rw [hsize k]; exact mul_ne_zero hκ hk)
    rwa [levelTime_eq hr (mt (hb k.1).2 hk')] at this
  · simp [hκ]

/-- **The jumps of the density of the levels are those of the end density.** -/
theorem sum_levelSize (ψ : ℝ × ℝ → ℝ) {u : HalfEdge (Fin t) (Fin s) → ℝ}
    (hr : levelRate p v w col D T u ≠ 0) :
    ∑ k, levelSize p v w col D T Φ u k *
        ψ ((planeSystem p v w col D T).crossing (planeConstraint p v w col D k.1) u (Sum.inr 0),
          levelTime p v w col D T u k) =
      -endDensity p v w col D T Φ (fun x => ψ (x (Sum.inr 0), x (Sum.inr 1))) u := by
  rw [Fintype.sum_prod_type, endDensity, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : constraintRate p v w col D T u c = 0
  · simp [levelSize, endTerm, hc]
  simp only [Fintype.sum_bool, levelSize, levelTime, hc, if_false, endTerm, ← add_mul, ← mul_add,
    halfJump_add, jump_div _ _ _ hr, tightCount_div _ _ hr]
  have : Real.sign (levelRate p v w col D T u) * Real.sign (levelRate p v w col D T u) = 1 := by
    rcases lt_or_gt_of_ne hr with h | h
    · simp [Real.sign_of_neg h]
    · simp [Real.sign_of_pos h]
  linear_combination -slopeProduct D T u *
    (tightCount (crossingValue p v w col D T c u) (constraintRate p v w col D T u) : ℝ)⁻¹ *
    jump (orientedWeight col T Φ) (crossingValue p v w col D T c u)
      (constraintRate p v w col D T u) *
    ψ ((planeSystem p v w col D T).crossing (planeConstraint p v w col D c) u (Sum.inr 0),
      (planeSystem p v w col D T).crossing (planeConstraint p v w col D c) u (Sum.inr 1)) * this

end Jacobi.Strands

end

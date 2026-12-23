/-
The crossing value under whole turns of the angles.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.CrossingValue

/-!
# Whole turns of the angles

Whole turns of the angles at a tuple add combinations of the circles to the two positions.  The
crossing value then falls by a quadratic expression in the combinations `A`, `B`: the value of the
winding form of each system at its combination, their difference, and the pairings with the
difference `l` of the positions and with one another.

## Main definitions

* `FloerTheory.AbsoluteGrading.circleChain`: a combination of the circles.
* `FloerTheory.AbsoluteGrading.circleForm`: twice the pairing with the tether plus a quarter of the
  turns of the field round the circles.

## Main results

* `FloerTheory.AbsoluteGrading.crossingValue_add_turns`: the change.
-/

noncomputable section

open Set FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField FloerAnalysis.Increment
  HeegaardFloer HeegaardFloer.CurveFamily SymmetricProductSpace
open scoped Manifold ContDiff Topology Real

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} {d : ℕ}

/-- The full circles of the system from the base points, with the multiplicities `m`. -/
def circleChain (τ : Tether S d) (g : Fin d → Circle → S) (m : Fin d → ℤ) : Chain S :=
  ∑ k, Finsupp.single (arc (g k) (τ.base k) (τ.base k + 2 * π)) (m k : ℚ)

/-- Circles have no boundary. -/
theorem chainBoundary_circleChain (f : S → ℚ) (τ : Tether S d) (g : Fin d → Circle → S)
    (m : Fin d → ℤ) : chainBoundary f (circleChain τ g m) = 0 := by
  simp [circleChain, chainBoundary_single, arc_zero, arc_one, Circle.exp_add, Circle.exp_two_pi]

variable [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The turns of the ratio of the field to the section round the circle `k`. -/
def circleTurns (I : IndexData S) (τ : Tether S d) (g : Fin d → Circle → S) (k : Fin d) : ℤ :=
  round (increment (fieldRatio I.field I.sect (g k)) (τ.base k) (τ.base k + 2 * π) /
    (2 * π * Complex.I)).re

variable [RiemannSurface S] [Nonempty S] {I : IndexData S} {W : Set S} {z : S}
  {g g' : Fin d → Circle → S} {τ τ' : Tether S d} {θ θ' : Fin d → ℝ} {m n : Fin d → ℤ}

/-- Twice the pairing of the tether with the combination of the circles, plus a quarter of the
turns round them. -/
def circleForm (I : IndexData S) (τ : Tether S d) (g : Fin d → Circle → S) (m : Fin d → ℤ) : ℚ :=
  2 * pairing I.push I.time τ.chain (circleChain τ g m) +
    ((∑ k, m k * circleTurns I τ g k : ℤ) : ℚ) / 4

omit [RiemannSurface S] [Nonempty S] in
/-- The circles are pushed apart from their ends. -/
theorem isPushable_circleChain (hg : IsSystemData I W z g)
    (hτ : IsTether I.push I.time W g z τ) (m : Fin d → ℤ) :
    IsPushable I.push I.time W (circleChain τ g m) :=
  IsPushable.sum _ fun k _ => isPushable_single (isPushablePath_arc (hg.family.continuous k)
    (fun t t' ht ht' hts h0 p hp q hq =>
      hg.points t t' ht ht' hts h0 p hp q (mem_iUnion.2 ⟨k, hq⟩))
    (hτ.base_mem k) (by
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
      exact hτ.base_mem k)) _

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Whole turns keep a point among the points of `W`. -/
theorem turned_mem (hθ : ∀ k, g k (Circle.exp (θ k)) ∈ W) (m : Fin d → ℤ) (k : Fin d) :
    g k (Circle.exp (θ k + m k * (2 * π))) ∈ W := by
  rw [Circle.exp_eq_exp.2 ⟨m k, rfl⟩]
  exact hθ k

/-- A turned position pairs as the position plus the circles. -/
theorem pairing_turned_position (hI : IsIndexData I W z) (hg : IsSystemData I W z g)
    (hτ : IsTether I.push I.time W g z τ) (hθ : ∀ k, g k (Circle.exp (θ k)) ∈ W) (m : Fin d → ℤ)
    {Q : Chain S} (hQ : IsPushable I.push I.time W Q) :
    pairing I.push I.time (position τ g fun k => θ k + m k * (2 * π)) Q =
      pairing I.push I.time (position τ g θ + circleChain τ g m) Q := by
  rw [pairing_position_add_turns hI.push hI.ne_zero hg.family.continuous hg.points hτ hθ m hQ]
  simp only [circleChain, map_add, map_sum, LinearMap.add_apply, LinearMap.coe_sum,
    Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finsupp.smul_single_one _ (m k : ℚ), map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- The circles of a system pair to zero with its arcs. -/
theorem pairing_circleChain_arcs (hI : IsIndexData I W z) (hg : IsSystemData I W z g)
    (p q : Fin d → ℝ) : pairing I.push I.time (circleChain τ g m) (arcs g p q) = 0 := by
  simp only [circleChain, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [arcs, map_sum, pairing_single_single]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hz : ∀ t : ℝ, t ≠ 0 → |t| ≤ |I.time| →
      crossCount (I.push t) (arc (g k) (τ.base k) (τ.base k + 2 * π))
        (arc (g l) (p l) (q l)) = 0 := by
    intro t ht hts
    have hc : ∀ (e : Circle → S) (x y : ℝ), Continuous e → Continuous (arc e x y) :=
      fun e x y he => he.comp (Circle.exp.continuous.comp (by fun_prop))
    rw [crossCount, pairIncrement_eq_zero (hc _ _ _ (hg.family.continuous k))
      ((continuous_push hI.push t).comp (hc _ _ _ (hg.family.continuous l))) fun x _ =>
        hg.self.ne hI.push.apply_zero ht hts
          (mem_iUnion.2 ⟨k, range_arc_subset _ _ _ (mem_range_self _)⟩)
          (mem_iUnion.2 ⟨l, range_arc_subset _ _ _ (mem_range_self _)⟩)]
    simp
  simp [pairWeight, hz _ hI.ne_zero le_rfl, hz _ (neg_ne_zero.2 hI.ne_zero) (abs_neg _).le]

omit [Nonempty S] in
/-- The turns of the field between turned angles. -/
theorem fieldTurns_add_turns (hI : IsIndexData I W z) (hg : IsSystemData I W z g)
    (hg' : IsSystemData I W z g')
    (hm : mk (fun k => g k (Circle.exp (θ k))) = mk fun k => g' k (Circle.exp (θ' k)))
    (m n : Fin d → ℤ) :
    fieldTurns I.field I.sect g g' τ.base τ'.base (fun k => θ k + m k * (2 * π))
        (fun k => θ' k + n k * (2 * π)) =
      fieldTurns I.field I.sect g g' τ.base τ'.base θ θ' + ∑ k, n k * circleTurns I τ' g' k -
        ∑ k, m k * circleTurns I τ g k := by
  have hturn : ∀ {g : Fin d → Circle → S} {τ : Tether S d}, IsSystemData I W z g → ∀ k,
      (circleTurns I τ g k : ℂ) * (2 * π * Complex.I) =
        increment (fieldRatio I.field I.sect (g k)) (τ.base k) (τ.base k + 2 * π) := by
    intro g τ hg k
    have hc := continuous_fieldRatio hI.field hI.sect (hg.family.continuous k) (hg.sect_ne_zero k)
    have h0 : ∀ t, fieldRatio I.field I.sect (g k) t ≠ 0 := fun t =>
      div_ne_zero (pow_ne_zero _ (hg.field_ne_zero k _)) (hg.sect_ne_zero k _)
    obtain ⟨l, hl⟩ := Complex.exp_eq_one_iff.1
      (show Complex.exp (increment (fieldRatio I.field I.sect (g k)) (τ.base k)
          (τ.base k + 2 * π)) = 1 by
        rw [exp_increment hc.continuousOn fun t _ => h0 t,
          show fieldRatio I.field I.sect (g k) (τ.base k + 2 * π) =
            fieldRatio I.field I.sect (g k) (τ.base k) by
              simp only [fieldRatio, Circle.exp_add, Circle.exp_two_pi, mul_one],
          div_self (h0 _)])
    rw [circleTurns, hl, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero, Complex.intCast_re,
      round_intCast]
  have hm' : mk (fun k => g k (Circle.exp (θ k + m k * (2 * π)))) =
      mk fun k => g' k (Circle.exp (θ' k + n k * (2 * π))) := by
    simpa only [fun k => Circle.exp_eq_exp.2 (⟨m k, rfl⟩ :
        ∃ l : ℤ, θ k + m k * (2 * π) = θ k + l * (2 * π)),
      fun k => Circle.exp_eq_exp.2 (⟨n k, rfl⟩ :
        ∃ l : ℤ, θ' k + n k * (2 * π) = θ' k + l * (2 * π))] using hm
  have e₁ := fieldTurns_mul (base := τ.base) (base' := τ'.base) hg.family hg'.family hI.field
    hI.sect hg.field_ne_zero hg.sect_ne_zero hg'.field_ne_zero hg'.sect_ne_zero hm
  have e₂ := fieldTurns_mul (base := τ.base) (base' := τ'.base) hg.family hg'.family hI.field
    hI.sect hg.field_ne_zero hg.sect_ne_zero hg'.field_ne_zero hg'.sect_ne_zero hm'
  rw [fieldLog_add_turns hg.family hI.field hI.sect hg.field_ne_zero hg.sect_ne_zero,
    fieldLog_add_turns hg'.family hI.field hI.sect hg'.field_ne_zero hg'.sect_ne_zero] at e₂
  have hsum : ∀ {g : Fin d → Circle → S} {τ : Tether S d}, IsSystemData I W z g →
      ∀ m : Fin d → ℤ,
        ∑ k, (m k : ℂ) * increment (fieldRatio I.field I.sect (g k)) (τ.base k)
            (τ.base k + 2 * π) =
          ((∑ k, m k * circleTurns I τ g k : ℤ) : ℂ) * (2 * π * Complex.I) := by
    intro g τ hg m
    rw [Int.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [← hturn hg k]; push_cast; ring
  rw [hsum hg, hsum hg'] at e₂
  refine Int.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  rw [Int.cast_sub, Int.cast_add]
  linear_combination e₂ - e₁

/-- **The crossing value under whole turns**: it falls by the difference of the forms of the
circles plus their pairings with the difference of the positions, less that of one with the
other. -/
theorem crossingValue_add_turns (hI : IsIndexData I W z) (hg : IsSystemData I W z g)
    (hg' : IsSystemData I W z g') (hτ : IsTether I.push I.time W g z τ)
    (hτ' : IsTether I.push I.time W g' z τ') (hθ : ∀ k, g k (Circle.exp (θ k)) ∈ W)
    (hθ' : ∀ k, g' k (Circle.exp (θ' k)) ∈ W)
    (hm : mk (fun k => g k (Circle.exp (θ k))) = mk fun k => g' k (Circle.exp (θ' k)))
    (m n : Fin d → ℤ) :
    crossingValue I τ τ' g g' (fun k => θ k + m k * (2 * π))
        (fun k => θ' k + n k * (2 * π)) =
      crossingValue I τ τ' g g' θ θ' -
        (circleForm I τ g m - circleForm I τ' g' n +
          pairing I.push I.time (circleChain τ g m) (position τ g θ - position τ' g' θ') -
          pairing I.push I.time (position τ g θ - position τ' g' θ') (circleChain τ' g' n) -
          pairing I.push I.time (circleChain τ g m) (circleChain τ' g' n)) := by
  have hs := hI.ne_zero
  have hA := isPushable_circleChain hg hτ m
  have hB := isPushable_circleChain hg' hτ' n
  have P := hτ.isPushable_position hg.family.continuous hg.points hθ
  have P' := hτ'.isPushable_position hg'.family.continuous hg'.points hθ'
  have Pm := hτ.isPushable_position hg.family.continuous hg.points (turned_mem hθ m)
  have Pn := hτ'.isPushable_position hg'.family.continuous hg'.points (turned_mem hθ' n)
  have main : pairing I.push I.time (position τ g fun k => θ k + m k * (2 * π))
      (position τ' g' fun k => θ' k + n k * (2 * π)) =
      pairing I.push I.time (position τ g θ + circleChain τ g m)
        (position τ' g' θ' + circleChain τ' g' n) := by
    rw [pairing_turned_position hI hg hτ hθ m Pn, pairing_swap hI.push hs (P.add hA) Pn,
      pairing_turned_position hI hg' hτ' hθ' n (P.add hA),
      pairing_swap hI.push hs (P'.add hB) (P.add hA), neg_neg]
  have shift : ∀ {g : Fin d → Circle → S} {τ : Tether S d} {θ : Fin d → ℝ} (m : Fin d → ℤ),
      IsSystemData I W z g → IsTether I.push I.time W g z τ →
      (∀ k, g k (Circle.exp (θ k)) ∈ W) →
      tetherShift I.push I.time τ g (fun k => θ k + m k * (2 * π)) =
        tetherShift I.push I.time τ g θ + pairing I.push I.time τ.chain (circleChain τ g m) := by
    intro g τ θ m hg hτ hθ
    have hA := isPushable_circleChain hg hτ m
    have h := pairing_turned_position hI hg hτ hθ m hτ.pushable
    simp only [position, map_add, LinearMap.add_apply] at h
    rw [tetherShift, tetherShift,
      pairing_swap hI.push hs hτ.pushable
        (isPushable_arcs hg.family.continuous hg.points hτ.base_mem (turned_mem hθ m)),
      pairing_swap hI.push hs hτ.pushable
        (isPushable_arcs hg.family.continuous hg.points hτ.base_mem hθ),
      pairing_swap hI.push hs hτ.pushable hA]
    linarith
  have hturn : ∑ k, Index.turnTerm g g' I.field (g k (Circle.exp (θ k + m k * (2 * π)))) =
      ∑ k, Index.turnTerm g g' I.field (g k (Circle.exp (θ k))) :=
    Finset.sum_congr rfl fun k _ => by rw [Circle.exp_eq_exp.2 ⟨m k, rfl⟩]
  have z₁ := pairing_circleChain_arcs (τ := τ) (m := m) hI hg τ.base θ
  have z₂ := pairing_circleChain_arcs (τ := τ') (m := n) hI hg' τ'.base θ'
  have w₁ := pairing_swap hI.push hs hA hτ.pushable
  have w₂ := pairing_swap hI.push hs hB hτ'.pushable
  have w₃ := pairing_swap hI.push hs hB
    (isPushable_arcs hg'.family.continuous hg'.points hτ'.base_mem hθ')
  simp only [crossingValue, interiorValue, circleForm, main, shift m hg hτ hθ,
    shift n hg' hτ' hθ', fieldTurns_add_turns (τ := τ) (τ' := τ') hI hg hg' hm m n, hturn]
  simp only [position, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  push_cast
  linarith

end FloerTheory.AbsoluteGrading

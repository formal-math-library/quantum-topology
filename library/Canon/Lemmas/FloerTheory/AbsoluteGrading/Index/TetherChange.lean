/-
The change of the crossing value when the tether of one system changes.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.CrossingValue

/-!
# A change of tether of a system

Two tethers of one system differ by a cycle: the new chain, followed by the arcs to the old base
points, less the old chain.  The crossing value then changes by a number of the two tethers alone
plus the pairing of the difference of the positions with the cycle.  The number composes as the
cycles do.

## Main definitions

* `FloerTheory.AbsoluteGrading.tetherCycle`: the cycle.
* `FloerTheory.AbsoluteGrading.baseTurns`: the turns between the logarithms of the field at the two
  sets of base angles.
* `FloerTheory.AbsoluteGrading.changeNumber`: the number.

## Main results

* `FloerTheory.AbsoluteGrading.crossingValue_change_left`,
  `FloerTheory.AbsoluteGrading.crossingValue_change_right`: the change of the crossing value.
* `FloerTheory.AbsoluteGrading.changeNumber_trans`: two changes.
-/

noncomputable section

open Set FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField FloerAnalysis.Increment
  HeegaardFloer HeegaardFloer.CurveFamily SymmetricProductSpace
open scoped Manifold ContDiff Topology Real

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} {d : ℕ}

/-- The new chain, followed by the arcs to the old base points, less the old chain. -/
def tetherCycle (g : Fin d → Circle → S) (τ τ₁ : Tether S d) : Chain S :=
  τ₁.chain + arcs g τ₁.base τ.base - τ.chain

variable [TopologicalSpace S]

/-- The cycle of two tethers has no boundary. -/
theorem chainBoundary_tetherCycle {Φ : ℝ → S → S} {s : ℝ} {W : Set S} {g : Fin d → Circle → S}
    {z : S} {τ τ₁ : Tether S d} (hτ : IsTether Φ s W g z τ) (hτ₁ : IsTether Φ s W g z τ₁)
    (f : S → ℚ) : chainBoundary f (tetherCycle g τ τ₁) = 0 := by
  rw [tetherCycle, map_sub, map_add, hτ.boundary, hτ₁.boundary, chainBoundary_arcs]
  exact sub_eq_zero.2 (sub_add_sub_cancel' _ _ _)

variable [ChartedSpace ℂ S] {I : IndexData S} {W : Set S} {z : S} {g g' : Fin d → Circle → S}
  {τ τ₁ τ₂ τ' : Tether S d} {θ θ' : Fin d → ℝ}

/-- The cycle of two tethers is pushed apart from its ends. -/
theorem isPushable_tetherCycle (hg : IsSystemData I W z g)
    (hτ : IsTether I.push I.time W g z τ) (hτ₁ : IsTether I.push I.time W g z τ₁) :
    IsPushable I.push I.time W (tetherCycle g τ τ₁) :=
  (hτ₁.pushable.add (isPushable_arcs hg.family.continuous hg.points hτ₁.base_mem
    hτ.base_mem)).sub hτ.pushable

/-- The whole turns by which the logarithm of the field from the new base angles exceeds that
from the old ones. -/
def baseTurns (I : IndexData S) (g : Fin d → Circle → S) (τ τ₁ : Tether S d) : ℤ :=
  round ((fieldLog I.field I.sect g τ₁.base τ.base - fieldLog I.field I.sect g τ.base τ.base) /
    (2 * π * Complex.I)).re

variable [RiemannSurface S]

/-- The turns are the difference of the logarithms at all angles. -/
theorem baseTurns_mul (hI : IsIndexData I W z) (hg : IsSystemData I W z g) (τ τ₁ : Tether S d)
    (θ : Fin d → ℝ) : (baseTurns I g τ τ₁ : ℂ) * (2 * π * Complex.I) =
      fieldLog I.field I.sect g τ₁.base θ - fieldLog I.field I.sect g τ.base θ := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1
    (show Complex.exp (fieldLog I.field I.sect g τ₁.base τ.base -
        fieldLog I.field I.sect g τ.base τ.base) = 1 by
      rw [Complex.exp_sub, exp_fieldLog hg.family hI.field hI.sect hg.field_ne_zero
          hg.sect_ne_zero, exp_fieldLog hg.family hI.field hI.sect hg.field_ne_zero
          hg.sect_ne_zero, div_self (Finset.prod_ne_zero_iff.2 fun k _ =>
            div_ne_zero (pow_ne_zero _ (hg.field_ne_zero _ _)) (hg.sect_ne_zero _ _))])
  have e : (baseTurns I g τ τ₁ : ℂ) * (2 * π * Complex.I) =
      fieldLog I.field I.sect g τ₁.base τ.base - fieldLog I.field I.sect g τ.base τ.base := by
    rw [baseTurns, hm, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero, Complex.intCast_re,
      round_intCast]
  have h := fieldLog_sub (base := τ.base) (θ := τ.base) (θ' := θ) hg.family hI.field hI.sect
    hg.field_ne_zero hg.sect_ne_zero
  have h₁ := fieldLog_sub (base := τ₁.base) (θ := τ.base) (θ' := θ) hg.family hI.field hI.sect
    hg.field_ne_zero hg.sect_ne_zero
  linear_combination e + h - h₁

/-- The turns of two changes add. -/
theorem baseTurns_trans (hI : IsIndexData I W z) (hg : IsSystemData I W z g)
    (τ τ₁ τ₂ : Tether S d) :
    baseTurns I g τ τ₂ = baseTurns I g τ τ₁ + baseTurns I g τ₁ τ₂ := by
  refine Int.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  rw [Int.cast_add, add_mul, baseTurns_mul hI hg τ τ₂ τ.base, baseTurns_mul hI hg τ τ₁ τ.base,
    baseTurns_mul hI hg τ₁ τ₂ τ.base]
  ring

variable [Nonempty S]

/-- The change of the crossing value of the system, less the pairing with the cycle. -/
def changeNumber (I : IndexData S) (g : Fin d → Circle → S) (τ τ₁ : Tether S d) : ℚ :=
  pairing I.push I.time (tetherCycle g τ τ₁) τ.chain -
    tetherShift I.push I.time τ₁ g τ.base - (baseTurns I g τ τ₁ : ℚ) / 4

/-- **The change of the crossing value** when the tether of the first system changes. -/
theorem crossingValue_change_left (hI : IsIndexData I W z) (hg : IsSystemData I W z g)
    (hg' : IsSystemData I W z g') (hτ : IsTether I.push I.time W g z τ)
    (hτ₁ : IsTether I.push I.time W g z τ₁) (hτ' : IsTether I.push I.time W g' z τ')
    (hθ : ∀ k, g k (Circle.exp (θ k)) ∈ W) (hθ' : ∀ k, g' k (Circle.exp (θ' k)) ∈ W)
    (hm : mk (fun k => g k (Circle.exp (θ k))) = mk fun k => g' k (Circle.exp (θ' k))) :
    crossingValue I τ₁ τ' g g' θ θ' = crossingValue I τ τ' g g' θ θ' + changeNumber I g τ τ₁ +
      pairing I.push I.time (position τ g θ - position τ' g' θ') (tetherCycle g τ τ₁) := by
  have hs := hI.ne_zero
  have hc := hg.family.continuous
  have hA := isPushable_arcs hc hg.points hτ.base_mem hθ
  have hA₁ := isPushable_arcs hc hg.points hτ₁.base_mem hτ.base_mem
  have hP' := hτ'.isPushable_position hg'.family.continuous hg'.points hθ'
  have hft : (fieldTurns I.field I.sect g g' τ₁.base τ'.base θ θ' : ℚ) =
      fieldTurns I.field I.sect g g' τ.base τ'.base θ θ' - baseTurns I g τ τ₁ := by
    have e := fieldTurns_mul (base := τ.base) (base' := τ'.base) hg.family hg'.family hI.field
      hI.sect hg.field_ne_zero hg.sect_ne_zero hg'.field_ne_zero hg'.sect_ne_zero hm
    have e₁ := fieldTurns_mul (base := τ₁.base) (base' := τ'.base) hg.family hg'.family hI.field
      hI.sect hg.field_ne_zero hg.sect_ne_zero hg'.field_ne_zero hg'.sect_ne_zero hm
    have e₂ := baseTurns_mul hI hg τ τ₁ θ
    rw [← Int.cast_sub, Int.cast_inj]
    refine Int.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
    push_cast
    linear_combination e₁ - e + e₂
  -- the arcs from the new base angles split at the old ones
  have f₁ := pairing_arcs_split hI.push hs hc hg.points hτ₁.base_mem hτ.base_mem hθ hP'
  have f₂ := pairing_arcs_split hI.push hs hc hg.points hτ₁.base_mem hτ.base_mem hθ hτ₁.pushable
  have s₁ := pairing_swap hI.push hs hτ₁.pushable
    (isPushable_arcs hc hg.points hτ₁.base_mem hθ)
  have s₂ := pairing_swap hI.push hs hτ₁.pushable hA₁
  have s₄ := pairing_swap hI.push hs hP' (hτ₁.pushable.add hA₁)
  have s₅ := pairing_swap hI.push hs hP' hτ.pushable
  have s₆ := pairing_swap hI.push hs hτ.pushable hτ₁.pushable
  have s₇ := pairing_swap hI.push hs hτ.pushable hA₁
  have s₉ := pairing_swap hI.push hs hτ.pushable hA
  have z₀ := pairing_self hI.push hs hτ.pushable
  have z₁ := pairing_arcs_self hI.push hs hc hg.self τ.base θ τ₁.base τ.base
  simp only [crossingValue, interiorValue, changeNumber, tetherShift, tetherCycle, position,
    hft, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at f₁ f₂ s₄ s₅ ⊢
  linarith

/-- The change when the tether of the second system changes. -/
theorem crossingValue_change_right (hI : IsIndexData I W z) (hg : IsSystemData I W z g)
    (hg' : IsSystemData I W z g') (hab : Crosses g g') (hτ : IsTether I.push I.time W g z τ)
    (hτ' : IsTether I.push I.time W g' z τ') (hτ₁ : IsTether I.push I.time W g' z τ₁)
    (hθ : ∀ k, g k (Circle.exp (θ k)) ∈ W) (hθ' : ∀ k, g' k (Circle.exp (θ' k)) ∈ W)
    (hm : mk (fun k => g k (Circle.exp (θ k))) = mk fun k => g' k (Circle.exp (θ' k))) :
    crossingValue I τ τ₁ g g' θ θ' = crossingValue I τ τ' g g' θ θ' - changeNumber I g' τ' τ₁ +
      pairing I.push I.time (position τ g θ - position τ' g' θ') (tetherCycle g' τ' τ₁) := by
  have h := crossingValue_change_left hI hg' hg hτ' hτ₁ hτ hθ' hθ hm.symm
  rw [crossingValue_swap hI hg hg' hab hτ hτ' hθ hθ' hm,
    crossingValue_swap hI hg hg' hab hτ hτ₁ hθ hθ' hm, ← neg_sub (position τ g θ), map_neg,
    LinearMap.neg_apply] at h
  linarith

/-- **Two changes of tether**: the numbers add up to the pairing of the cycles. -/
theorem changeNumber_trans (hI : IsIndexData I W z) (hg : IsSystemData I W z g)
    (hτ : IsTether I.push I.time W g z τ) (hτ₁ : IsTether I.push I.time W g z τ₁)
    (hτ₂ : IsTether I.push I.time W g z τ₂) :
    changeNumber I g τ τ₂ = changeNumber I g τ τ₁ + changeNumber I g τ₁ τ₂ +
      pairing I.push I.time (tetherCycle g τ τ₁) (tetherCycle g τ₁ τ₂) := by
  have hs := hI.ne_zero
  have hc := hg.family.continuous
  have hA₁₀ := isPushable_arcs hc hg.points hτ₁.base_mem hτ.base_mem
  have hA₂₁ := isPushable_arcs hc hg.points hτ₂.base_mem hτ₁.base_mem
  have hA₂₀ := isPushable_arcs hc hg.points hτ₂.base_mem hτ.base_mem
  have f₁ := pairing_arcs_split hI.push hs hc hg.points hτ₂.base_mem hτ₁.base_mem hτ.base_mem
    hτ.pushable
  have f₂ := pairing_arcs_split hI.push hs hc hg.points hτ₂.base_mem hτ₁.base_mem hτ.base_mem
    hτ₂.pushable
  have s₁ := pairing_swap hI.push hs hτ.pushable hτ₁.pushable
  have s₂ := pairing_swap hI.push hs hτ₁.pushable hτ₂.pushable
  have s₃ := pairing_swap hI.push hs hτ.pushable hτ₂.pushable
  have s₄ := pairing_swap hI.push hs hτ₁.pushable hA₂₁
  have s₅ := pairing_swap hI.push hs hτ₁.pushable hA₁₀
  have s₆ := pairing_swap hI.push hs hτ₂.pushable hA₂₀
  have s₇ := pairing_swap hI.push hs hτ₂.pushable hA₂₁
  have s₉ := pairing_swap hI.push hs hτ.pushable hA₂₁
  have z₀ := pairing_self hI.push hs hτ₁.pushable
  have z₁ := pairing_arcs_self hI.push hs hc hg.self τ₁.base τ.base τ₂.base τ₁.base
  have hb : (baseTurns I g τ τ₂ : ℚ) = baseTurns I g τ τ₁ + baseTurns I g τ₁ τ₂ := by
    rw [baseTurns_trans hI hg τ τ₁ τ₂, Int.cast_add]
  simp only [changeNumber, tetherShift, tetherCycle, hb, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply]
  linarith

end FloerTheory.AbsoluteGrading

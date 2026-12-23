/-
The class of the difference of two positions.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.Turns
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.CycleClass

/-!
# The difference of two positions

The positions of one tuple on two tethered systems differ by a cycle.  Whole turns of the angles add
the classes of the circles.

## Main results

* `FloerTheory.AbsoluteGrading.isCycle_position_sub`: the cycle.
* `FloerTheory.AbsoluteGrading.chainClass_position_add_turns`: whole turns.
-/

open Set Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.IND
  FloerAnalysis.Increment FloerAnalysis.TransverseField
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] {d : ℕ} {g g' : Fin d → Circle → S} {τ τ' : Tether S d}
  {z : S} {θ θ' : Fin d → ℝ}

/-- An arc of a continuous curve is continuous. -/
theorem continuous_arc {e : Circle → S} (he : Continuous e) (p q : ℝ) :
    Continuous (arc e p q) :=
  he.comp (Circle.exp.continuous.comp (by fun_prop))

/-- The paths of a position are continuous. -/
theorem continuous_position (hg : ∀ k, Continuous (g k))
    (hτ : ∀ γ ∈ τ.chain.support, Continuous γ) (θ : Fin d → ℝ) :
    ∀ γ ∈ (position τ g θ).support, Continuous γ := by
  classical
  intro γ hγ
  rcases Finset.mem_union.1 (Finsupp.support_add hγ) with h | h
  · exact hτ γ h
  · rw [arcs] at h
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hk)]
    exact continuous_arc (hg k) _ _

/-- **Two positions of one tuple differ by a cycle.** -/
theorem isCycle_position_sub (hg : ∀ k, Continuous (g k)) (hg' : ∀ k, Continuous (g' k))
    (hτ : ∀ γ ∈ τ.chain.support, Continuous γ) (hτ' : ∀ γ ∈ τ'.chain.support, Continuous γ)
    (hb : ∀ f : S → ℚ, chainBoundary f τ.chain = ∑ k, f (g k (Circle.exp (τ.base k))) - d * f z)
    (hb' : ∀ f : S → ℚ,
      chainBoundary f τ'.chain = ∑ k, f (g' k (Circle.exp (τ'.base k))) - d * f z)
    (hm : SymmetricProductSpace.mk (fun k => g k (Circle.exp (θ k))) =
      SymmetricProductSpace.mk fun k => g' k (Circle.exp (θ' k))) :
    IsCycle (position τ g θ - position τ' g' θ') := by
  classical
  refine ⟨fun γ hγ => ?_, fun f => ?_⟩
  · rcases Finset.mem_union.1 (Finsupp.support_sub hγ) with h | h
    exacts [continuous_position hg hτ θ γ h, continuous_position hg' hτ' θ' γ h]
  · simp only [position, map_sub, map_add, hb, hb', chainBoundary_arcs]
    linarith [sum_eq_of_mk_eq f hm]

/-- The turns along a turned arc. -/
theorem chainTurns_arc_add_turns (u : C(S, Circle)) {e : Circle → S} (he : Continuous e)
    (p q : ℝ) (m : ℤ) :
    chainTurns u (Finsupp.single (arc e p (q + m * (2 * π))) 1) =
      chainTurns u (Finsupp.single (arc e p q) 1) +
        m * chainTurns u (Finsupp.single (arc e p (p + 2 * π)) 1) := by
  have hG : Continuous fun t : ℝ => (u (e (Circle.exp t)) : ℂ) :=
    continuous_subtype_val.comp (u.continuous.comp (he.comp Circle.exp.continuous))
  have hone : ∀ r, turns u (arc e p r) = increment (fun t => (u (e (Circle.exp t)) : ℂ)) p r := by
    intro r
    rw [turns]
    show increment (fun t => (u (e (Circle.exp (p + t * (r - p)))) : ℂ)) 0 1 = _
    rw [increment_comp (α := fun t : ℝ => p + t * (r - p)) (p := min p r) (q := max p r)
      (f := fun t => (u (e (Circle.exp t)) : ℂ)) (by fun_prop) (fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        constructor <;> rcases le_total p r with h | h <;>
          simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h] <;>
          nlinarith [ht.1, ht.2]) hG.continuousOn fun t _ => coe_circle_ne_zero u _]
    simp
  have key : ∀ r, (chainTurns u (Finsupp.single (arc e p r) 1) : ℂ) * (2 * π * Complex.I) =
      increment (fun t => (u (e (Circle.exp t)) : ℂ)) p r -
        (Complex.log (u (e (Circle.exp r))) - Complex.log (u (e (Circle.exp p)))) := fun r => by
    simp only [chainTurns, Finsupp.linearCombination_single, one_smul, Rat.cast_intCast]
    rw [turnsCount_mul u (continuous_arc he p r), hone, arc_zero, arc_one]
  refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  rw [Rat.cast_add, Rat.cast_mul, Rat.cast_intCast, add_mul, mul_assoc (m : ℂ), key, key, key,
    increment_add_turns hG (fun t => coe_circle_ne_zero u _)
      (fun t => by rw [Circle.exp_add, Circle.exp_two_pi, mul_one]) p q m,
    Circle.exp_eq_exp.2 (⟨m, rfl⟩ : ∃ l : ℤ, q + m * (2 * π) = q + l * (2 * π)),
    Circle.exp_add p, Circle.exp_two_pi, mul_one]
  ring

/-- The turns along a turned position. -/
theorem chainTurns_position_add_turns (u : C(S, Circle)) (hg : ∀ k, Continuous (g k))
    (θ : Fin d → ℝ) (m : Fin d → ℤ) :
    chainTurns u (position τ g fun k => θ k + m k * (2 * π)) =
      chainTurns u (position τ g θ) + chainTurns u (circleChain τ g m) := by
  simp only [position, arcs, circleChain, map_add, map_sum]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [chainTurns_arc_add_turns u (hg k), ← Finsupp.smul_single_one _ (m k : ℚ), map_smul,
    smul_eq_mul]

/-- **Whole turns add the classes of the circles.** -/
theorem chainClass_position_add_turns (hg : ∀ k, Continuous (g k)) (hg' : ∀ k, Continuous (g' k))
    (hτ : ∀ γ ∈ τ.chain.support, Continuous γ) (hτ' : ∀ γ ∈ τ'.chain.support, Continuous γ)
    (hb : ∀ f : S → ℚ, chainBoundary f τ.chain = ∑ k, f (g k (Circle.exp (τ.base k))) - d * f z)
    (hb' : ∀ f : S → ℚ,
      chainBoundary f τ'.chain = ∑ k, f (g' k (Circle.exp (τ'.base k))) - d * f z)
    (hm : SymmetricProductSpace.mk (fun k => g k (Circle.exp (θ k))) =
      SymmetricProductSpace.mk fun k => g' k (Circle.exp (θ' k)))
    (m n : Fin d → ℤ) :
    chainClass (position τ g (fun k => θ k + m k * (2 * π)) -
        position τ' g' (fun k => θ' k + n k * (2 * π))) =
      chainClass (position τ g θ - position τ' g' θ') + chainClass (circleChain τ g m) -
        chainClass (circleChain τ' g' n) := by
  have hcirc : ∀ {g : Fin d → Circle → S} (τ : Tether S d), (∀ k, Continuous (g k)) →
      ∀ m : Fin d → ℤ, IsCycle (circleChain τ g m) := fun {g} τ hg m => by
    classical
    refine ⟨fun γ hγ => ?_, fun f => chainBoundary_circleChain f τ g m⟩
    rw [circleChain] at hγ
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hγ)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hk)]
    exact continuous_arc (hg k) _ _
  have e : ∀ {g : Fin d → Circle → S} (θ : Fin d → ℝ) (m : Fin d → ℤ) (k : Fin d),
      g k (Circle.exp (θ k + m k * (2 * π))) = g k (Circle.exp (θ k)) := fun θ m k => by
    rw [Circle.exp_eq_exp.2 ⟨m k, rfl⟩]
  refine LinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := cls_surjective v
  rw [LinearMap.sub_apply, LinearMap.add_apply,
    chainClass_cls (isCycle_position_sub hg hg' hτ hτ' hb hb' (by simpa only [e] using hm)),
    chainClass_cls (isCycle_position_sub hg hg' hτ hτ' hb hb' hm), chainClass_cls (hcirc τ hg m),
    chainClass_cls (hcirc τ' hg' n), map_sub, map_sub, chainTurns_position_add_turns u hg,
    chainTurns_position_add_turns u hg']
  ring

end FloerTheory.AbsoluteGrading

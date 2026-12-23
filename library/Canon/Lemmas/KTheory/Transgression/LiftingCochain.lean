/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.LoopValues
import Canon.Lemmas.KTheory.Transgression.StrongUnitaryGroup
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The cochains of a lifting class on loops of unitary operators

A class that obstructs the lifting of a bundle of frames comes with a one-cochain on the product of
the frames with the unitary operators.  On loops it is additive in the unitary operator, and its
value on a loop of scalars is the winding number.

## Main results

* `Supplements.exists_isLiftingCochain`: the one-cochain can be normalised at the identity.
* `Supplements.IsLiftingCochain.map_mul`: additivity.
* `Supplements.IsLiftingCochain.map_phase`: the value on loops of scalars.
* `Supplements.IsLiftingCochain.monodromy`: the winding number by which two loops of unitary
  operators that are conjugate up to a scalar differ.
-/

open AlgebraicTopology CategoryTheory KTheory Opposite Simplicial SingularCochain SingularSimplex

noncomputable section

namespace Supplements

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Q : Type}
  [TopologicalSpace Q]

/-- An action of the unitary operators from the right on which the scalars act trivially. -/
structure IsFrameAction (a : C(Q × StrongUnitary H, Q)) : Prop where
  /-- The identity acts trivially. -/
  act_one : ∀ x, a (x, 1) = x
  /-- Products act successively. -/
  act_mul : ∀ x u v, a (a (x, u), v) = a (x, u * v)
  /-- Scalars act trivially. -/
  act_phase : ∀ x θ, a (x, StrongUnitary.mk (phase θ)) = x

/-- The cochains of a lifting class, normalised at the identity. -/
structure IsLiftingCochain (a : C(Q × StrongUnitary H, Q)) (β : singularCochain Q ℤ 2)
    (α : singularCochain (Q × StrongUnitary H) ℤ 1) : Prop where
  /-- The one-cochain compares the two pull-backs of the two-cochain. -/
  coboundary : singularCoboundary ℤ (Q × StrongUnitary H) ℤ 1 α =
    singularCochainMap ℤ ℤ 2 a β - singularCochainMap ℤ ℤ 2 .fst β
  /-- It vanishes over the identity. -/
  map_one : ∀ f : C(unitInterval, Q), α (arc (f.prodMk (.const _ 1))) = 0
  /-- It is one on the loops of the scalars. -/
  map_scalarLoop : ∀ x : Q,
    α (arc ((ContinuousMap.const _ x).prodMk (StrongUnitary.scalarLoop H).toContinuousMap)) = 1

/-- The one-cochain can be **normalised** at the identity. -/
theorem exists_isLiftingCochain {a : C(Q × StrongUnitary H, Q)} (ha : IsFrameAction a)
    {β : singularCochain Q ℤ 2} {α : singularCochain (Q × StrongUnitary H) ℤ 1}
    (hα : singularCoboundary ℤ (Q × StrongUnitary H) ℤ 1 α =
      singularCochainMap ℤ ℤ 2 a β - singularCochainMap ℤ ℤ 2 .fst β)
    (h₁ : ∀ x : Q, α (ofPath ((Path.refl x).prod (StrongUnitary.scalarLoop H))) = 1) :
    ∃ α', IsLiftingCochain a β α' := by
  let j : C(Q, Q × StrongUnitary H) := ⟨fun x => (x, 1), by fun_prop⟩
  have e : a.comp j = ContinuousMap.fst.comp j := ContinuousMap.ext fun x => ha.act_one x
  have hj : singularCoboundary ℤ Q ℤ 1 (singularCochainMap ℤ ℤ 1 j α) = 0 := by
    rw [← singularCochainMap_singularCoboundary, hα]
    change singularCochainMap ℤ ℤ 2 (a.comp j) β -
      singularCochainMap ℤ ℤ 2 (ContinuousMap.fst.comp j) β = 0
    rw [e, sub_self]
  have hj' : singularCochainMap ℤ ℤ 1 j α ∈ oneCocycles Q ℤ :=
    (singularCocycles_one_eq ℤ Q ℤ).le (mem_singularCocycles_iff.2 hj)
  let p : C(Q × StrongUnitary H, Q × StrongUnitary H) := j.comp .fst
  have hp : ∀ f, singularCochainMap ℤ ℤ 1 p α (arc f) = α (arc (p.comp f)) := fun f =>
    congrArg α (map_arc p f)
  refine ⟨α - singularCochainMap ℤ ℤ 1 p α, ?_, fun f => ?_, fun x => ?_⟩
  · have e₁ : singularCoboundary ℤ (Q × StrongUnitary H) ℤ 1 (singularCochainMap ℤ ℤ 1 p α) =
        singularCochainMap ℤ ℤ 2 .fst
          (singularCoboundary ℤ Q ℤ 1 (singularCochainMap ℤ ℤ 1 j α)) := by
      rw [singularCochainMap_singularCoboundary]
      rfl
    rw [map_sub, hα, e₁, hj, map_zero, sub_zero]
  · rw [Pi.sub_apply, hp]
    exact sub_self _
  · have e₁ : α (arc ((ContinuousMap.const _ x).prodMk
        (StrongUnitary.scalarLoop H).toContinuousMap)) = 1 :=
      (congrArg α (arc_toContinuousMap ((Path.refl x).prod (StrongUnitary.scalarLoop H)))).trans
        (h₁ x)
    have e₂ : α (arc (.const _ (x, 1))) = 0 :=
      (congrArg α (map_arc j (.const _ x))).symm.trans (map_arc_const hj' x)
    rw [Pi.sub_apply, hp, e₁]
    exact (congrArg (1 - ·) e₂).trans (sub_zero 1)

namespace IsLiftingCochain

variable {a : C(Q × StrongUnitary H, Q)} {β : singularCochain Q ℤ 2}
  {α : singularCochain (Q × StrongUnitary H) ℤ 1}

/-- **Additivity** on loops of unitary operators. -/
theorem map_mul [PathConnectedSpace (StrongUnitary H)] (h : IsLiftingCochain a β α)
    (ha : IsFrameAction a) (x : Q) (u v : C(unitInterval, StrongUnitary H)) (hu : u 0 = u 1)
    (hv : v 0 = v 1) :
    α (arc ((ContinuousMap.const _ x).prodMk u)) +
        α (arc ((a.comp ((ContinuousMap.const _ x).prodMk u)).prodMk v)) =
      α (arc ((ContinuousMap.const _ x).prodMk (u * v))) := by
  let f₁ : C(StrongUnitary H × StrongUnitary H, Q × StrongUnitary H) :=
    ⟨fun p => (x, p.1), by fun_prop⟩
  let f₂ : C(StrongUnitary H × StrongUnitary H, Q × StrongUnitary H) :=
    ⟨fun p => (a (x, p.1), p.2), by fun_prop⟩
  let f₃ : C(StrongUnitary H × StrongUnitary H, Q × StrongUnitary H) :=
    ⟨fun p => (x, p.1 * p.2), by fun_prop⟩
  let φ : singularCochain (StrongUnitary H × StrongUnitary H) ℤ 1 :=
    singularCochainMap ℤ ℤ 1 f₁ α + singularCochainMap ℤ ℤ 1 f₂ α - singularCochainMap ℤ ℤ 1 f₃ α
  have hφ : φ ∈ oneCocycles (StrongUnitary H × StrongUnitary H) ℤ := by
    refine (singularCocycles_one_eq ℤ (StrongUnitary H × StrongUnitary H) ℤ).le
      (mem_singularCocycles_iff.2 ?_)
    let b := fun g : C(StrongUnitary H × StrongUnitary H, Q) => singularCochainMap ℤ ℤ 2 g β
    have e : ∀ f : C(StrongUnitary H × StrongUnitary H, Q × StrongUnitary H),
        singularCoboundary ℤ _ ℤ 1 (singularCochainMap ℤ ℤ 1 f α) =
          b (a.comp f) - b (ContinuousMap.fst.comp f) := fun f => by
      rw [← singularCochainMap_singularCoboundary, h.coboundary]
      rfl
    have e₁ : a.comp f₁ = ContinuousMap.fst.comp f₂ := rfl
    have e₂ : a.comp f₂ = a.comp f₃ := ContinuousMap.ext fun p => ha.act_mul x p.1 p.2
    have e₃ : ContinuousMap.fst.comp f₁ = ContinuousMap.fst.comp f₃ := rfl
    rw [map_sub, map_add, e, e, e, e₁, e₂, e₃]
    abel
  have h₀ := map_arc_prod_eq_zero hφ (x₀ := 1) (y₀ := 1) (fun f => ?_) (fun g => ?_) u v hu hv
  · exact sub_eq_zero.1 h₀
  · have e₁ := h.map_one (a.comp ((ContinuousMap.const _ x).prodMk f))
    have e₂ : (⟨fun t => (x, f t * 1), by fun_prop⟩ : C(unitInterval, Q × StrongUnitary H)) =
        (ContinuousMap.const _ x).prodMk f := ContinuousMap.ext fun t => Prod.ext rfl (mul_one _)
    change α (arc ((ContinuousMap.const _ x).prodMk f)) +
      α (arc ((a.comp ((ContinuousMap.const _ x).prodMk f)).prodMk (.const _ 1))) -
        α (arc ⟨fun t => (x, f t * 1), by fun_prop⟩) = 0
    rw [e₁, e₂, add_zero, sub_self]
  · have e₁ := h.map_one (ContinuousMap.const _ x)
    have e₂ : (⟨fun t => (x, 1 * g t), by fun_prop⟩ : C(unitInterval, Q × StrongUnitary H)) =
        (ContinuousMap.const _ x).prodMk g := ContinuousMap.ext fun t => Prod.ext rfl (one_mul _)
    have e₃ : (⟨fun t => (a (x, 1), g t), by fun_prop⟩ : C(unitInterval, Q × StrongUnitary H)) =
        (ContinuousMap.const _ x).prodMk g := ContinuousMap.ext fun t => Prod.ext (ha.act_one x) rfl
    change α (arc ((ContinuousMap.const _ x).prodMk (.const _ 1))) +
      α (arc ⟨fun t => (a (x, 1), g t), by fun_prop⟩) -
        α (arc ⟨fun t => (x, 1 * g t), by fun_prop⟩) = 0
    rw [e₁, e₂, e₃, zero_add, sub_self]

/-- The loop of scalars with winding number `k`. -/
def phaseLoop (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (k : ℤ) :
    C(unitInterval, StrongUnitary H) where
  toFun t := StrongUnitary.mk (phase ((k * (t : ℝ) : ℝ) : UnitAddCircle))
  continuous_toFun := StrongUnitary.continuous_iff.2 fun x => by
    change Continuous fun t : unitInterval =>
      (AddCircle.toCircle ((k * (t : ℝ) : ℝ) : UnitAddCircle) : ℂ) • x
    exact (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      ((AddCircle.continuous_mk' 1).comp (by fun_prop)))).smul continuous_const

/-- The ends of the loop of scalars agree. -/
theorem phaseLoop_zero (k : ℤ) : phaseLoop H k 0 = phaseLoop H k 1 := by
  change StrongUnitary.mk (phase ((k * (0 : ℝ) : ℝ) : UnitAddCircle)) =
    StrongUnitary.mk (phase ((k * (1 : ℝ) : ℝ) : UnitAddCircle))
  have h : ((k : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
  rw [mul_zero, mul_one, h, AddCircle.coe_zero]

/-- **The value on a loop of scalars is the winding number.** -/
theorem map_phase (h : IsLiftingCochain a β α) (ha : IsFrameAction a) (x : Q) (k : ℤ) :
    α (arc ((ContinuousMap.const _ x).prodMk (phaseLoop H k))) = k := by
  let s : C(ℝ, Q × StrongUnitary H) := ⟨fun t => (x, StrongUnitary.mk (phase (t : UnitAddCircle))),
    continuous_const.prodMk (StrongUnitary.continuous_iff.2 fun y => by
      change Continuous fun t : ℝ => (AddCircle.toCircle (t : UnitAddCircle) : ℂ) • y
      exact (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
        (AddCircle.continuous_mk' 1))).smul continuous_const)⟩
  have hφ : singularCochainMap ℤ ℤ 1 s α ∈ oneCocycles ℝ ℤ := by
    refine (singularCocycles_one_eq ℤ ℝ ℤ).le (mem_singularCocycles_iff.2 ?_)
    have e : a.comp s = ContinuousMap.fst.comp s := ContinuousMap.ext fun t => ha.act_phase x _
    rw [← singularCochainMap_singularCoboundary, h.coboundary]
    change singularCochainMap ℤ ℤ 2 (a.comp s) β -
      singularCochainMap ℤ ℤ 2 (ContinuousMap.fst.comp s) β = 0
    rw [e, sub_self]
  have h₁ : ∀ k : ℤ, α (seg s (k : ℝ) (k + 1)) = 1 := fun k => by
    refine Eq.trans (congrArg α ?_) (h.map_scalarLoop x)
    refine (seg_eq_ofPath s _ _ (⟨(ContinuousMap.const _ x).prodMk
      (StrongUnitary.scalarLoop H).toContinuousMap, rfl, rfl⟩ : Path _ _) fun t => Prod.ext rfl ?_)
    change StrongUnitary.mk (phase _) = StrongUnitary.mk (phase _)
    congr 2
    rw [show (1 - (t : ℝ)) • (k : ℝ) + (t : ℝ) • ((k : ℝ) + 1) = (k : ℝ) + t by
      simp only [smul_eq_mul]; ring]
    rw [AddCircle.coe_add, (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩, zero_add]
  have h₂ : ∀ k : ℤ, α (seg s (0 : ℝ) (k + 1)) = α (seg s (0 : ℝ) k) + 1 := fun k => by
    rw [← h₁ k]
    exact map_seg_add hφ (.id ℝ) (0 : ℝ) k (k + 1)
  have h₃ : ∀ k : ℤ, α (seg s (0 : ℝ) k) = k := fun k => by
    induction k using Int.induction_on with
    | zero =>
      rw [Int.cast_zero]
      exact map_seg_self hφ (.id ℝ) (0 : ℝ)
    | succ i hi =>
      have h₄ := h₂ i
      rw [hi] at h₄
      push_cast at h₄ ⊢
      exact h₄
    | pred i hi =>
      have h₄ := h₂ (-i - 1)
      push_cast at h₄ hi
      rw [sub_add_cancel, hi] at h₄
      push_cast
      linarith
  refine Eq.trans (congrArg α ?_) (h₃ k)
  refine (seg_eq_ofPath s _ _ (⟨(ContinuousMap.const _ x).prodMk (phaseLoop H k), rfl, rfl⟩ :
    Path _ _) fun t => Prod.ext rfl ?_).symm
  change StrongUnitary.mk (phase _) = StrongUnitary.mk (phase _)
  congr 2
  simp [mul_comm]

/-- **The monodromy**: when two loops `r₀`, `r₁` of unitary operators are conjugate up to a loop of
scalars, `w r₁ = z^(-N) r₀ w`, the cochain compares them through the winding number `N`. -/
theorem monodromy [PathConnectedSpace (StrongUnitary H)] (h : IsLiftingCochain a β α)
    (ha : IsFrameAction a) (x : Q) (w : StrongUnitary H) {r₀ r₁ : C(unitInterval, StrongUnitary H)}
    (h₀ : r₀ 0 = r₀ 1) (h₁ : r₁ 0 = r₁ 1) (N : ℤ)
    (hw : ContinuousMap.const _ w * r₁ = phaseLoop H (-N) * (r₀ * ContinuousMap.const _ w)) :
    α (arc ((a.comp ((ContinuousMap.const _ x).prodMk r₀)).prodMk (.const _ w))) +
        α (arc ((ContinuousMap.const _ x).prodMk r₀)) -
      (α (arc (ContinuousMap.const _ (x, w))) +
        α (arc ((ContinuousMap.const _ (a (x, w))).prodMk r₁))) = N := by
  have e₁ := h.map_mul ha x r₀ (.const _ w) h₀ rfl
  have e₂ := h.map_mul ha x (.const _ w) r₁ rfl h₁
  have e₃ := h.map_mul ha x (phaseLoop H (-N)) (r₀ * .const _ w) (phaseLoop_zero _)
    (by rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, h₀]; rfl)
  have e₄ : a.comp ((ContinuousMap.const _ x).prodMk (phaseLoop H (-N))) = .const _ x :=
    ContinuousMap.ext fun t => ha.act_phase x _
  rw [h.map_phase ha, e₄, ← hw] at e₃
  change α (arc (ContinuousMap.const _ (x, w))) +
    α (arc ((ContinuousMap.const _ (a (x, w))).prodMk r₁)) = _ at e₂
  rw [e₂, ← e₃, add_comm (α _), e₁]
  ring

end IsLiftingCochain

end Supplements

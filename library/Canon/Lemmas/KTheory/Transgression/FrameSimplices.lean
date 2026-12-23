/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.LiftingCochain
import Canon.Lemmas.Topology.AngleCocycle.Log

/-!
# Simplices of frames

In a bundle of frames simplices lift, and two simplices over the same one of the base differ by a
continuous family of unitary operators, which is unique up to scalars with continuous real phases.

## Main definitions

* `Supplements.IsFrameBundle`: bundles of frames.
* `Supplements.scalar`: the scalar operator with a given real phase.

## Main results

* `Supplements.IsFrameBundle.exists_scalars`: families of operators that move a simplex in the
  same way differ by scalars.
* `Supplements.sub_eq_of_scalars_mul_eq`: the phases are unique up to a constant.
-/

open KTheory

noncomputable section

namespace Supplements

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Scalars

variable (H) in
/-- The scalar operator with the phase `θ`. -/
def scalar (θ : ℝ) : StrongUnitary H :=
  StrongUnitary.mk (phase (θ : UnitAddCircle))

/-- Phases add. -/
theorem scalar_add (θ θ' : ℝ) : scalar H (θ + θ') = scalar H θ * scalar H θ' := by
  rw [scalar, AddCircle.coe_add, phase_add]
  rfl

/-- Scalars are central. -/
theorem mul_scalar (u : StrongUnitary H) (θ : ℝ) : u * scalar H θ = scalar H θ * u :=
  mul_phase u.out _

/-- Phases are unique in the circle. -/
theorem coe_eq_of_scalar_mul_eq [Nontrivial H] {θ θ' : ℝ} {u : StrongUnitary H}
    (h : scalar H θ * u = scalar H θ' * u) : (θ : UnitAddCircle) = θ' :=
  phase_mul_inj (u := u.out) h

/-- Phases are unique up to an integer. -/
theorem exists_int_of_scalar_mul_eq [Nontrivial H] {θ θ' : ℝ} {u : StrongUnitary H}
    (h : scalar H θ * u = scalar H θ' * u) : ∃ N : ℤ, (N : ℝ) = θ - θ' := by
  obtain ⟨N, hN⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := θ - θ')).1 (by
    rw [AddCircle.coe_sub, coe_eq_of_scalar_mul_eq h, sub_self])
  exact ⟨N, by rw [← hN, zsmul_one]⟩

variable {Z : Type*} [TopologicalSpace Z]

variable (H) in
/-- The scalar operators with the phases `θ`. -/
def scalars (θ : C(Z, ℝ)) : C(Z, StrongUnitary H) where
  toFun z := scalar H (θ z)
  continuous_toFun := StrongUnitary.continuous_iff.2 fun _ =>
    (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      ((AddCircle.continuous_mk' 1).comp θ.continuous))).smul continuous_const

/-- Phases add. -/
theorem scalars_add (θ θ' : C(Z, ℝ)) : scalars H (θ + θ') = scalars H θ * scalars H θ' :=
  ContinuousMap.ext fun _ => scalar_add _ _

/-- Scalars are central. -/
theorem mul_scalars (u : C(Z, StrongUnitary H)) (θ : C(Z, ℝ)) : u * scalars H θ = scalars H θ * u :=
  ContinuousMap.ext fun _ => mul_scalar _ _

/-- The phases of scalars are **unique up to a constant** on connected spaces. -/
theorem sub_eq_of_scalars_mul_eq [Nontrivial H] [PreconnectedSpace Z] {θ θ' : C(Z, ℝ)}
    {u : C(Z, StrongUnitary H)} (h : scalars H θ * u = scalars H θ' * u) (z z' : Z) :
    θ z - θ z' = θ' z - θ' z' := by
  have hc : ∀ z, (θ z : UnitAddCircle) = θ' z := fun z =>
    coe_eq_of_scalar_mul_eq (congrArg (fun f => f z) h)
  have h' := UnitAddCircle.lift_unique (r := θ) (r' := fun w => θ' w + (θ z' - θ' z'))
    θ.continuous (by fun_prop) (fun w => by
      rw [AddCircle.coe_add, AddCircle.coe_sub, hc, hc, sub_self, add_zero]) (a₀ := z') (by ring)
  linarith [congrFun h' z]

/-- Families of operators that differ by scalars at each point of a simplex differ by scalars with
continuous phases. -/
theorem exists_scalars_mul_eq [Nontrivial H] {n : ℕ}
    {u v : C(stdSimplex ℝ (Fin (n + 1)), StrongUnitary H)} (h : ∀ z, ∃ θ, u z = scalar H θ * v z) :
    ∃ θ : C(stdSimplex ℝ (Fin (n + 1)), ℝ), u = scalars H θ * v := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  choose θ hθ using h
  have hc : Continuous fun z => (θ z : UnitAddCircle) :=
    continuousOn_univ.1 (continuousOn_phase (u := fun z => (u z).out) (w := fun z => (v z).out)
      (fun x => (StrongUnitary.continuous_iff.1 u.continuous x).continuousOn)
      (fun x => (StrongUnitary.continuous_iff.1 v.continuous x).continuousOn) fun z _ => hθ z)
  obtain ⟨r, hr, -, hrθ⟩ := UnitAddCircle.exists_continuous_lift hc (stdSimplex.vertex 0) _ rfl
  refine ⟨⟨r, hr⟩, ContinuousMap.ext fun z => ?_⟩
  rw [hθ]
  exact congrArg (fun θ => StrongUnitary.mk (phase θ) * v z) (hrθ z).symm

end Scalars

variable {Q Y : Type} [TopologicalSpace Q] [TopologicalSpace Y]

/-- A bundle of frames: the unitary operators act from the right along the fibres of `q`, simply
transitively up to scalars, also on simplices, and simplices lift. -/
structure IsFrameBundle (q : C(Q, Y)) (a : C(Q × StrongUnitary H, Q)) : Prop
    extends IsFrameAction a where
  /-- The operators preserve the fibres. -/
  proj_act : ∀ x u, q (a (x, u)) = q x
  /-- Only scalars act trivially. -/
  exists_scalar : ∀ {x u}, a (x, u) = x → ∃ θ, u = scalar H θ
  /-- Simplices lift. -/
  exists_lift : ∀ (n : ℕ) (y : C(stdSimplex ℝ (Fin (n + 1)), Y)), ∃ x, q.comp x = y
  /-- Simplices over the same simplex differ by a family of operators. -/
  exists_act : ∀ {n : ℕ} {x y : C(stdSimplex ℝ (Fin (n + 1)), Q)}, q.comp x = q.comp y →
    ∃ u : C(stdSimplex ℝ (Fin (n + 1)), StrongUnitary H), a.comp (x.prodMk u) = y

namespace IsFrameBundle

variable {q : C(Q, Y)} {a : C(Q × StrongUnitary H, Q)}

/-- Operators that move a point in the same way differ by a scalar. -/
theorem exists_scalar_mul_eq (h : IsFrameBundle q a) {x : Q} {u v : StrongUnitary H}
    (huv : a (x, u) = a (x, v)) : ∃ θ, u = scalar H θ * v := by
  obtain ⟨θ, hθ⟩ := h.exists_scalar (x := a (x, v)) (u := v⁻¹ * u) (by
    rw [h.act_mul, mul_inv_cancel_left, huv])
  exact ⟨θ, by rw [inv_mul_eq_iff_eq_mul.1 hθ, mul_scalar]⟩

/-- Families of operators that move a simplex in the same way differ by scalars. -/
theorem exists_scalars [Nontrivial H] (h : IsFrameBundle q a) {n : ℕ}
    {x : C(stdSimplex ℝ (Fin (n + 1)), Q)} {u v : C(stdSimplex ℝ (Fin (n + 1)), StrongUnitary H)}
    (huv : a.comp (x.prodMk u) = a.comp (x.prodMk v)) :
    ∃ θ : C(stdSimplex ℝ (Fin (n + 1)), ℝ), u = scalars H θ * v :=
  exists_scalars_mul_eq fun z => h.exists_scalar_mul_eq (congrArg (fun f => f z) huv)

/-- Points lift. -/
theorem exists_point (h : IsFrameBundle q a) (y : Y) : ∃ x, q x = y := by
  obtain ⟨x, hx⟩ := h.exists_lift 0 (.const _ y)
  exact ⟨x default, congrArg (fun f => f default) hx⟩

/-- Points of a fibre differ by an operator. -/
theorem exists_operator (h : IsFrameBundle q a) {x y : Q} (hxy : q x = q y) :
    ∃ u, a (x, u) = y := by
  obtain ⟨u, hu⟩ := h.exists_act (n := 0) (x := .const _ x) (y := .const _ y)
    (ContinuousMap.ext fun _ => hxy)
  exact ⟨u default, congrArg (fun f => f default) hu⟩

end IsFrameBundle

end Supplements

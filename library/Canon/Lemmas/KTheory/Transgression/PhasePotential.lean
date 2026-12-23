/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.FrameSimplices
import Canon.Lemmas.KTheory.Transgression.Potential

/-!
# Cochains of an action up to scalars

Let the unitary operators act from the right on a space `Q`, the scalars trivially.  A one-cochain
of the product that compares the pull-backs of a two-cochain of `Q` along the action and the
projection is additive in the operator up to the differences of a function at the ends of paths,
when it vanishes on the loops of scalars.

## Main definitions

* `Supplements.IsPhaseCochain`: the one-cochain, normalised at the identity.

## Main results

* `Supplements.IsFrameAction.exists_isPhaseCochain`: normalisation.
* `Supplements.IsPhaseCochain.exists_potential`: the function.
-/

open AlgebraicTopology CategoryTheory KTheory Opposite Simplicial SingularCochain SingularSimplex

noncomputable section

namespace Supplements

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Q : Type}
  [TopologicalSpace Q]

/-- A one-cochain that compares the two pull-backs of a two-cochain and vanishes over the identity
and on the loops of scalars. -/
structure IsPhaseCochain (a : C(Q × StrongUnitary H, Q)) (β : singularCochain Q ℤ 2)
    (α : singularCochain (Q × StrongUnitary H) ℤ 1) : Prop where
  /-- The one-cochain compares the two pull-backs of the two-cochain. -/
  coboundary : singularCoboundary ℤ (Q × StrongUnitary H) ℤ 1 α =
    singularCochainMap ℤ ℤ 2 a β - singularCochainMap ℤ ℤ 2 .fst β
  /-- It vanishes over the identity. -/
  map_one : ∀ f : C(unitInterval, Q), α (arc (f.prodMk (.const _ 1))) = 0
  /-- It vanishes on the loops of scalars. -/
  map_scalarLoop : ∀ x : Q,
    α (arc ((ContinuousMap.const _ x).prodMk (StrongUnitary.scalarLoop H).toContinuousMap)) = 0

variable {a : C(Q × StrongUnitary H, Q)} {β : singularCochain Q ℤ 2}
  {α : singularCochain (Q × StrongUnitary H) ℤ 1}

/-- The pull-back of the cochain is a cocycle where the action is trivial. -/
theorem pullback_mem_oneCocycles {Z : Type} [TopologicalSpace Z]
    (h : singularCoboundary ℤ (Q × StrongUnitary H) ℤ 1 α =
      singularCochainMap ℤ ℤ 2 a β - singularCochainMap ℤ ℤ 2 .fst β)
    (f : C(Z, Q × StrongUnitary H)) (hf : a.comp f = ContinuousMap.fst.comp f) :
    singularCochainMap ℤ ℤ 1 f α ∈ oneCocycles Z ℤ := by
  refine (singularCocycles_one_eq ℤ Z ℤ).le (mem_singularCocycles_iff.2 ?_)
  rw [← singularCochainMap_singularCoboundary, h]
  change singularCochainMap ℤ ℤ 2 (a.comp f) β -
    singularCochainMap ℤ ℤ 2 (ContinuousMap.fst.comp f) β = 0
  rw [hf, sub_self]

/-- **Normalisation**: the values over the identity can be subtracted. -/
theorem IsFrameAction.exists_isPhaseCochain (ha : IsFrameAction a)
    (h : singularCoboundary ℤ (Q × StrongUnitary H) ℤ 1 α =
      singularCochainMap ℤ ℤ 2 a β - singularCochainMap ℤ ℤ 2 .fst β)
    (h₀ : ∀ x : Q, α (ofPath ((Path.refl x).prod (StrongUnitary.scalarLoop H))) = 0) :
    ∃ α', IsPhaseCochain a β α' := by
  let i : C(Q, Q × StrongUnitary H) := ⟨fun x => (x, 1), by fun_prop⟩
  let j : C(Q × StrongUnitary H, Q × StrongUnitary H) := i.comp .fst
  have hi : a.comp i = ContinuousMap.fst.comp i := ContinuousMap.ext fun x => ha.act_one x
  refine ⟨α - singularCochainMap ℤ ℤ 1 j α, ?_, fun f => sub_self _, fun x => ?_⟩
  · have hj : a.comp j = ContinuousMap.fst.comp j := ContinuousMap.ext fun z => ha.act_one z.1
    rw [map_sub, ← singularCochainMap_singularCoboundary, h]
    change _ - (singularCochainMap ℤ ℤ 2 (a.comp j) β -
      singularCochainMap ℤ ℤ 2 (ContinuousMap.fst.comp j) β) = _
    rw [hj, sub_self, sub_zero]
  · have h₁ := map_arc_const (pullback_mem_oneCocycles h i hi) x
    have h₂ := (congrArg α (arc_toContinuousMap ((Path.refl x).prod
      (StrongUnitary.scalarLoop H)))).trans (h₀ x)
    exact (congrArg₂ (· - ·) h₂ h₁).trans (sub_self 0)

/-- The scalar with the phase zero. -/
theorem scalar_zero : scalar H 0 = 1 := by
  have h := scalar_add (H := H) 0 0
  rwa [add_zero, left_eq_mul] at h

/-- The scalar with the phase one. -/
theorem scalar_one : scalar H 1 = 1 := by
  rw [← scalar_zero, scalar, scalar, AddCircle.coe_period, AddCircle.coe_zero]

/-- **Additivity up to a potential.** -/
theorem IsPhaseCochain.exists_potential [PathConnectedSpace (StrongUnitary H)]
    (h : IsPhaseCochain a β α) (ha : IsFrameAction a) :
    ∃ E : Q × StrongUnitary H × StrongUnitary H × ℝ → ℤ, (∀ x w, E (x, 1, w, 0) = 0) ∧
      (∀ x u v s, E (x, u, v, s + 1) = E (x, u, v, s)) ∧
      ∀ (x : C(unitInterval, Q)) (u v : C(unitInterval, StrongUnitary H)) (s : C(unitInterval, ℝ)),
        α (arc (x.prodMk u)) + α (arc ((a.comp (x.prodMk u)).prodMk v)) -
            α (arc (x.prodMk (scalars H s * (u * v)))) =
          E (x 1, u 1, v 1, s 1) - E (x 0, u 0, v 0, s 0) := by
  let U := StrongUnitary H
  let e : C(ℝ, U) := scalars H (.id ℝ)
  have hact : ∀ x s, a (x, e s) = x := fun x s => ha.act_phase x _
  let m₁ : C(Q × U × U × ℝ, Q × U) := ⟨fun z => (z.1, z.2.1), by fun_prop⟩
  let m₂ : C(Q × U × U × ℝ, Q × U) := ⟨fun z => (a (z.1, z.2.1), z.2.2.1), by fun_prop⟩
  let m₃ : C(Q × U × U × ℝ, Q × U) := ⟨fun z => (z.1, e z.2.2.2 * (z.2.1 * z.2.2.1)), by fun_prop⟩
  let D : singularCochain (Q × U × U × ℝ) ℤ 1 :=
    singularCochainMap ℤ ℤ 1 m₁ α + singularCochainMap ℤ ℤ 1 m₂ α - singularCochainMap ℤ ℤ 1 m₃ α
  have hD : D ∈ oneCocycles (Q × U × U × ℝ) ℤ := by
    refine (singularCocycles_one_eq ℤ (Q × U × U × ℝ) ℤ).le (mem_singularCocycles_iff.2 ?_)
    let b := fun g : C(Q × U × U × ℝ, Q) => singularCochainMap ℤ ℤ 2 g β
    have e₀ : ∀ f : C(Q × U × U × ℝ, Q × U), singularCoboundary ℤ _ ℤ 1
        (singularCochainMap ℤ ℤ 1 f α) = b (a.comp f) - b (ContinuousMap.fst.comp f) := fun f => by
      rw [← singularCochainMap_singularCoboundary, h.coboundary]
      rfl
    have e₁ : a.comp m₁ = ContinuousMap.fst.comp m₂ := rfl
    have e₂ : a.comp m₂ = a.comp m₃ := ContinuousMap.ext fun z => by
      change a (a (z.1, z.2.1), z.2.2.1) = a (z.1, e z.2.2.2 * (z.2.1 * z.2.2.1))
      rw [← ha.act_mul, hact, ha.act_mul]
    have e₃ : ContinuousMap.fst.comp m₁ = ContinuousMap.fst.comp m₃ := rfl
    rw [map_sub, map_add, e₀, e₀, e₀, e₁, e₂, e₃]
    abel
  let V (x : C(unitInterval, Q)) (u v : C(unitInterval, U)) (s : C(unitInterval, ℝ)) : ℤ :=
    α (arc (x.prodMk u)) + α (arc ((a.comp (x.prodMk u)).prodMk v)) -
      α (arc (x.prodMk (scalars H s * (u * v))))
  have h₁ : ∀ x v s, V x 1 v s = α (arc (x.prodMk v)) - α (arc (x.prodMk (scalars H s * v))) :=
    fun x v s => by
      have e₁ : a.comp (x.prodMk 1) = x := ContinuousMap.ext fun t => ha.act_one (x t)
      have e₂ : α (arc (x.prodMk 1)) = 0 := h.map_one x
      simp only [V, e₁, e₂, one_mul, zero_add]
  have hs : scalars H (0 : C(unitInterval, ℝ)) = 1 := ContinuousMap.ext fun _ => scalar_zero
  have h₂ : ∀ x u, V x u 1 0 = 0 := fun x u => by
    have e₁ : α (arc ((a.comp (x.prodMk u)).prodMk 1)) = 0 := h.map_one _
    simp only [V, e₁, hs, mul_one, one_mul, add_zero, sub_self]
  have h₃ : ∀ x v, V x 1 v 0 = 0 := fun x v => by rw [h₁, hs, one_mul, sub_self]
  -- loops of scalars that are loops of phases
  have h₄ : ∀ (x : Q) (s : Path (0 : ℝ) 0),
      V (.const _ x) 1 1 s.toContinuousMap = 0 := fun x s => by
    have hk := pullback_mem_oneCocycles h.coboundary ((ContinuousMap.const _ x).prodMk e)
      (ContinuousMap.ext fun r => hact x r)
    have e₁ := map_ofPath_eq_of_homotopic hk (SimplyConnectedSpace.paths_homotopic s (.refl 0))
    rw [map_ofPath_refl hk, ← arc_toContinuousMap] at e₁
    rw [h₁, mul_one]
    exact (congrArg₂ (· - ·) (h.map_one _) e₁).trans (sub_zero 0)
  obtain ⟨E, hE₀, hE⟩ := Supplements.exists_potential hD (1, 1, 0) (fun x => h₂ x 1) fun x w => by
    let u : C(unitInterval, U) := ⟨fun t => (w t).1, by fun_prop⟩
    let v : C(unitInterval, U) := ⟨fun t => (w t).2.1, by fun_prop⟩
    let s : C(unitInterval, ℝ) := ⟨fun t => (w t).2.2, by fun_prop⟩
    have e₁ := map_arc_diagonal hD (⟨fun q => (x, u q.1, v q.2, s q.2), by fun_prop⟩ :
      C(unitInterval × unitInterval, Q × U × U × ℝ))
    have e₂ := map_arc_diagonal hD (⟨fun q => (x, 1, v q.1, s q.2), by fun_prop⟩ :
      C(unitInterval × unitInterval, Q × U × U × ℝ))
    have hu : u 1 = 1 := congrArg Prod.fst w.target
    have hv₀ : v 0 = 1 := congrArg (fun q => q.2.1) w.source
    have hv₁ : v 1 = 1 := congrArg (fun q => q.2.1) w.target
    have hs₀ : s 0 = 0 := congrArg (fun q => q.2.2) w.source
    have hs₁ : s 1 = 0 := congrArg (fun q => q.2.2) w.target
    change V (.const _ x) u v s =
      V (.const _ x) u (.const _ (v 0)) (.const _ (s 0)) + V (.const _ x) (.const _ (u 1)) v s at e₁
    change V (.const _ x) 1 v s =
      V (.const _ x) 1 v (.const _ (s 0)) + V (.const _ x) 1 (.const _ (v 1)) s at e₂
    rw [hu, hv₀, hs₀] at e₁
    rw [hv₁, hs₀] at e₂
    have e₃ : V (.const _ x) 1 v s = 0 :=
      e₂.trans ((congrArg₂ (· + ·) (h₃ _ v) (h₄ x ⟨s, hs₀, hs₁⟩)).trans (add_zero 0))
    exact e₁.trans ((congrArg₂ (· + ·) (h₂ _ u) e₃).trans (add_zero 0))
  have hE : ∀ x u v s, V x u v s = E (x 1, u 1, v 1, s 1) - E (x 0, u 0, v 0, s 0) :=
    fun x u v s => hE (x.prodMk (u.prodMk (v.prodMk s)))
  have hw₀ : ∀ x w, E (x, 1, w, 0) = 0 := fun x w => by
    let p := PathConnectedSpace.somePath 1 w
    have e₁ : E (x, 1, p 1, 0) - E (x, 1, p 0, 0) = 0 :=
      (hE (.const _ x) 1 p.toContinuousMap 0).symm.trans (h₃ _ _)
    rwa [p.target, p.source, hE₀, sub_zero] at e₁
  let i : C(unitInterval, ℝ) := ⟨fun t => t, by fun_prop⟩
  have hw₁ : ∀ x w, E (x, 1, w, 1) = 0 := fun x w => by
    let p := PathConnectedSpace.somePath 1 w
    have e₁ := hE (.const _ x) 1 1 i
    have e₂ := hE (.const _ x) 1 p.toContinuousMap 1
    have e₃ : scalars H (1 : C(unitInterval, ℝ)) = 1 := ContinuousMap.ext fun _ => scalar_one
    have e₄ : α (arc ((ContinuousMap.const _ x).prodMk (scalars H i))) = 0 := h.map_scalarLoop x
    have e₅ : α (arc ((ContinuousMap.const _ x).prodMk 1)) = 0 := h.map_one _
    rw [h₁, mul_one, e₄, e₅] at e₁
    rw [h₁, e₃, one_mul, sub_self] at e₂
    change 0 - 0 = E (x, 1, 1, 1) - E (x, 1, 1, 0) at e₁
    change 0 = E (x, 1, p 1, 1) - E (x, 1, p 0, 1) at e₂
    rw [hE₀, sub_zero, sub_zero] at e₁
    rw [p.target, p.source, ← e₁, sub_zero] at e₂
    exact e₂.symm
  refine ⟨E, hw₀, fun x u v s => ?_, hE⟩
  have e₁ : V (.const _ x) (.const _ u) (.const _ v) (.const _ s + i) -
      V (.const _ x) (.const _ u) (.const _ v) (.const _ s) =
        V (.const _ x) 1 (.const _ (e s * (u * v))) i := by
    have e₂ : scalars H (.const _ s + i) * (.const _ u * .const _ v) =
        scalars H i * .const _ (e s * (u * v)) := by
      rw [scalars_add, ← mul_scalars, mul_assoc]
      rfl
    rw [h₁]
    simp only [V, e₂]
    exact sub_sub_sub_cancel_left _ _ _
  rw [hE, hE, hE] at e₁
  change E (x, u, v, s + (1 : ℝ)) - E (x, u, v, s + (0 : ℝ)) - (E (x, u, v, s) - E (x, u, v, s)) =
    E (x, 1, e s * (u * v), 1) - E (x, 1, e s * (u * v), 0) at e₁
  rwa [hw₀, hw₁, add_zero, sub_self, sub_zero, sub_self, sub_eq_zero] at e₁

end Supplements

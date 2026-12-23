/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.FrameSimplices

/-!
# The cochains of a bundle of frames

A bundle of frames comes with a three-cocycle of the base, whose pull-back is the coboundary of a
cochain of the bundle, and with a one-cochain that says how that cochain changes along the fibres:
the obstruction to a lift of the bundle from the projective unitary group to the unitary group.

## Main results

* `Supplements.IsFrameBundle.exists_edgeCochain`: the one-cochain.
* `Supplements.IsFrameBundle.exists_cochains_phase`: all three cochains, with the phases by which
  the one-cochain fails to be additive.
* `Supplements.IsFrameBundle.exists_cochains`: all three cochains.
-/

open AlgebraicTopology SingularSimplex

noncomputable section

namespace Supplements

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Q Y : Type} [TopologicalSpace Q] [TopologicalSpace Y] {q : C(Q, Y)}
  {a : C(Q × StrongUnitary H, Q)}

/-- The change of a function along an edge. -/
def rise (f : stdSimplex ℝ (Fin 2) → ℝ) : ℝ :=
  f (stdSimplex.vertex 1) - f (stdSimplex.vertex 0)

namespace IsFrameBundle

/-- **The one-cochain.**  A family `u` of unitary operators along an edge `x` of frames has an
integer `α x u` that is additive in `u` and, for scalars, is the change of the phase, both up to
terms that depend on the ends of the edge alone.  These terms come from phases `ρ` that are additive
up to integers. -/
theorem exists_edgeCochain [Nontrivial H] (h : IsFrameBundle q a) :
    ∃ (α : C(stdSimplex ℝ (Fin 2), Q) → C(stdSimplex ℝ (Fin 2), StrongUnitary H) → ℤ)
      (ρ : Q → StrongUnitary H → ℝ),
      (∀ x u v, (α x (u * v) : ℝ) = α x u + α (a.comp (x.prodMk u)) v +
        rise fun t => ρ (x t) (u t) + ρ (a (x t, u t)) (v t) - ρ (x t) (u t * v t)) ∧
      (∀ x θ, (α x (scalars H θ) : ℝ) = rise fun t => θ t - ρ (x t) (scalar H (θ t))) ∧
      ∀ x u v w θ, u * v = scalar H θ * w →
        ∃ N : ℤ, (N : ℝ) = θ + ρ x w - (ρ x u + ρ (a (x, u)) v) := by
  choose s hs using h.exists_point
  choose g hg using fun x => h.exists_operator (hs (q x))
  have hg' : ∀ x u, a (s (q x), g (a (x, u))) = a (x, u) := fun x u => by
    have := hg (a (x, u))
    rwa [h.proj_act] at this
  choose ρ hρ using fun x u => h.exists_scalar_mul_eq (x := s (q x)) (u := g x * u)
    (v := g (a (x, u))) (by rw [hg', ← h.act_mul, hg])
  choose S hS using h.exists_lift 1
  choose G hG using fun x => h.exists_act (hS (q.comp x))
  have hq : ∀ (x : C(stdSimplex ℝ (Fin 2), Q)) u, q.comp (a.comp (x.prodMk u)) = q.comp x :=
    fun x u => ContinuousMap.ext fun t => h.proj_act _ _
  have hG' : ∀ x u, a.comp ((S (q.comp x)).prodMk (G (a.comp (x.prodMk u)))) =
      a.comp (x.prodMk u) := fun x u => by
    have := hG (a.comp (x.prodMk u))
    rwa [hq] at this
  choose w hw using fun (y : C(stdSimplex ℝ (Fin 2), Y)) (t : stdSimplex ℝ (Fin 2)) =>
    h.exists_operator (x := s (y t)) (y := S y t)
      ((hs _).trans (congrArg (fun f => f t) (hS y)).symm)
  choose κ hκ using fun (x : C(stdSimplex ℝ (Fin 2), Q)) (t : stdSimplex ℝ (Fin 2)) =>
    h.exists_scalar_mul_eq (x := s (q (x t))) (u := w (q.comp x) t * G x t) (v := g (x t)) (by
      rw [← h.act_mul, hg]
      refine (congrArg (fun z => a (z, G x t)) (hw (q.comp x) t)).trans ?_
      exact congrArg (fun f => f t) (hG x))
  choose T hT using fun x u => h.exists_scalars (x := S (q.comp x)) (u := G x * u)
    (v := G (a.comp (x.prodMk u))) (by
      rw [hG']
      refine ContinuousMap.ext fun t => (h.act_mul _ _ _).symm.trans ?_
      exact congrArg (fun z => a (z, u t)) (congrArg (fun f => f t) (hG x)))
  have hN : ∀ x u t, ∃ N : ℤ, (N : ℝ) =
      T x u t + κ (a.comp (x.prodMk u)) t - κ x t - ρ (x t) (u t) := fun x u t => by
    have e₁ : G x t * u t = scalar H (T x u t) * G (a.comp (x.prodMk u)) t :=
      congrArg (fun f => f t) (hT x u)
    have e₂ := hκ (a.comp (x.prodMk u)) t
    rw [hq] at e₂
    obtain ⟨N, hN⟩ := exists_int_of_scalar_mul_eq (calc
      scalar H (T x u t + κ (a.comp (x.prodMk u)) t) * g (a (x t, u t)) =
          scalar H (T x u t) * (w (q.comp x) t * G (a.comp (x.prodMk u)) t) := by
        rw [scalar_add, mul_assoc, e₂]
        rfl
      _ = w (q.comp x) t * (G x t * u t) := by
        rw [e₁, ← mul_assoc, ← mul_scalar, mul_assoc]
      _ = scalar H (κ x t + ρ (x t) (u t)) * g (a (x t, u t)) := by
        rw [← mul_assoc, hκ, mul_assoc, hρ, scalar_add, mul_assoc])
    exact ⟨N, by rw [hN]; ring⟩
  choose N hN using hN
  refine ⟨fun x u => N x u (stdSimplex.vertex 1) - N x u (stdSimplex.vertex 0), ρ, fun x u v => ?_,
    fun x θ => ?_, fun x u v w θ huv => ?_⟩
  · have e : a.comp ((a.comp (x.prodMk u)).prodMk v) = a.comp (x.prodMk (u * v)) :=
      ContinuousMap.ext fun t => h.act_mul _ _ _
    have e₁ := sub_eq_of_scalars_mul_eq (θ := T x (u * v)) (θ' := T x u + T (a.comp (x.prodMk u)) v)
      (u := G (a.comp (x.prodMk (u * v)))) (by
        rw [← hT, scalars_add, mul_assoc, ← e, ← hT, ← mul_assoc, hT, mul_assoc])
        (stdSimplex.vertex 1) (stdSimplex.vertex 0)
    simp only [ContinuousMap.add_apply] at e₁
    have e₂ : ∀ t, (u * v) t = u t * v t := fun _ => rfl
    have e₃ : ∀ t, a.comp (x.prodMk u) t = a (x t, u t) := fun _ => rfl
    push_cast
    simp only [hN, e, rise, e₂, e₃]
    linarith
  · have e : a.comp (x.prodMk (scalars H θ)) = x := ContinuousMap.ext fun t => h.act_phase _ _
    have e₀ := hT x (scalars H θ)
    rw [e] at e₀
    have e₁ := sub_eq_of_scalars_mul_eq (e₀.symm.trans (mul_scalars _ _)) (stdSimplex.vertex 1)
      (stdSimplex.vertex 0)
    have e₂ : ∀ t, scalars H θ t = scalar H (θ t) := fun _ => rfl
    push_cast
    simp only [hN, e, rise, e₂]
    linarith
  · have e₀ : a (x, scalar H θ) = x := h.act_phase x _
    have e : a (a (x, u), v) = a (x, w) := by rw [h.act_mul, huv, ← h.act_mul, e₀]
    refine exists_int_of_scalar_mul_eq (u := g (a (x, w))) ?_
    rw [scalar_add, mul_assoc, ← hρ, ← mul_scalar, mul_assoc, mul_scalar, ← huv, ← mul_assoc, hρ,
      mul_assoc, hρ, e, scalar_add, mul_assoc]

/-- **Every bundle of frames has the cochains of a lifting class**: a cocycle `ω` of the base, a
cochain `β` whose coboundary is the pull-back of `ω`, and a cochain `α` that compares the pull-backs
of `β` along the action and along the projection and is one on the loops of scalars.  When families
of operators along an edge satisfy `u v = exp (2 π i θ) w`, the cochain `α` is additive on them up
to the change of an integer that depends on a point of the edge alone: `θ` less the phases `ρ`. -/
theorem exists_cochains_phase [Nontrivial H] (h : IsFrameBundle q a) :
    ∃ (ω : singularCocyclesB ℤ Y ℤ 3) (β : singularCochain Q ℤ 2)
      (α : singularCochain (Q × StrongUnitary H) ℤ 1) (ρ : Q → StrongUnitary H → ℝ),
      singularCoboundary ℤ Q ℤ 2 β = singularCochainMap ℤ ℤ 3 q ω ∧
      singularCoboundary ℤ (Q × StrongUnitary H) ℤ 1 α =
        singularCochainMap ℤ ℤ 2 a β - singularCochainMap ℤ ℤ 2 .fst β ∧
      (∀ x : Q, α (ofPath ((Path.refl x).prod (StrongUnitary.scalarLoop H))) = 1) ∧
      (∀ x u v w θ, u * v = scalar H θ * w →
        ∃ N : ℤ, (N : ℝ) = θ + ρ x w - (ρ x u + ρ (a (x, u)) v)) ∧
      ∀ (x : C(stdSimplex ℝ (Fin 2), Q)) (u v w : C(stdSimplex ℝ (Fin 2), StrongUnitary H))
        (θ : C(stdSimplex ℝ (Fin 2), ℝ)), u * v = scalars H θ * w →
        (α (ofMap (x.prodMk u)) + α (ofMap ((a.comp (x.prodMk u)).prodMk v)) -
            α (ofMap (x.prodMk w)) : ℝ) =
          rise fun t => θ t + ρ (x t) (w t) - (ρ (x t) (u t) + ρ (a (x t, u t)) (v t)) := by
  obtain ⟨α, ρ, hα, hα', hρ⟩ := h.exists_edgeCochain
  let α' : singularCochain (Q × StrongUnitary H) ℤ 1 := fun σ =>
    α (ContinuousMap.fst.comp (toMap σ)) (ContinuousMap.snd.comp (toMap σ))
  let D := fun (x : C(stdSimplex ℝ (Fin 3), Q)) (u : C(stdSimplex ℝ (Fin 3), StrongUnitary H)) =>
    singularCoboundary ℤ _ ℤ 1 α' (ofMap (x.prodMk u))
  let d := fun i : Fin 3 => (⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩ :
    C(stdSimplex ℝ (Fin 2), stdSimplex ℝ (Fin 3)))
  have hD : ∀ x u, D x u = α (x.comp (d 0)) (u.comp (d 0)) - α (x.comp (d 1)) (u.comp (d 1)) +
      α (x.comp (d 2)) (u.comp (d 2)) := fun x u => singularCoboundary_one_apply _ _ _ _ _
  have hr : ∀ f : stdSimplex ℝ (Fin 3) → ℝ,
      rise (f ∘ d 0) - rise (f ∘ d 1) + rise (f ∘ d 2) = 0 := fun f => by
    have e : ∀ i j, d i (stdSimplex.vertex j) = stdSimplex.vertex (i.succAbove j) := fun i j =>
      stdSimplex.map_vertex _ _
    simp only [rise, Function.comp_apply, e]
    change f (stdSimplex.vertex 2) - f (stdSimplex.vertex 1) -
      (f (stdSimplex.vertex 2) - f (stdSimplex.vertex 0)) +
      (f (stdSimplex.vertex 1) - f (stdSimplex.vertex 0)) = 0
    ring
  have hmul : ∀ x u v, D x (u * v) = D x u + D (a.comp (x.prodMk u)) v := fun x u v => by
    let f := fun t => ρ (x t) (u t) + ρ (a (x t, u t)) (v t) - ρ (x t) (u t * v t)
    have e : ∀ i, (α (x.comp (d i)) ((u * v).comp (d i)) : ℝ) = α (x.comp (d i)) (u.comp (d i)) +
        α ((a.comp (x.prodMk u)).comp (d i)) (v.comp (d i)) + rise (f ∘ d i) := fun i =>
      hα (x.comp (d i)) (u.comp (d i)) (v.comp (d i))
    refine Int.cast_injective (α := ℝ) ?_
    rw [hD, hD, hD]
    push_cast
    linarith [e 0, e 1, e 2, hr f]
  have hscalars : ∀ x θ, D x (scalars H θ) = 0 := fun x θ => by
    let f := fun t => θ t - ρ (x t) (scalar H (θ t))
    have e : ∀ i, (α (x.comp (d i)) ((scalars H θ).comp (d i)) : ℝ) = rise (f ∘ d i) := fun i =>
      hα' _ (θ.comp (d i))
    refine Int.cast_injective (α := ℝ) ?_
    rw [hD]
    push_cast
    linarith [e 0, e 1, e 2, hr f]
  have hcongr : ∀ x u v, a.comp (x.prodMk u) = a.comp (x.prodMk v) → D x u = D x v :=
      fun x u v huv => by
    obtain ⟨θ, rfl⟩ := h.exists_scalars huv
    rw [← mul_scalars, hmul, hscalars, add_zero]
  choose S hS using h.exists_lift 2
  choose G hG using fun x => h.exists_act (hS (q.comp x))
  have hq : ∀ {n : ℕ} (x : C(stdSimplex ℝ (Fin n), Q)) u, q.comp (a.comp (x.prodMk u)) = q.comp x :=
    fun x u => ContinuousMap.ext fun t => h.proj_act _ _
  let b := fun x => D (S (q.comp x)) (G x)
  have hb : ∀ x u, D x u = b (a.comp (x.prodMk u)) - b x := fun x u => by
    have e := hG (a.comp (x.prodMk u))
    have e' := hmul (S (q.comp x)) (G x) u
    simp only [b]
    rw [hq] at e ⊢
    rw [hG] at e'
    rw [hcongr _ _ (G x * u) (e.trans ?_), e', add_sub_cancel_left]
    refine ContinuousMap.ext fun t => Eq.trans ?_ (h.act_mul _ _ _)
    exact congrArg (fun z => a (z, u t)) (congrArg (fun f => f t) (hG x)).symm
  let β : singularCochain Q ℤ 2 := fun σ => b (toMap σ)
  have hβ : singularCoboundary ℤ (Q × StrongUnitary H) ℤ 1 α' =
      singularCochainMap ℤ ℤ 2 a β - singularCochainMap ℤ ℤ 2 .fst β := funext fun σ =>
    hb (ContinuousMap.fst.comp (toMap σ)) (ContinuousMap.snd.comp (toMap σ))
  let γ := singularCoboundary ℤ Q ℤ 2 β
  have hγ : ∀ x y : C(stdSimplex ℝ (Fin 4), Q), q.comp x = q.comp y → γ (ofMap x) = γ (ofMap y) :=
      fun x y hxy => by
    obtain ⟨u, rfl⟩ := h.exists_act hxy
    have e := singularCoboundary_sq_apply ℤ (Q × StrongUnitary H) ℤ 1 α'
    rw [hβ, map_sub, ← singularCochainMap_singularCoboundary,
      ← singularCochainMap_singularCoboundary] at e
    exact (sub_eq_zero.1 (congrFun e (ofMap (x.prodMk u)))).symm
  choose L hL using h.exists_lift
  have hω : singularCochainMap ℤ ℤ 3 q (fun σ => γ (ofMap (L 3 (toMap σ)))) = γ := funext fun σ =>
    (hγ _ (toMap σ) (hL _ _)).trans (congrArg γ (ofMap_toMap σ))
  refine ⟨⟨fun σ => γ (ofMap (L 3 (toMap σ))), mem_singularCocycles_iff.2 (funext fun σ => ?_)⟩,
    β, α', ρ, hω.symm, hβ, fun x => ?_, hρ, fun x u v w θ huv => ?_⟩
  · have e := singularCoboundary_sq_apply ℤ Q ℤ 2 β
    change singularCoboundary ℤ Q ℤ 3 γ = 0 at e
    rw [← hω, ← singularCochainMap_singularCoboundary] at e
    have e' := congrFun e (ofMap (L 4 (toMap σ)))
    refine Eq.trans (congrArg _ ?_) e'
    exact (congrArg ofMap (hL 4 (toMap σ))).symm
  · let θ : C(stdSimplex ℝ (Fin 2), ℝ) :=
      ⟨fun t => t 1, (continuous_apply (1 : Fin 2)).comp continuous_subtype_val⟩
    have e₁ : scalar H 1 = scalar H 0 := by
      rw [scalar, scalar, AddCircle.coe_period, AddCircle.coe_zero]
    have e₂ : toMap (ofPath ((Path.refl x).prod (StrongUnitary.scalarLoop H))) =
        (ContinuousMap.const _ x).prodMk (scalars H θ) := ContinuousMap.ext (toMap_ofPath _)
    have e₃ : θ (stdSimplex.vertex 0) = 0 := by simp [θ]
    have e₄ : θ (stdSimplex.vertex 1) = 1 := by simp [θ]
    refine Int.cast_injective (α := ℝ) ?_
    change ((α (ContinuousMap.fst.comp (toMap _)) (ContinuousMap.snd.comp (toMap _)) : ℤ) : ℝ) = _
    rw [e₂]
    refine (hα' (.const _ x) θ).trans ?_
    simp only [rise, e₃, e₄, e₁, ContinuousMap.const_apply]
    norm_num
  · have e : a.comp (x.prodMk (scalars H θ)) = x := ContinuousMap.ext fun t => h.act_phase _ _
    have e₁ := hα x u v
    have e₂ := hα x (scalars H θ) w
    rw [huv, e₂, hα', e] at e₁
    have e₃ : ∀ t, u t * v t = scalar H (θ t) * w t := fun t => congrArg (fun f => f t) huv
    have e₄ : ∀ t, scalars H θ t = scalar H (θ t) := fun _ => rfl
    have e₅ : ∀ t, a (x t, scalar H (θ t)) = x t := fun t => h.act_phase _ _
    change (α x u : ℝ) + α (a.comp (x.prodMk u)) v - α x w = _
    simp only [rise, e₃, e₄, e₅] at e₁ ⊢
    linarith

/-- **Every bundle of frames has the cochains of a lifting class**: a cocycle `ω` of the base, a
cochain `β` whose coboundary is the pull-back of `ω`, and a cochain `α` that compares the pull-backs
of `β` along the action and along the projection and is one on the loops of scalars. -/
theorem exists_cochains [Nontrivial H] (h : IsFrameBundle q a) :
    ∃ (ω : singularCocyclesB ℤ Y ℤ 3) (β : singularCochain Q ℤ 2)
      (α : singularCochain (Q × StrongUnitary H) ℤ 1),
      singularCoboundary ℤ Q ℤ 2 β = singularCochainMap ℤ ℤ 3 q ω ∧
      singularCoboundary ℤ (Q × StrongUnitary H) ℤ 1 α =
        singularCochainMap ℤ ℤ 2 a β - singularCochainMap ℤ ℤ 2 .fst β ∧
      ∀ x : Q, α (ofPath ((Path.refl x).prod (StrongUnitary.scalarLoop H))) = 1 :=
  have ⟨ω, β, α, _, hβ, hα, h₁, _⟩ := h.exists_cochains_phase
  ⟨ω, β, α, hβ, hα, h₁⟩

end IsFrameBundle

end Supplements

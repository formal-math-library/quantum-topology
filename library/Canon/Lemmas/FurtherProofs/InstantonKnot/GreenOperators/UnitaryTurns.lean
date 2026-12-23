/-
Isometries of the values for operators over a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Adjoint
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LiftedBorders

/-!
# Unitary turns

Isometries of the values of paths carry an operator `1 + b R` to an operator with another term, if
they commute with the inverse of `R` up to a bounded term.  We compute the new term, also for the
adjoint operator.  If the isometries are joined to the identity, the terms are a path, and static
limits and operators with clocks stay invertible along it.

## Main definitions

* `FurtherProofs.InstantonKnot.unitaryTerm γ c b`: the term after the isometries `γ`.
* `FurtherProofs.InstantonKnot.unitaryLimit g β`: the limit of such a term.
* `FurtherProofs.InstantonKnot.IsUnitaryPath`: isometries which come to rest and are joined to the
  identity.

## Main results

* `FurtherProofs.InstantonKnot.IsTurn.greenOperator_unitaryTerm`: **the values of turned
  operators.**
* `FurtherProofs.InstantonKnot.IsTurn.adjoint_of_norm_eq`,
  `FurtherProofs.InstantonKnot.adjointTerm_unitaryTerm`: the adjoint operators.
* `FurtherProofs.InstantonKnot.IsTurn.isInvertible_borderedBy`: operators with clocks.
* `FurtherProofs.InstantonKnot.IsUnitaryPath.isPath_unitaryTerm`: **the path of terms.**
-/

open ContinuousLinearMap (adjoint)
open Filter MeasureTheory
open FloerAnalysis (fibreMul coeFn_fibreMul)
open scoped BoundedContinuousFunction RealInnerProductSpace Topology
open private fibreMul_fibreMul from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedValues

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}

/-- The isometries `γ` of the values are turns which move and come to rest at `g₀` and `g₁`.  They
are joined to the identity, and so are their limits. -/
structure IsUnitaryPath (R : PathOperator H) (γ c : unitInterval → ℝ →ᵇ H →L[ℝ] H)
    (g₀ g₁ : unitInterval → (H →L[ℝ] H) × (H →L[ℝ] H)) : Prop where
  isTurnPath : IsTurnPath 1 R γ c g₀ g₁
  isTurnPath_atBot : IsTurnPath 1 R (fun r => .const ℝ (g₀ r).1) (fun r => .const ℝ (g₀ r).2) g₀ g₀
  isTurnPath_atTop : IsTurnPath 1 R (fun r => .const ℝ (g₁ r).1) (fun r => .const ℝ (g₁ r).2) g₁ g₁
  norm_apply (r : unitInterval) (t : ℝ) (x : H) : ‖γ r t x‖ = ‖x‖

section Limits

variable {γ c : unitInterval → ℝ →ᵇ H →L[ℝ] H}
  {g₀ g₁ : unitInterval → (H →L[ℝ] H) × (H →L[ℝ] H)}

/-- Limits of isometries. -/
private theorem norm_fst_of_tendsto {l : Filter ℝ} [l.NeBot] {f : ℝ → (H →L[ℝ] H) × (H →L[ℝ] H)}
    {g : (H →L[ℝ] H) × (H →L[ℝ] H)} (hf : Tendsto f l (𝓝 g)) (h : ∀ t x, ‖(f t).1 x‖ = ‖x‖)
    (x : H) : ‖g.1 x‖ = ‖x‖ := by
  have h1 : Continuous fun p : (H →L[ℝ] H) × (H →L[ℝ] H) => ‖p.1 x‖ := by fun_prop
  exact tendsto_nhds_unique ((h1.tendsto g).comp hf)
    (tendsto_const_nhds.congr fun t => (h t x).symm)

/-- The limits at the beginning of the time. -/
theorem IsUnitaryPath.limit_atBot (h : IsUnitaryPath R γ c g₀ g₁) :
    IsUnitaryPath R (fun r => .const ℝ (g₀ r).1) (fun r => .const ℝ (g₀ r).2) g₀ g₀ :=
  ⟨h.isTurnPath_atBot, h.isTurnPath_atBot, h.isTurnPath_atBot, fun r _ =>
    norm_fst_of_tendsto (h.isTurnPath.tendsto_atBot r) fun _ => h.norm_apply r _⟩

/-- The limits at the end of the time. -/
theorem IsUnitaryPath.limit_atTop (h : IsUnitaryPath R γ c g₀ g₁) :
    IsUnitaryPath R (fun r => .const ℝ (g₁ r).1) (fun r => .const ℝ (g₁ r).2) g₁ g₁ :=
  ⟨h.isTurnPath_atTop, h.isTurnPath_atTop, h.isTurnPath_atTop, fun r _ =>
    norm_fst_of_tendsto (h.isTurnPath.tendsto_atTop r) fun _ => h.norm_apply r _⟩

end Limits

variable [CompleteSpace H] {γ c b : ℝ →ᵇ H →L[ℝ] H}

/-- The term of the operator `1 + b R` after the isometries `γ` of the values with the term `c`. -/
def unitaryTerm (γ c b : ℝ →ᵇ H →L[ℝ] H) : ℝ →ᵇ H →L[ℝ] H := adjointTerm γ * (c + b * γ)

/-- The static term `β` after the isometry `g.1` of the values with the term `g.2`. -/
def unitaryLimit (g : (H →L[ℝ] H) × (H →L[ℝ] H)) (β : H →L[ℝ] H) : H →L[ℝ] H :=
  adjoint g.1 ∘L (g.2 + β ∘L g.1)

private theorem unitaryTerm_id : unitaryTerm (.const ℝ (.id ℝ H)) 0 b = b := by
  have h1 : adjointTerm (.const ℝ (.id ℝ H)) = 1 :=
    BoundedContinuousFunction.ext fun t => ContinuousLinearMap.adjoint_id
  have h2 : (.const ℝ (.id ℝ H) : ℝ →ᵇ H →L[ℝ] H) = 1 := rfl
  rw [unitaryTerm, h1, h2, zero_add, one_mul, mul_one]

private theorem adjointTerm_adjointTerm : adjointTerm (adjointTerm b) = b :=
  BoundedContinuousFunction.ext fun t => ContinuousLinearMap.adjoint_adjoint (b t)

private theorem adjointTerm_mul : adjointTerm (b * c) = adjointTerm c * adjointTerm b :=
  BoundedContinuousFunction.ext fun t => ContinuousLinearMap.adjoint_comp (b t) (c t)

private theorem adjointTerm_neg : adjointTerm (-b) = -adjointTerm b :=
  BoundedContinuousFunction.ext fun t => map_neg adjoint (b t)

private theorem adjointTerm_add : adjointTerm (b + c) = adjointTerm b + adjointTerm c :=
  BoundedContinuousFunction.ext fun t => map_add adjoint (b t) (c t)

/-- Commutators with adjoint operators. -/
private theorem comm_adjoint (h : ∀ f, fibreMul volume 2 γ (R f) =
      R (fibreMul volume 2 γ f + fibreMul volume 2 c (R f))) (f : SquarePaths H) :
    fibreMul volume 2 (adjointTerm γ) (adjoint R f) =
      adjoint R (fibreMul volume 2 (adjointTerm γ) f +
        fibreMul volume 2 (-adjointTerm c) (adjoint R f)) := by
  refine ext_inner_right ℝ fun g => ?_
  rw [map_neg, neg_apply, ← adjoint_fibreMul, ← adjoint_fibreMul,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, inner_add_left, inner_neg_left,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, h g, map_add, inner_add_right, add_neg_cancel_right]

section Isometry

variable (h : IsTurn R γ c) (hγ : ∀ t x, ‖γ t x‖ = ‖x‖)
include hγ

private theorem adjointTerm_mul_self : adjointTerm γ * γ = 1 :=
  BoundedContinuousFunction.ext fun t => (γ t).norm_map_iff_adjoint_comp_self.1 (hγ t)

/-- **The adjoint of a turned operator.** -/
theorem adjointTerm_unitaryTerm : adjointTerm (unitaryTerm γ c b) =
    unitaryTerm γ (γ * adjointTerm c * γ) (adjointTerm b) := by
  rw [unitaryTerm, unitaryTerm, adjointTerm_mul, adjointTerm_add, adjointTerm_mul,
    adjointTerm_adjointTerm, mul_add, mul_assoc γ, ← mul_assoc (adjointTerm γ),
    adjointTerm_mul_self hγ, one_mul, add_mul, mul_assoc]

include h

/-- The adjoint isometries are the inverse ones. -/
theorem IsTurn.mul_adjointTerm : γ * adjointTerm γ = 1 := by
  obtain ⟨γ', -, h1, -⟩ := h.exists_inverse
  have h2 : γ * γ' = 1 := BoundedContinuousFunction.ext h1
  rw [← left_inv_eq_right_inv (adjointTerm_mul_self hγ) h2] at h2
  exact h2

/-- Isometries of the values are **turns for the adjoint operator**. -/
theorem IsTurn.adjoint_of_norm_eq : IsTurn (adjoint R) γ (γ * adjointTerm c * γ) := by
  have h0 := adjointTerm_mul_self hγ
  have h0' := h.mul_adjointTerm hγ
  obtain ⟨γ', c', h1, -, h3, h4⟩ := h.exists_inverse
  obtain rfl : γ' = adjointTerm γ :=
    (left_inv_eq_right_inv h0 (BoundedContinuousFunction.ext h1 : γ * γ' = 1)).symm
  have h5 : γ * c' + c * adjointTerm γ = 0 := BoundedContinuousFunction.ext h3
  have h6 : γ * adjointTerm c * γ = -adjointTerm c' := by
    have h7 : c' = -(adjointTerm γ * (c * adjointTerm γ)) := by
      rw [← mul_neg, ← eq_neg_of_add_eq_zero_left h5, ← mul_assoc, h0, one_mul]
    rw [h7, adjointTerm_neg, adjointTerm_mul, adjointTerm_mul, adjointTerm_adjointTerm, neg_neg]
  refine ⟨fun f => ?_, adjointTerm γ, -adjointTerm c, h1, DFunLike.congr_fun h0, ?_,
    comm_adjoint h.comm⟩
  · have h7 := comm_adjoint h4 f
    rwa [adjointTerm_adjointTerm, ← h6] at h7
  · have h7 : γ * -adjointTerm c + γ * adjointTerm c * γ * adjointTerm γ = 0 := by
      rw [mul_assoc _ γ, h0', mul_one, mul_neg, neg_add_cancel]
    exact DFunLike.congr_fun h7

/-- Turned operators are conjugate to the operators themselves. -/
theorem IsTurn.comp_unitaryTerm : fibreMul volume 2 γ ∘L greenOperator R (unitaryTerm γ c b) =
    greenOperator R b ∘L turnUnknowns R γ c := by
  have h1 : γ * unitaryTerm γ c b = c + b * γ := by
    rw [unitaryTerm, ← mul_assoc, h.mul_adjointTerm hγ, one_mul]
  exact h.comp_greenOperator (DFunLike.congr_fun h1)

/-- **The values of turned operators.** -/
theorem IsTurn.greenOperator_unitaryTerm {f x x' y y' : SquarePaths H} (hf : R f = x')
    (hx : fibreMul volume 2 γ x' = x) (hy : ∀ f, R f = x → greenOperator R b f = y)
    (hy' : fibreMul volume 2 γ y' = y) : greenOperator R (unitaryTerm γ c b) f = y' :=
  h.isInvertible_fibreMul.injective ((DFunLike.congr_fun (h.comp_unitaryTerm hγ) f).trans
    ((hy _ ((h.apply_turnUnknowns f).trans ((congrArg _ hf).trans hx))).trans hy'.symm))

omit h hγ [CompleteSpace H] in
private theorem isInvertible_of_comp {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {S : E →L[ℝ] F} {S' : E' →L[ℝ] F'} {a : F' →L[ℝ] F}
    {u : E' →L[ℝ] E} (ha : a.IsInvertible) (hS : S.IsInvertible) (hu : u.IsInvertible)
    (h : a ∘L S' = S ∘L u) : S'.IsInvertible := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨S, rfl⟩ := hS
  obtain ⟨u, rfl⟩ := hu
  exact ⟨(u.trans S).trans a.symm, ContinuousLinearMap.ext fun x =>
    a.symm_apply_eq.2 (DFunLike.congr_fun h x).symm⟩

omit h [CompleteSpace H] in
private theorem inner_fibreMul (f g : SquarePaths H) :
    ⟪fibreMul volume 2 γ f, fibreMul volume 2 γ g⟫ = ⟪f, g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fibreMul γ f, coeFn_fibreMul γ g] with t h1 h2
  rw [h1, h2]
  exact LinearIsometry.inner_map_map ⟨(γ t).toLinearMap, hγ t⟩ _ _

/-- **Turned operators with clocks** are invertible. -/
theorem IsTurn.isInvertible_borderedBy {n : ℕ} {W W' : Fin n → SquarePaths H}
    (hW : ∀ i, fibreMul volume 2 γ (W' i) = W i)
    (hb : (borderedBy (p := 0) (greenOperator R b) ![] (fun i => innerSL ℝ (W i) ∘L R)
      0).IsInvertible) :
    (borderedBy (p := 0) (greenOperator R (unitaryTerm γ c b)) ![]
      (fun i => innerSL ℝ (W' i) ∘L R) 0).IsInvertible := by
  refine isInvertible_of_comp (h.isInvertible_fibreMul.prodMap (isInvertible_id _)) hb
    (h.isInvertible_turnUnknowns.prodMap (isInvertible_id _))
      (ContinuousLinearMap.ext fun x => Prod.ext ?_ ?_)
  · change fibreMul volume 2 γ (greenOperator R (unitaryTerm γ c b) x.1 + 0) =
      greenOperator R b (turnUnknowns R γ c x.1) + 0
    rw [add_zero, add_zero]
    exact DFunLike.congr_fun (h.comp_unitaryTerm hγ) x.1
  · change (fun i => ⟪W' i, R x.1⟫) + _ = (fun i => ⟪W i, R (turnUnknowns R γ c x.1)⟫) + _
    refine congrArg (· + _) (funext fun i => ?_)
    rw [h.apply_turnUnknowns, ← hW, inner_fibreMul hγ]

end Isometry

namespace IsUnitaryPath

variable {γ c : unitInterval → ℝ →ᵇ H →L[ℝ] H}
  {g₀ g₁ : unitInterval → (H →L[ℝ] H) × (H →L[ℝ] H)} (h : IsUnitaryPath R γ c g₀ g₁)
include h

private theorem continuous_adjointTerm : Continuous fun r => adjointTerm (γ r) :=
  (BoundedContinuousFunction.continuous_comp _).comp h.isTurnPath.continuous

/-- Paths before the isometries, as clocks, depend continuously on them. -/
theorem continuous_of_fibreMul_eq {f : SquarePaths H} {f' : unitInterval → SquarePaths H}
    (hf : ∀ r, fibreMul volume 2 (γ r) (f' r) = f) : Continuous f' := by
  have h1 (r : unitInterval) : f' r = fibreMul volume 2 (adjointTerm (γ r)) f := by
    rw [← hf r]
    exact (fibreMul_fibreMul (DFunLike.congr_fun (adjointTerm_mul_self (h.norm_apply r))) _).symm
  rw [funext h1]
  exact ((fibreMul volume 2).continuous.comp h.continuous_adjointTerm).clm_apply continuous_const

private theorem continuous_unitaryTerm (b : ℝ →ᵇ H →L[ℝ] H) :
    Continuous fun r => unitaryTerm (γ r) (c r) b :=
  h.continuous_adjointTerm.mul (h.isTurnPath.continuous_term.add
    (continuous_const.mul h.isTurnPath.continuous))

private theorem unitaryTerm_zero (b : ℝ →ᵇ H →L[ℝ] H) : unitaryTerm (γ 0) (c 0) b = b := by
  rw [h.isTurnPath.apply_zero, h.isTurnPath.term_zero, unitaryTerm_id]

omit h in
private theorem tendsto_unitaryTerm {l : Filter ℝ} {γ c b : ℝ →ᵇ H →L[ℝ] H}
    {g : (H →L[ℝ] H) × (H →L[ℝ] H)} {β : H →L[ℝ] H} (hγ : Tendsto (fun t => (γ t, c t)) l (𝓝 g))
    (hb : Tendsto b l (𝓝 β)) : Tendsto (unitaryTerm γ c b) l (𝓝 (unitaryLimit g β)) := by
  have h1 := (continuous_fst.tendsto _).comp hγ
  have h2 := (continuous_snd.tendsto _).comp hγ
  exact ((adjoint (𝕜 := ℝ) (E := H) (F := H)).continuous.tendsto g.1 |>.comp h1).mul
    (h2.add (hb.mul h1))

omit h in
/-- The limits of static terms. -/
private theorem isPath_unitaryLimit {g : unitInterval → (H →L[ℝ] H) × (H →L[ℝ] H)}
    (h : IsUnitaryPath R (fun r => .const ℝ (g r).1) (fun r => .const ℝ (g r).2) g g)
    {β : H →L[ℝ] H} (hβ : (greenOperator R (.const ℝ β)).IsInvertible) :
    Continuous (fun r => unitaryLimit (g r) β) ∧ unitaryLimit (g 0) β = β ∧
      ∀ r, (greenOperator R (.const ℝ (unitaryLimit (g r) β))).IsInvertible :=
  ⟨(continuous_eval_const (F := ℝ →ᵇ H →L[ℝ] H) 0).comp (h.continuous_unitaryTerm (.const ℝ β)),
    DFunLike.congr_fun (h.unitaryTerm_zero (.const ℝ β)) 0, fun r =>
      isInvertible_of_comp (h.isTurnPath.isTurn r).isInvertible_fibreMul hβ
        (h.isTurnPath.isTurn r).isInvertible_turnUnknowns
          ((h.isTurnPath.isTurn r).comp_unitaryTerm (b := .const ℝ β) (h.norm_apply r))⟩

/-- **The path of terms**, which begins at `b`, and its static limits. -/
theorem isPath_unitaryTerm {b : ℝ →ᵇ H →L[ℝ] H} {β₀ β₁ : H →L[ℝ] H} (h₀ : Tendsto b atBot (𝓝 β₀))
    (h₁ : Tendsto b atTop (𝓝 β₁)) (hβ₀ : (greenOperator R (.const ℝ β₀)).IsInvertible)
    (hβ₁ : (greenOperator R (.const ℝ β₁)).IsInvertible) :
    (Continuous (fun r => unitaryTerm (γ r) (c r) b) ∧
      Continuous (fun r => unitaryLimit (g₀ r) β₀) ∧ Continuous fun r => unitaryLimit (g₁ r) β₁) ∧
    (unitaryTerm (γ 0) (c 0) b = b ∧ unitaryLimit (g₀ 0) β₀ = β₀ ∧ unitaryLimit (g₁ 0) β₁ = β₁) ∧
    ∀ r, (Tendsto (unitaryTerm (γ r) (c r) b) atBot (𝓝 (unitaryLimit (g₀ r) β₀)) ∧
      Tendsto (unitaryTerm (γ r) (c r) b) atTop (𝓝 (unitaryLimit (g₁ r) β₁))) ∧
      (greenOperator R (.const ℝ (unitaryLimit (g₀ r) β₀))).IsInvertible ∧
      (greenOperator R (.const ℝ (unitaryLimit (g₁ r) β₁))).IsInvertible := by
  have a₀ := h.isTurnPath.tendsto_atBot
  have a₁ := h.isTurnPath.tendsto_atTop
  simp only [one_mul] at a₀ a₁
  obtain ⟨b1, b2, b3⟩ := isPath_unitaryLimit h.limit_atBot hβ₀
  obtain ⟨d1, d2, d3⟩ := isPath_unitaryLimit h.limit_atTop hβ₁
  exact ⟨⟨h.continuous_unitaryTerm b, b1, d1⟩, ⟨h.unitaryTerm_zero b, b2, d2⟩, fun r =>
    ⟨⟨tendsto_unitaryTerm (a₀ r) h₀, tendsto_unitaryTerm (a₁ r) h₁⟩, b3 r, d3 r⟩⟩

end IsUnitaryPath

end FurtherProofs.InstantonKnot

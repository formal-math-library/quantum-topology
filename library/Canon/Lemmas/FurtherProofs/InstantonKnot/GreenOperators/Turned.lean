/-
Operators over a line whose unknowns and values are turned.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Sum
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.UnitaryTurns
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Turned operators over a line

Let `R` be the inverse of an operator `d/dt + A` over the line, and let a path of invertible
operators `U` of the values commute with `d/dt + A` up to a bounded term `B`.  Then the operator
`d/dt + A + b` becomes such an operator with the term `(U b - B) U⁻¹` if its unknowns and its values
are turned by `U`.  Coherent signs do not change if `U` is joined to the identity.

The conditions `IsTurn` and `IsTurnPath` are those of `GreenOperators.TurnedValues`, for the values
of the units `U`.

The terms `turnedTerm` and `turnedLimit` are for all units `U`.  Those of
`GreenOperators.UnitaryTurns`, `pulledTerm` and `pulledLimit`, are for isometries `γ`, with the term
`γ* (c + b γ)`.

## Main definitions

* `FurtherProofs.InstantonKnot.turnedTerm U B b`: the term `(U b - B) U⁻¹`.
* `FurtherProofs.InstantonKnot.turned R U B S`: the turned operator.

## Main result

* `FurtherProofs.InstantonKnot.IsGreenLine.exists_turned_kept`: **coherent signs of turned
  operators.**
-/

open scoped ContDiff Topology BoundedContinuousFunction
open Set Filter MeasureTheory
open FurtherProofs.PropertyP
open FloerAnalysis (fibreMul coeFn_fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}

theorem fibreMul_mul (b b' : ℝ →ᵇ H →L[ℝ] H) (f : SquarePaths H) :
    fibreMul volume 2 (b * b') f = fibreMul volume 2 b (fibreMul volume 2 b' f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul (b * b') f, coeFn_fibreMul b (fibreMul volume 2 b' f),
    coeFn_fibreMul b' f] with t h1 h2 h3
  rw [h1, h2, h3]
  rfl

theorem fibreMul_one (f : SquarePaths H) :
    fibreMul volume 2 (1 : ℝ →ᵇ H →L[ℝ] H) f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul (1 : ℝ →ᵇ H →L[ℝ] H) f] with t h1
  rw [h1]
  rfl

/-- The operator `R⁻¹ U R` on the unknowns, for a path `U` with the term `B`. -/
def turnedUnknowns (R : PathOperator H) (U : (ℝ →ᵇ H →L[ℝ] H)ˣ) (B : ℝ →ᵇ H →L[ℝ] H) :
    PathOperator H :=
  fibreMul volume 2 U.1 + fibreMul volume 2 B ∘L R

/-- The term of an operator which is turned by units. -/
def turnedTerm (U : (ℝ →ᵇ H →L[ℝ] H)ˣ) (B b : ℝ →ᵇ H →L[ℝ] H) : ℝ →ᵇ H →L[ℝ] H :=
  (U.1 * b - B) * U⁻¹.1

/-- The operator `S` with turned unknowns and values. -/
def turned (R : PathOperator H) (U : (ℝ →ᵇ H →L[ℝ] H)ˣ) (B : ℝ →ᵇ H →L[ℝ] H) {p q : ℕ}
    (S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)) :
    SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ) :=
  (fibreMul volume 2 U.1).prodMap (.id ℝ _) ∘L S ∘L
    (turnedUnknowns R U⁻¹ (-(U⁻¹.1 * B * U⁻¹.1))).prodMap (.id ℝ _)

variable {U : (ℝ →ᵇ H →L[ℝ] H)ˣ} {B b : ℝ →ᵇ H →L[ℝ] H}

theorem turnedUnknowns_apply (f : SquarePaths H) : turnedUnknowns R U B f =
    fibreMul volume 2 U.1 f + fibreMul volume 2 B (R f) := rfl

private theorem fibreMul_neg (f : SquarePaths H) :
    fibreMul volume 2 (-b) f = -fibreMul volume 2 b f := by
  rw [map_neg, neg_apply]

private theorem fibreMul_sub (b' : ℝ →ᵇ H →L[ℝ] H) (f : SquarePaths H) :
    fibreMul volume 2 (b - b') f = fibreMul volume 2 b f - fibreMul volume 2 b' f := by
  rw [map_sub, sub_apply]

/-- The values are turned. -/
def turnValues (U : (ℝ →ᵇ H →L[ℝ] H)ˣ) : SquarePaths H ≃L[ℝ] SquarePaths H :=
  .equivOfInverse (fibreMul volume 2 U.1) (fibreMul volume 2 U⁻¹.1)
    (fun f => by rw [← fibreMul_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, fibreMul_one])
    fun f => by rw [← fibreMul_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, fibreMul_one]

namespace IsTurn

variable (h : IsTurn R U.1 B)

include h

theorem apply_turnedUnknowns (f : SquarePaths H) :
    R (turnedUnknowns R U B f) = fibreMul volume 2 U.1 (R f) := (h.comm f).symm

theorem comm_inv (f : SquarePaths H) : R (turnedUnknowns R U⁻¹ (-(U⁻¹.1 * B * U⁻¹.1)) f) =
    fibreMul volume 2 U⁻¹.1 (R f) := by
  obtain ⟨γ, c, h1, -, h2, h3⟩ := h.exists_inverse
  have h4 : U.1 * γ = 1 := DFunLike.ext _ _ fun t => h1 t
  obtain rfl : U⁻¹.1 = γ := left_inv_eq_right_inv U.inv_mul h4
  have h5 : U.1 * c + B * U⁻¹.1 = 0 := DFunLike.ext _ _ fun t => h2 t
  have h6 : c = -(U⁻¹.1 * B * U⁻¹.1) := by
    rw [← Units.inv_mul_cancel_left U c, eq_neg_of_add_eq_zero_left h5, mul_neg, mul_assoc]
  rw [← h6]
  exact (h3 f).symm

theorem inv : IsTurn R U⁻¹.1 (-(U⁻¹.1 * B * U⁻¹.1)) where
  comm f := (h.comm_inv f).symm
  exists_inverse := by
    have h1 : U⁻¹.1 * B + -(U⁻¹.1 * B * U⁻¹.1) * U.1 = 0 := by
      rw [neg_mul, Units.inv_mul_cancel_right, add_neg_cancel]
    have h2 (t : ℝ) := DFunLike.congr_fun U.inv_mul t
    have h3 (t : ℝ) := DFunLike.congr_fun U.mul_inv t
    have h4 (t : ℝ) := DFunLike.congr_fun h1 t
    exact ⟨U.1, B, h2, h3, h4, h.comm⟩

theorem turnedUnknowns_inv (f : SquarePaths H) :
    turnedUnknowns R U⁻¹ (-(U⁻¹.1 * B * U⁻¹.1)) (turnedUnknowns R U B f) = f := by
  rw [turnedUnknowns_apply (U := U⁻¹), h.apply_turnedUnknowns, turnedUnknowns_apply, map_add,
    ← fibreMul_mul, ← fibreMul_mul, ← fibreMul_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    fibreMul_one, neg_mul, mul_assoc, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    mul_one, fibreMul_neg, add_neg_cancel_right]

theorem inv_turnedUnknowns (f : SquarePaths H) :
    turnedUnknowns R U B (turnedUnknowns R U⁻¹ (-(U⁻¹.1 * B * U⁻¹.1)) f) = f := by
  have h1 := h.inv.turnedUnknowns_inv f
  have h2 : -(U⁻¹⁻¹.1 * -(U⁻¹.1 * B * U⁻¹.1) * U⁻¹⁻¹.1) = B := by
    simp [mul_assoc]
  rwa [h2, inv_inv] at h1

/-- A turned operator has the turned term. -/
theorem greenOperator_turnedTerm (b : ℝ →ᵇ H →L[ℝ] H) :
    fibreMul volume 2 U.1 ∘L greenOperator R b ∘L
      turnedUnknowns R U⁻¹ (-(U⁻¹.1 * B * U⁻¹.1)) = greenOperator R (turnedTerm U B b) := by
  refine ContinuousLinearMap.ext fun g => ?_
  obtain ⟨f, rfl⟩ : ∃ f, turnedUnknowns R U B f = g := ⟨_, h.inv_turnedUnknowns g⟩
  change fibreMul volume 2 U.1 (greenOperator R b (turnedUnknowns R U⁻¹ (-(U⁻¹.1 * B * U⁻¹.1))
    (turnedUnknowns R U B f))) = turnedUnknowns R U B f +
      fibreMul volume 2 (turnedTerm U B b) (R (turnedUnknowns R U B f))
  rw [h.turnedUnknowns_inv, h.apply_turnedUnknowns, ← fibreMul_mul, turnedTerm, mul_assoc,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, fibreMul_sub, fibreMul_mul,
    turnedUnknowns_apply]
  change fibreMul volume 2 U.1 (f + fibreMul volume 2 b (R f)) = _
  rw [map_add]
  abel

/-- The operator `R⁻¹ U R` on the unknowns is invertible. -/
def unknowns : SquarePaths H ≃L[ℝ] SquarePaths H :=
  .equivOfInverse (turnedUnknowns R U B) (turnedUnknowns R U⁻¹ (-(U⁻¹.1 * B * U⁻¹.1)))
    h.turnedUnknowns_inv h.inv_turnedUnknowns

/-- Turned operators are carried by isomorphisms of the unknowns and of the values. -/
theorem carried_eq_turned {p q : ℕ}
    (S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)) :
    carried h.unknowns (turnValues U) S = turned R U B S := rfl

theorem isInvertible_turned {p q : ℕ}
    {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)} (hS : S.IsInvertible) :
    (turned R U B S).IsInvertible := by
  rw [← h.carried_eq_turned]
  exact isInvertible_carried hS

/-- Operators with the turned term are invertible. -/
theorem isInvertible_turnedTerm (hb : (greenOperator R b).IsInvertible) :
    (greenOperator R (turnedTerm U B b)).IsInvertible := by
  rw [← h.greenOperator_turnedTerm]
  exact .comp ⟨turnValues U, rfl⟩ (hb.comp ⟨h.unknowns.symm, rfl⟩)

end IsTurn

theorem corner_turned {p q : ℕ}
    (S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)) :
    corner (turned R U B S) = fibreMul volume 2 U.1 ∘L corner S ∘L
      turnedUnknowns R U⁻¹ (-(U⁻¹.1 * B * U⁻¹.1)) := by
  ext f
  simp [turned]

theorem turned_one {p q : ℕ}
    (S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)) : turned R 1 0 S = S := by
  have h1 : fibreMul (volume : Measure ℝ) 2 (1 : ℝ →ᵇ H →L[ℝ] H) = .id ℝ _ :=
    ContinuousLinearMap.ext fibreMul_one
  rw [turned, turnedUnknowns, inv_one, Units.val_one, mul_zero, zero_mul, neg_zero, map_zero,
    ContinuousLinearMap.zero_comp, add_zero, h1]
  rfl

theorem continuous_turned {Z : Type*} [TopologicalSpace Z] {U : Z → (ℝ →ᵇ H →L[ℝ] H)ˣ}
    {B : Z → ℝ →ᵇ H →L[ℝ] H} (hU : Continuous U) (hB : Continuous B) {p q : ℕ}
    (S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)) :
    Continuous fun z => turned R (U z) (B z) S := by
  have h1 := Units.continuous_val.comp hU
  have h2 := Units.continuous_val.comp hU.inv
  have h3 {b : Z → ℝ →ᵇ H →L[ℝ] H} (hb : Continuous b) :
      Continuous fun z => fibreMul (volume : Measure ℝ) 2 (b z) :=
    (fibreMul volume 2).continuous.comp hb
  exact ((h3 h1).prod_mapL ℝ continuous_const).clm_comp (continuous_const.clm_comp
    (((h3 h2).add ((h3 ((h2.mul hB).mul h2).neg).clm_comp continuous_const)).prod_mapL ℝ
      continuous_const))

/-- The term of a static operator which is turned by a unit. -/
def turnedLimit (u : (H →L[ℝ] H)ˣ) (c β : H →L[ℝ] H) : H →L[ℝ] H := (u.1 * β - c) * u⁻¹.1

/-- A constant path of invertible operators. -/
def constTurn (u : (H →L[ℝ] H)ˣ) : (ℝ →ᵇ H →L[ℝ] H)ˣ where
  val := .const ℝ u.1
  inv := .const ℝ u⁻¹.1
  val_inv := by
    ext1 t
    exact u.mul_inv
  inv_val := by
    ext1 t
    exact u.inv_mul

theorem turnedTerm_constTurn (u : (H →L[ℝ] H)ˣ) (c β : H →L[ℝ] H) :
    turnedTerm (constTurn u) (.const ℝ c) (.const ℝ β) = .const ℝ (turnedLimit u c β) := by
  ext1 t
  rfl

namespace IsTurnPath

variable {σ : ℝ} {u₀ u₁ : unitInterval → (H →L[ℝ] H)ˣ} {c₀ c₁ : unitInterval → H →L[ℝ] H}
  {U : unitInterval → (ℝ →ᵇ H →L[ℝ] H)ˣ} {B : unitInterval → ℝ →ᵇ H →L[ℝ] H}
  (h : IsTurnPath σ R (fun z => (U z).1) B (fun z => ((u₀ z).1, c₀ z)) fun z => ((u₁ z).1, c₁ z))

include h

theorem continuous_turn [CompleteSpace H] : Continuous U := by
  have h1 : Topology.IsOpenEmbedding
      (Units.val : (ℝ →ᵇ H →L[ℝ] H)ˣ → ℝ →ᵇ H →L[ℝ] H) := Units.isOpenEmbedding_val
  exact h1.toIsEmbedding.continuous_iff.2 h.continuous

theorem turn_zero : U 0 = 1 := Units.ext h.apply_zero

theorem tendsto_turn_atBot (z : unitInterval) :
    Tendsto (fun t => (U z).1 (σ * t)) atBot (𝓝 (u₀ z).1) :=
  (continuous_fst.tendsto ((u₀ z).1, c₀ z)).comp (h.tendsto_atBot z)

theorem tendsto_turn_atTop (z : unitInterval) :
    Tendsto (fun t => (U z).1 (σ * t)) atTop (𝓝 (u₁ z).1) :=
  (continuous_fst.tendsto ((u₁ z).1, c₁ z)).comp (h.tendsto_atTop z)

theorem tendsto_term_atBot (z : unitInterval) :
    Tendsto (fun t => B z (σ * t)) atBot (𝓝 (c₀ z)) :=
  (continuous_snd.tendsto ((u₀ z).1, c₀ z)).comp (h.tendsto_atBot z)

theorem tendsto_term_atTop (z : unitInterval) :
    Tendsto (fun t => B z (σ * t)) atTop (𝓝 (c₁ z)) :=
  (continuous_snd.tendsto ((u₁ z).1, c₁ z)).comp (h.tendsto_atTop z)

end IsTurnPath

variable [CompleteSpace H] {σ : ℝ}

/-- The limits of the terms of turned operators. -/
private theorem tendsto_turnedTerm {l : Filter ℝ} {b : ℝ →ᵇ H →L[ℝ] H} {u : (H →L[ℝ] H)ˣ}
    {c β : H →L[ℝ] H} (hU : Tendsto (fun t => U.1 (σ * t)) l (𝓝 u.1))
    (hB : Tendsto (fun t => B (σ * t)) l (𝓝 c)) (hb : Tendsto (fun t => b (σ * t)) l (𝓝 β)) :
    Tendsto (fun t => turnedTerm U B b (σ * t)) l (𝓝 (turnedLimit u c β)) := by
  refine ((hU.mul hb).sub hB).mul ?_
  have h1 := (NormedRing.inverse_continuousAt u).tendsto.comp hU
  rw [Ring.inverse_unit] at h1
  refine h1.congr fun t => ?_
  have h2 (b b' : ℝ →ᵇ H →L[ℝ] H) (h : b * b' = 1) : b (σ * t) * b' (σ * t) = 1 :=
    DFunLike.congr_fun h (σ * t)
  exact Ring.inverse_unit ⟨U.1 (σ * t), U⁻¹.1 (σ * t), h2 _ _ U.mul_inv, h2 _ _ U.inv_mul⟩

/-- The limits of turned operators. -/
private theorem IsTurn.comp_comp_mem (h : IsTurn R U.1 B) {u₀ u₁ : (H →L[ℝ] H)ˣ}
    {c₀ c₁ β₀ β₁ : H →L[ℝ] H} {T : PathOperator H} (hT : T ∈ greenHull σ R β₀ β₁)
    (h1 : Tendsto (fun t => U.1 (σ * t)) atBot (𝓝 u₀.1))
    (h2 : Tendsto (fun t => U.1 (σ * t)) atTop (𝓝 u₁.1))
    (h3 : Tendsto (fun t => B (σ * t)) atBot (𝓝 c₀))
    (h4 : Tendsto (fun t => B (σ * t)) atTop (𝓝 c₁)) :
    (turnValues U).toContinuousLinearMap ∘L T ∘L h.unknowns.symm.toContinuousLinearMap ∈
      greenHull σ R (turnedLimit u₀ c₀ β₀) (turnedLimit u₁ c₁ β₁) := by
  obtain ⟨_, ⟨b, hb₀, hb₁, rfl⟩, hK⟩ := hT
  refine ⟨_, ⟨turnedTerm U B b, tendsto_turnedTerm h1 h3 hb₀, tendsto_turnedTerm h2 h4 hb₁, rfl⟩,
    ?_⟩
  have h5 := comp_mem_approximable (fibreMul volume 2 U.1)
    (mem_approximable_comp hK (turnedUnknowns R U⁻¹ (-(U⁻¹.1 * B * U⁻¹.1))))
  rwa [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, h.greenOperator_turnedTerm]
    at h5

theorem IsTurnPath.corner_turned_mem {u₀ u₁ : unitInterval → (H →L[ℝ] H)ˣ}
    {c₀ c₁ : unitInterval → H →L[ℝ] H} {U : unitInterval → (ℝ →ᵇ H →L[ℝ] H)ˣ}
    {B : unitInterval → ℝ →ᵇ H →L[ℝ] H}
    (h : IsTurnPath σ R (fun z => (U z).1) B (fun z => ((u₀ z).1, c₀ z))
      fun z => ((u₁ z).1, c₁ z)) (z : unitInterval)
    {β₀ β₁ : H →L[ℝ] H} {p q : ℕ}
    {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
    (hS : corner S ∈ greenHull σ R β₀ β₁) : corner (turned R (U z) (B z) S) ∈
      greenHull σ R (turnedLimit (u₀ z) (c₀ z) β₀) (turnedLimit (u₁ z) (c₁ z) β₁) := by
  rw [corner_turned]
  exact (h.isTurn z).comp_comp_mem hS (h.tendsto_turn_atBot z) (h.tendsto_turn_atTop z)
    (h.tendsto_term_atBot z) (h.tendsto_term_atTop z)

/-- The limits of operators which are turned in the same way everywhere. -/
theorem IsTurn.comp_comp_mem_of_const {u : (H →L[ℝ] H)ˣ} {c β₀ β₁ : H →L[ℝ] H}
    (h : IsTurn R (constTurn u).1 (.const ℝ c)) {T : PathOperator H}
    (hT : T ∈ greenHull σ R β₀ β₁) :
    (turnValues (constTurn u)).toContinuousLinearMap ∘L T ∘L
      h.unknowns.symm.toContinuousLinearMap ∈
        greenHull σ R (turnedLimit u c β₀) (turnedLimit u c β₁) :=
  h.comp_comp_mem hT tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds

theorem isBelow_of_isInvertible {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F} (hT : T.IsInvertible) : IsBelow T := by
  obtain ⟨e, rfl⟩ := hT
  have h1 : IsBelow (ContinuousLinearMap.id ℝ F) := ⟨1, one_pos, fun x => (one_mul _).le⟩
  exact h1.comp_comp e (.refl ℝ F)

variable {hσ : σ * σ = 1} {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

/-- **Coherent signs of turned operators.**  Isomorphisms which keep the signs and carry the limits
of turned operators along also keep the signs of turned operators. -/
theorem IsGreenLine.exists_turned_kept (h : IsGreenLine hσ R β τ)
    {u : 𝓛 → unitInterval → (H →L[ℝ] H)ˣ} {c : 𝓛 → unitInterval → H →L[ℝ] H}
    (huc : ∀ s, IsTurnPath σ R (fun z => (constTurn (u s z)).1) (fun z => .const ℝ (c s z))
      (fun z => ((u s z).1, c s z)) fun z => ((u s z).1, c s z)) :
    ∃ τ', IsGreenLine hσ R (fun s => turnedLimit (u s 1) (c s 1) (β s)) τ' ∧
      (∀ {s t : 𝓛} {U : unitInterval → (ℝ →ᵇ H →L[ℝ] H)ˣ} {B : unitInterval → ℝ →ᵇ H →L[ℝ] H},
      IsTurnPath σ R (fun z => (U z).1) B (fun z => ((u s z).1, c s z))
        (fun z => ((u t z).1, c t z)) → ∀ {p q}
        {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)},
          corner S ∈ greenHull σ R (β s) (β t) → S.IsInvertible →
            τ' s t (turned R (U 1) (B 1) S) = τ s t S) ∧
      ∀ {φ a b}, KeepsLine φ a b (fun s t => greenHull σ R (β s) (β t)) τ →
        (∀ {z s t T}, T ∈ greenHull σ R (turnedLimit (u s z) (c s z) (β s))
          (turnedLimit (u t z) (c t z) (β t)) →
          b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap ∈
            greenHull σ R (turnedLimit (u (φ s) z) (c (φ s) z) (β (φ s)))
              (turnedLimit (u (φ t) z) (c (φ t) z) (β (φ t)))) →
          KeepsLine φ a b (fun s t => greenHull σ R (turnedLimit (u s 1) (c s 1) (β s))
            (turnedLimit (u t 1) (c t 1) (β t))) τ' := by
  have hu (s) : Continuous fun z => (u s z).1 :=
    (continuous_eval_const (F := ℝ →ᵇ H →L[ℝ] H) 0).comp (huc s).continuous
  have hu' (s) : Continuous fun z => (u s z)⁻¹.1 :=
    (continuous_eval_const (F := ℝ →ᵇ H →L[ℝ] H) 0).comp
      (Units.continuous_val.comp (huc s).continuous_turn.inv)
  have hc (s) : Continuous (c s) :=
    (continuous_eval_const (F := ℝ →ᵇ H →L[ℝ] H) 0).comp (huc s).continuous_term
  have h0 (s) : turnedLimit (u s 0) (c s 0) (β s) = β s := by
    have h1 : u s 0 = 1 := Units.ext
      (DFunLike.congr_fun (congrArg Units.val (huc s).turn_zero) (0 : ℝ))
    have h2 : c s 0 = 0 := DFunLike.congr_fun (huc s).term_zero (0 : ℝ)
    rw [turnedLimit, h1, h2, inv_one, Units.val_one, one_mul, sub_zero, mul_one]
  have hi (s z) : IsBelow (greenOperator R (.const ℝ (turnedLimit (u s z) (c s z) (β s)))) := by
    rw [← turnedTerm_constTurn]
    exact isBelow_of_isInvertible (((huc s).isTurn z).isInvertible_turnedTerm (h.isInvertible s))
  have h' : IsGreenLine hσ R (fun s => turnedLimit (u s 0) (c s 0) (β s)) τ := by
    simpa only [h0] using h
  obtain ⟨τ', h1, h2, h3⟩ := h'.exists_moved_kept (R := fun _ => R)
    (β := fun z s => turnedLimit (u s z) (c s z) (β s)) continuous_const (fun _ => h.isGreen)
    (fun s => ((((hu s).mul continuous_const).sub (hc s)).mul (hu' s))) hi
  simp only [h0] at h3
  refine ⟨τ', h1, fun {s t U B} hUB {p q S} hS hS' => ?_, h3⟩
  refine (h2 (T := fun z => turned R (U z) (B z) S)
    (continuous_turned hUB.continuous_turn hUB.continuous_term S)
    (fun z => hUB.corner_turned_mem z hS) ((hUB.isTurn 0).isInvertible_turned hS')
    fun z => isBelow_of_isInvertible ((hUB.isTurn z).isInvertible_turned hS')).trans ?_
  rw [hUB.turn_zero, hUB.term_zero, turned_one]

end FurtherProofs.InstantonKnot

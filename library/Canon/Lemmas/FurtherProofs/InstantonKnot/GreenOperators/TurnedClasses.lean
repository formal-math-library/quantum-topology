/-
Signs of operators over a line which constant turns of the values carry.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedValues

/-!
# Operators which constant turns carry

An isomorphism of the values which does not depend on the time carries operators over a line to
operators with other limits.  If the isomorphism moves, the signs of these operators do not change.

## Main definitions

* `FurtherProofs.InstantonKnot.turnedOperator R g c T`: the operator `T`, carried by the
  isomorphism `g`.
* `FurtherProofs.InstantonKnot.KeepsGreenSigns`: signs which a turn keeps.

## Main results

* `FurtherProofs.InstantonKnot.IsTurn.corner_turnedOperator_mem`: the limits of these operators.
* `FurtherProofs.InstantonKnot.OrientsMoving.apply_turnedOperator`: **their signs are constant.**
-/

open MeasureTheory
open FloerAnalysis (fibreMul)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H} {σ : ℝ}
  {g c β₀ β₁ β₀' β₁' : H →L[ℝ] H} {p q : ℕ}

/-- The operator `T`, carried by the constant turn `g` with the term `c`. -/
def turnedOperator (R : PathOperator H) (g c : H →L[ℝ] H)
    (T : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)) :
    SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ) :=
  (g.compLpL 2 volume).prodMap (.id ℝ _) ∘L T ∘L
    (turnUnknowns R (.const ℝ g) (.const ℝ c)).inverse.prodMap (.id ℝ _)

/-- The turn `g` with the term `c` carries the signs `τ` of the operators with the limits `β₀` and
`β₁` to the signs `τ'`. -/
def KeepsGreenSigns (σ : ℝ) (R : PathOperator H) (g c β₀ β₁ : H →L[ℝ] H)
    (τ τ' : BorderFunction (SquarePaths H) (SquarePaths H)) : Prop :=
  ∀ {p q : ℕ} {S S' : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)},
    corner S ∈ greenHull σ R β₀ β₁ → S.IsInvertible →
    (g.compLpL 2 volume).prodMap (.id ℝ (Fin q → ℝ)) ∘L S =
      S' ∘L (turnUnknowns R (.const ℝ g) (.const ℝ c)).prodMap (.id ℝ (Fin p → ℝ)) →
    τ' S' = τ S

variable {T S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}

/-- The identity carries each operator to itself. -/
theorem turnedOperator_id (R : PathOperator H)
    (T : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)) :
    turnedOperator R (.id ℝ H) 0 T = T := by
  have h1 (f : SquarePaths H) : (ContinuousLinearMap.id ℝ H).compLpL 2 volume f = f :=
    Lp.ext ((ContinuousLinearMap.id ℝ H).coeFn_compLpL f)
  have h2 : turnUnknowns R (.const ℝ (.id ℝ H)) (.const ℝ 0) = .id ℝ (SquarePaths H) := by
    refine ContinuousLinearMap.ext fun f => ?_
    have h3 : fibreMul volume 2 (.const ℝ (0 : H →L[ℝ] H)) = 0 := map_zero (fibreMul volume 2)
    rw [turnUnknowns_apply, fibreMul_const, h1, h3, zero_apply, add_zero]
    rfl
  refine ContinuousLinearMap.ext fun v => ?_
  rw [turnedOperator, h2, ContinuousLinearMap.inverse_id]
  exact Prod.ext (h1 _) rfl

namespace IsTurn

variable (h : IsTurn R (.const ℝ g) (.const ℝ c))
include h

/-- The maps of constant turns are invertible. -/
theorem isInvertible : g.IsInvertible := by
  obtain ⟨γ, -, h1, h2, -⟩ := h.exists_inverse
  exact ⟨.equivOfInverse' g (γ 0) (h1 0) (h2 0), rfl⟩

theorem isInvertible_compLpL : (g.compLpL 2 (volume : Measure ℝ)).IsInvertible :=
  (ContinuousLinearMap.ext (fibreMul_const g) :
    fibreMul volume 2 (.const ℝ g) = g.compLpL 2 volume) ▸ h.isInvertible_fibreMul

/-- Operators are conjugate to those to which turns carry them. -/
theorem comp_eq_turnedOperator_comp (T : SquarePaths H × (Fin p → ℝ) →L[ℝ]
    SquarePaths H × (Fin q → ℝ)) : (g.compLpL 2 volume).prodMap (.id ℝ _) ∘L T =
      turnedOperator R g c T ∘L
        (turnUnknowns R (.const ℝ g) (.const ℝ c)).prodMap (.id ℝ _) := by
  refine ContinuousLinearMap.ext fun v => ?_
  exact congrArg (fun w => (g.compLpL 2 volume).prodMap (.id ℝ _) (T (w, v.2)))
    (h.isInvertible_turnUnknowns.inverse_apply_self v.1).symm

/-- An operator to which `T` is conjugate by the turn is the turned operator. -/
theorem turnedOperator_eq (hTS : (g.compLpL 2 volume).prodMap (.id ℝ _) ∘L T =
    S ∘L (turnUnknowns R (.const ℝ g) (.const ℝ c)).prodMap (.id ℝ _)) :
    turnedOperator R g c T = S := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := DFunLike.congr_fun hTS
    ((turnUnknowns R (.const ℝ g) (.const ℝ c)).inverse v.1, v.2)
  exact h1.trans (congrArg (fun w => S (w, v.2))
    (h.isInvertible_turnUnknowns.self_apply_inverse v.1))

/-- Turns determine the terms to which they carry terms. -/
theorem eq_of_comp_eq {β b b' : H →L[ℝ] H} (h₀ : g ∘L β = c + b ∘L g)
    (h₁ : g ∘L β = c + b' ∘L g) : b = b' := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := h.isInvertible.bijective.2 x
  exact DFunLike.congr_fun (add_left_cancel (h₀.symm.trans h₁)) y

theorem isInvertible_turnedOperator (hi : T.IsInvertible) : (turnedOperator R g c T).IsInvertible :=
  (h.isInvertible_compLpL.prodMap (isInvertible_id _)).comp
    (hi.comp (h.isInvertible_turnUnknowns.inverse.prodMap (isInvertible_id _)))

/-- The limits of turned operators. -/
theorem corner_turnedOperator_mem (h₀ : g ∘L β₀ = c + β₀' ∘L g) (h₁ : g ∘L β₁ = c + β₁' ∘L g)
    (hT : corner T ∈ greenHull σ R β₀ β₁) :
    corner (turnedOperator R g c T) ∈ greenHull σ R β₀' β₁' :=
  h.comp_mem_greenHull h₀ h₁ hT <| ContinuousLinearMap.ext fun f =>
    congrArg (fun w => g.compLpL 2 volume (T (w, 0)).1)
      (h.isInvertible_turnUnknowns.inverse_apply_self f).symm

end IsTurn

section Moving

variable {Z : Type*} [TopologicalSpace Z]

/-- The maps of paths depend continuously on the maps of the values. -/
private theorem continuous_compLpL {g : Z → H →L[ℝ] H} (hg : Continuous g) :
    Continuous fun z => (g z).compLpL 2 (volume : Measure ℝ) := by
  have h1 := (continuous_greenOperator_const (R := fun _ => .id ℝ (SquarePaths H))
    continuous_const hg).sub (continuous_const (y := .id ℝ (SquarePaths H)))
  refine h1.congr fun z => ContinuousLinearMap.ext fun f => ?_
  exact (add_sub_cancel_left _ _).trans (fibreMul_const (g z) f)

variable [CompleteSpace H] {g c : Z → H →L[ℝ] H} (hg : Continuous g) (hc : Continuous c)
  (h : ∀ z, IsTurn R (.const ℝ (g z)) (.const ℝ (c z)))
include hg hc h

/-- Turned operators depend continuously on the turn. -/
theorem continuous_turnedOperator (T : SquarePaths H × (Fin p → ℝ) →L[ℝ]
    SquarePaths H × (Fin q → ℝ)) : Continuous fun z => turnedOperator R (g z) (c z) T := by
  let U (z : Z) := turnUnknowns R (.const ℝ (g z)) (.const ℝ (c z))
  have hi (z : Z) : (U z).IsInvertible := (h z).isInvertible_turnUnknowns
  have hU : Continuous U :=
    ((continuous_compLpL hg).add ((continuous_compLpL hc).clm_comp continuous_const)).congr fun z =>
      ContinuousLinearMap.ext fun f =>
        (congrArg₂ (· + ·) (fibreMul_const (g z) f) (fibreMul_const (c z) (R f))).symm
  exact ((continuous_compLpL hg).prod_mapL ℝ continuous_const).clm_comp
    (continuous_const.clm_comp (.prod_mapL ℝ (continuous_iff_continuousAt.2 fun z =>
      ((hi z).contDiffAt_map_inverse (n := 0)).continuousAt.comp hU.continuousAt) continuous_const))

/-- **The signs of turned operators** are constant. -/
theorem OrientsMoving.apply_turnedOperator [PreconnectedSpace Z] {D : Z → PathOperator H}
    {p₀ p₁ : Z → H →L[ℝ] H} {ς : Z → BorderFunction (SquarePaths H) (SquarePaths H)}
    (hς : OrientsMoving D (fun z => greenHull σ R (p₀ z) (p₁ z)) ς)
    (h₀ : ∀ z, g z ∘L β₀ = c z + p₀ z ∘L g z) (h₁ : ∀ z, g z ∘L β₁ = c z + p₁ z ∘L g z)
    (hT : corner T ∈ greenHull σ R β₀ β₁) (hi : T.IsInvertible) (z z' : Z) :
    ς z (turnedOperator R (g z) (c z) T) = ς z' (turnedOperator R (g z') (c z') T) :=
  hς.eq_of_continuous (continuous_turnedOperator hg hc h T)
    (fun z => (h z).corner_turnedOperator_mem (h₀ z) (h₁ z) hT)
    (fun z => (h z).isInvertible_turnedOperator hi) z z'

end Moving

end FurtherProofs.InstantonKnot

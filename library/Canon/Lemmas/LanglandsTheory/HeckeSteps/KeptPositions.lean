import Canon.Lemmas.LanglandsTheory.HeckeSteps.Steps

/-!
# Kept positions of operations of Hecke actions

A position of the target is kept when it is a kept colour, any scalar, or the module when that is
kept.  A step has at most one position that is not kept.

## Main definitions and results

* `LanglandsTheory.HeckeSteps.IsKeptPosition`: kept positions.
* `LanglandsTheory.HeckeSteps.IsStep.eq_of_not_isKeptPosition`: a step has at most one that is not.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement

noncomputable section

namespace LanglandsTheory.HeckeSteps

variable {X Y : HeckeActionOperad.{w}} (f : X ⟶ Y)

/-- A position of the target is kept: a scalar, a kept colour, or the kept module. -/
def IsKeptPosition : Fin Y.positions → Prop :=
  Fin.addCases (IsKeptColour f) (Fin.lastCases (IsKeptModule f) fun _ => True)

/-- A colour is kept as a position when it is kept. -/
theorem isKeptPosition_castAdd (b : Fin Y.points.index.card) :
    IsKeptPosition f (Fin.castAdd _ b) ↔ IsKeptColour f b := by
  rw [IsKeptPosition, Fin.addCases_left]

/-- The module is kept as a position when it is kept. -/
theorem isKeptPosition_module :
    IsKeptPosition f (Fin.natAdd _ (Fin.last _)) ↔ IsKeptModule f := by
  rw [IsKeptPosition, Fin.addCases_right, Fin.lastCases_last]

/-- A scalar is kept as a position. -/
theorem isKeptPosition_scalar (s : Fin Y.scalars.card) :
    IsKeptPosition f (Fin.natAdd _ s.castSucc) := by
  rw [IsKeptPosition, Fin.addCases_right, Fin.lastCases_castSucc]
  trivial

/-- **A step has at most one position that is not kept.** -/
theorem IsStep.eq_of_not_isKeptPosition {f : X ⟶ Y} (hf : IsStep f) {d d' : Fin Y.positions}
    (hd : ¬ IsKeptPosition f d) (hd' : ¬ IsKeptPosition f d') : d = d' := by
  suffices h : ∃ d₀, ∀ d, ¬ IsKeptPosition f d → d = d₀ by
    obtain ⟨d₀, h⟩ := h
    exact (h d hd).trans (h d' hd').symm
  cases hf with
  | module hc hs =>
    refine ⟨Fin.natAdd _ (Fin.last _), fun d => ?_⟩
    induction d using Fin.addCases with
    | left b => exact fun hb => absurd ((isKeptPosition_castAdd f b).2 (hc b)) hb
    | right i =>
      induction i using Fin.lastCases with
      | last => exact fun _ => rfl
      | cast s => exact fun hs => absurd (isKeptPosition_scalar f s) hs
  | colour b₀ hc hs hm =>
    refine ⟨Fin.castAdd _ b₀, fun d => ?_⟩
    induction d using Fin.addCases with
    | left b =>
      exact fun hb => congrArg _ (Classical.not_not.1 fun h =>
        hb ((isKeptPosition_castAdd f b).2 (hc b h)))
    | right i =>
      induction i using Fin.lastCases with
      | last => exact fun h => absurd ((isKeptPosition_module f).2 hm) h
      | cast s => exact fun hs => absurd (isKeptPosition_scalar f s) hs
  | scalar s₀ hc hs hm =>
    refine ⟨Fin.natAdd _ s₀.castSucc, fun d => ?_⟩
    induction d using Fin.addCases with
    | left b => exact fun hb => absurd ((isKeptPosition_castAdd f b).2 (hc b)) hb
    | right i =>
      induction i using Fin.lastCases with
      | last => exact fun h => absurd ((isKeptPosition_module f).2 hm) h
      | cast s => exact fun hs => absurd (isKeptPosition_scalar f s) hs

end LanglandsTheory.HeckeSteps

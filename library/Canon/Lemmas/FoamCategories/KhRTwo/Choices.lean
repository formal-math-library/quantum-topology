/-
The choices of resolutions of an uncoloured diagram as the corners of a cube.
-/
import Canon.Lemmas.Khovanov.CubeGauge
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexAssembly

/-!
# Choices as corners of a cube

An uncoloured diagram has two resolutions at every crossing, and the steps of its complex lead from
one to the other.  So its choices of resolutions are the corners of a cube, and signs on the steps
that agree round the squares come from signs of the choices.

## Main definitions

* `FoamCat.KhRTwo.isLater`: the crossings at which a choice is the end of a step.

## Main results

* `FoamCat.KhRTwo.isStepAt_iff`: the steps.
* `FoamCat.KhRTwo.exists_potential`: signs on the steps.
-/

open GlFoam GlFoam.DrawnDiagram Function

noncomputable section

namespace FoamCat.KhRTwo

variable {D : DrawnDiagram} {c : Fin D.numCrossings} {r r' : D.State}

open Classical in
/-- The choice at a crossing is the end of the step there. -/
def isLater (r : D.State) (c : Fin D.numCrossings) : Bool :=
  (r c : ℕ) = 0 ↔ D.IsPositive c

/-- The choices are zero or one. -/
theorem choice_le_one (hD : D.IsUncoloured) (r : D.State) (c : Fin D.numCrossings) :
    (r c : ℕ) ≤ 1 := by
  have h := (r c).isLt
  have hl : D.leftColour c = 1 := hD _
  have hr : D.rightColour c = 1 := hD _
  omega

/-- Choices are known from where they are later. -/
theorem isLater_injective (hD : D.IsUncoloured) : Injective (isLater (D := D)) := by
  intro r r' h
  funext c
  have hc := congrFun h c
  have h₁ := choice_le_one hD r c
  have h₂ := choice_le_one hD r' c
  simp only [isLater, decide_eq_decide] at hc
  refine Fin.ext ?_
  by_cases hp : D.IsPositive c <;> simp only [hp, iff_true, iff_false] at hc <;> omega

/-- **The steps** are the edges of the cube. -/
theorem isStepAt_iff (hD : D.IsUncoloured) :
    D.IsStepAt c r r' ↔ isLater r c = false ∧ isLater r' = update (isLater r) c true := by
  classical
  have h₁ := choice_le_one hD r c
  have h₂ := choice_le_one hD r' c
  constructor
  · intro h
    have hs := h.2
    refine ⟨?_, funext fun d => ?_⟩
    · by_cases hp : D.IsPositive c <;> simp only [hp, if_true, if_false] at hs <;>
        simp only [isLater, hp, iff_true, iff_false, decide_eq_false_iff_not] <;> omega
    · by_cases hd : d = c
      · subst hd
        rw [update_self]
        by_cases hp : D.IsPositive d <;> simp only [hp, if_true, if_false] at hs <;>
          simp only [isLater, hp, iff_true, iff_false, decide_eq_true_eq] <;> omega
      · rw [update_of_ne hd, isLater, isLater, h.1 d hd]
  · rintro ⟨h, h'⟩
    refine ⟨fun d hd => ?_, ?_⟩
    · have k := congrFun h' d
      have h₃ := choice_le_one hD r d
      have h₄ := choice_le_one hD r' d
      rw [update_of_ne hd] at k
      simp only [isLater, decide_eq_decide] at k
      refine Fin.ext ?_
      by_cases hp : D.IsPositive d <;> simp only [hp, iff_true, iff_false] at k <;> omega
    · have k := congrFun h' c
      rw [update_self] at k
      by_cases hp : D.IsPositive c <;>
        simp only [isLater, hp, iff_true, iff_false, decide_eq_false_iff_not,
          decide_eq_true_eq] at h k <;> simp only [hp, if_true, if_false] <;> omega

/-- **Every corner** is a choice. -/
theorem isLater_surjective (hD : D.IsUncoloured) : Surjective (isLater (D := D)) := by
  classical
  intro s
  have h : ∀ c, (if s c = true ↔ D.IsPositive c then 0 else 1) <
      min (D.leftColour c) (D.rightColour c) + 1 := fun c => by
    have hl : D.leftColour c = 1 := hD _
    have hr : D.rightColour c = 1 := hD _
    rw [hl, hr]
    split_ifs <;> norm_num
  refine ⟨fun c => ⟨_, h c⟩, funext fun c => ?_⟩
  by_cases hp : D.IsPositive c <;> cases hs : s c <;> simp [isLater, hp, hs]

/-- **Signs on the steps** that agree round every square come from signs of the choices. -/
theorem exists_potential (hD : D.IsUncoloured) (u : Fin D.numCrossings → D.State → ℤ)
    (hu : ∀ c r, u c r * u c r = 1)
    (hsq : ∀ c d r r₁ r₂ r', c ≠ d → D.IsStepAt c r r₁ → D.IsStepAt d r₁ r' → D.IsStepAt d r r₂ →
      D.IsStepAt c r₂ r' → u c r * u d r₁ = u d r * u c r₂) :
    ∃ μ : D.State → ℤ, (∀ r, μ r * μ r = 1) ∧
      ∀ c r r', D.IsStepAt c r r' → u c r = μ r * μ r' := by
  let e := Equiv.ofBijective _ ⟨isLater_injective hD, isLater_surjective hD⟩
  have he : ∀ s, isLater (e.symm s) = s := e.apply_symm_apply
  obtain ⟨η, hη, h⟩ := KhovanovB.CubeGauge.exists_potential (fun s c => u c (e.symm s))
    (fun s c => hu _ _) fun s c d hne hc hd => by
      refine hsq c d _ _ _ (e.symm (update (update s c true) d true)) hne ?_ ?_ ?_ ?_ <;>
        rw [isStepAt_iff hD] <;> simp only [he]
      · exact ⟨hc, trivial⟩
      · exact ⟨by rw [update_of_ne hne.symm, hd], trivial⟩
      · exact ⟨hd, trivial⟩
      · exact ⟨by rw [update_of_ne hne, hc], update_comm hne _ _ _⟩
  refine ⟨fun r => η (isLater r), fun r => hη _, fun c r r' hr => ?_⟩
  obtain ⟨h₁, h₂⟩ := (isStepAt_iff hD).1 hr
  show u c r = η (isLater r) * η (isLater r')
  rw [h₂, ← h _ _ h₁]
  exact congrArg (u c) (e.symm_apply_apply r).symm

end FoamCat.KhRTwo

end

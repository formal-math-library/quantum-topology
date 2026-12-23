import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.InfinityCat.Stable.RightExactSuspension
import Canon.Lemmas.InfinityCat.Stable.SuspensionSource

/-!
# The suspension of right exact functors out of a stable category

A stable quasicategory has a functorial choice of suspension squares.  When its suspension is an
equivalence, the right exact maps out of it into a quasicategory with finite colimits have the
last corner of their suspension squares an equivalence (Lurie, *Higher algebra*, Proposition
1.1.3.6).

## Main results

* `InfinityCat.exists_suspensionSection`: suspension squares in a stable quasicategory.
* `InfinityCat.isEquivalence_suspensionLastCorner_rightExactFunctors`: the equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {D E : SSet.{u}} [Quasicategory D]

/-- A stable quasicategory has suspension squares on every object, functorially. -/
theorem exists_suspensionSection (hD : IsStableCategory D) :
    ∃ σ : D ⟶ (suspensionDiagrams D : SSet.{u}),
      σ ≫ (suspensionDiagrams D).ι ≫ SSet.evalAt D (unitSquareVertex 0 0) = 𝟙 D := by
  refine (exists_section_of_hasLiftingProperty_boundary _
    (hasLiftingProperty_boundary_of_isInitialOver isInitialOver_suspensionFirstCorner
      fun c => ?_)).imp fun σ h => h.1
  obtain ⟨v, hv⟩ := hD.exists_zero
  obtain ⟨g⟩ := ((isStronglyFinal_iff_isHomTerminal v).2 hv.2).nonempty_edge c
  obtain ⟨z, hg, hy, hpo⟩ := exists_nullPushout hD g
  have hc : z.app _ (unitSquareVertex 0 0) = c :=
    ((unitSquareEdge 0 0 1 0).map z).src_eq.symm.trans ((congrArg (D.δ 1) hg).trans g.src_eq)
  have hx : z.app _ (unitSquareVertex 1 0) = v :=
    ((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans ((congrArg (D.δ 0) hg).trans g.tgt_eq)
  have e : homOfVertex (homVertexEquiv _ D z) = z := (homVertexEquiv _ D).symm_apply_apply z
  refine ⟨⟨homVertexEquiv _ D z, (vertex_mem_fullSubcomplex_iff
    (P := {F | IsCoexactTriangle D F ∧ IsZeroVertex D (squareCorner D F 1 0)}) _).2
    ⟨⟨?_, ?_⟩, ?_⟩⟩, ?_⟩
  · rwa [squareCorner, e]
  · rwa [e]
  · rw [squareCorner, e]
    exact hx.symm ▸ hv
  · exact (evalAt_app_diagramVertex z _).trans hc

variable [Quasicategory E]

/-- **The suspension of right exact maps out of a stable quasicategory is an equivalence when
that of the source is one.** -/
theorem isEquivalence_suspensionLastCorner_rightExactFunctors (hD : IsStableCategory D)
    (hS : IsEquivalence
      ((suspensionDiagrams D).ι ≫ SSet.evalAt D (unitSquareVertex 1 1)))
    (hE : SSet.HasFiniteColimits E) :
    IsEquivalence ((suspensionDiagrams (rightExactFunctors D E : SSet.{u})).ι ≫
      SSet.evalAt (rightExactFunctors D E : SSet.{u}) (unitSquareVertex 1 1)) := by
  obtain ⟨σ, hσ⟩ := exists_suspensionSection hD
  have := hS.1
  have hsec : ∀ {A : SSet.{u}} [Quasicategory A] {B : SSet.{u}} [Quasicategory B] {p : B ⟶ A}
      {s : A ⟶ B}, IsEquivalence p → s ≫ p = 𝟙 A → IsEquivalence s := fun hp h =>
    hp.of_comp_right (h.symm ▸ isEquivalence_of_isIso (𝟙 _))
  have hlift : IsEquivalence ((suspensionDiagrams D).ι ≫
      SSet.evalAt D (unitSquareVertex 0 0)) :=
    isEquivalence_of_trivialFibration _ (hasLiftingProperty_boundary_of_isInitialOver
      isInitialOver_suspensionFirstCorner fun c => ⟨σ.app _ c, by
        rw [← NatTrans.comp_app_apply, hσ]
        rfl⟩)
  have hσS := (hsec hlift hσ).comp hS
  obtain ⟨s, h₀, h₁⟩ := exists_suspensionSquares_rightExactFunctors hE hD.exists_zero σ hσ hσS
  have h := isEquivalence_suspensionFirstCorner
    (exists_isZeroVertex_rightExactFunctors (E := E) hE hD.exists_zero)
    (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_rightExactFunctors hE) _)
  have := h.1
  exact (hsec h h₀).of_comp_left h₁

end InfinityCat

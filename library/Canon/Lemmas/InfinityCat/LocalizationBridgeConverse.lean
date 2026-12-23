import Canon.Lemmas.InfinityCat.LocalizationBridge

/-!
# From functor categories to homotopy categories of functors

A localisation of quasicategories in the sense of functor categories is one in the sense of the
homotopy categories of functors.

## Main results

* `InfinityCat.isLocalizationAt_mem_of_isLocalization`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

namespace InfinityCat

open LocalizationExistence CobordismGeneral.Localisation

variable {C D : SSet.{u}}

/-- A localisation of quasicategories in the sense of functor categories is one in the sense of
the homotopy categories of functors. -/
theorem isLocalizationAt_mem_of_isLocalization [Quasicategory C] [Quasicategory D]
    {W : Set (C _⦋1⦌)} {f : C ⟶ D} (hf : IsLocalization f W) :
    IsLocalizationAt (· ∈ W) f := by
  obtain ⟨-, hE⟩ := hf
  have h : ∀ (E : SSet.{u}) [Quasicategory E],
      ∃ P : (ihom D).obj E ⟶ (fullSubcomplex ((ihom C).obj E)
          {G | InvertsEdges (· ∈ W) (homOfVertex G)} : SSet.{u}),
        P ≫ (fullSubcomplex _ _).ι = (pre f).app E ∧ IsEquivalence P := by
    intro E hq
    rw [← invertingFunctors_eq W]
    exact hE E hq
  refine isLocalizationAt_iff_isEquivalence_restriction.2 ⟨?_, h⟩
  obtain ⟨P, hP, -⟩ := h D
  have hv := (vertex_mem_fullSubcomplex_iff _).1 (P.app _ (diagramVertex (𝟙 D))).2
  have e : (P.app _ (diagramVertex (𝟙 D))).1 = diagramVertex f := by
    have h' := congrArg (fun φ : (ihom D).obj D ⟶ (ihom C).obj D => φ.app _ (diagramVertex (𝟙 D))) hP
    exact h'.trans ((pre_app_diagramVertex f (𝟙 D)).trans (by rw [Category.comp_id]))
  rw [Set.mem_ofPred_eq, e, homOfVertex_diagramVertex_eq] at hv
  exact hv

end InfinityCat

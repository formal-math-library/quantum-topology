/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.MonoidalFunctors
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.GammaFunctor
import Canon.Published3.HigherCat.GammaMonoidalFunctor

/-!
# The monoidal functor of a map of special Γ-categories

The monoidal structure on the functor of underlying categories that the proofs construct from a map
of special Γ-categories is the one that the map induces.

## Main results

* `Published3.Links.InducedMonoidal.isInducedMonoidal_iff`: a monoidal structure is induced exactly
  if it is the constructed one.
-/

open CategoryTheory MonoidalCategory HigherCat HigherCat.SegalDiagram
open BraidedDualizability.FramedPart Published3.GammaCategory

universe v u

namespace Published3.Links.InducedMonoidal

variable {P P' : SegalGamma ⥤ Cat.{v, u}} (α : P ⟶ P') (hP : IsSpecial P) (hP' : IsSpecial P')

/-- The monoidal structure constructed from the folds is induced. -/
theorem isInducedMonoidal_monoidalGammaFunctor :
    IsInducedMonoidal α hP hP' (monoidalGammaFunctor α hP hP') := by
  intro W
  refine (tensorComparison_fold α hP hP' split₂ (W := W) (𝟙 _) (𝟙 _)).trans ?_
  have h (a : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) :
      carry α (𝟙 ((gammaPr P a).obj W)) = eqToHom (gammaFunctor_obj α a W) :=
    (congrArg (· ≫ _) ((gammaFunctor α 1).map_id _)).trans (Category.id_comp _)
  exact congrArg₂ (fun i j => fold hP' split₂ i j ≫ _) (h _) (h _)

/-- A monoidal structure on the functor of underlying categories is the one that a map of special
Γ-categories induces exactly if it is the one constructed from the folds. -/
theorem isInducedMonoidal_iff
    (μ : @Functor.Monoidal _ _ (monoidalCategory hP) _ _ (monoidalCategory hP')
      (α.app (1 : ℕ)).toFunctor) :
    IsInducedMonoidal α hP hP' μ ↔ μ = monoidalGammaFunctor α hP hP' := by
  refine ⟨fun h => ?_, ?_⟩
  · let _ := monoidalCategory hP
    let _ := monoidalCategory hP'
    let ν : (gammaFunctor α 1).Monoidal := monoidalGammaFunctor α hP hP'
    refine Checks.MonoidalFunctors.monoidal_ext (m := μ) (m' := ν) fun x y => ?_
    let F := gammaFunctor α 1
    let W := lift hP ![x, y]
    have : IsIso (F.map (fold hP split₂ (W := W) (𝟙 _) (𝟙 _))) :=
      (F.mapIso (foldIso hP split₂ (W := W) (Iso.refl _) (Iso.refl _))).isIso_hom
    have e : μ.μ _ _ = ν.μ _ _ := (cancel_mono (F.map (fold hP split₂ (W := W) (𝟙 _) (𝟙 _)))).1
      ((h W).trans (isInducedMonoidal_monoidalGammaFunctor α hP hP' W).symm)
    let i := fstIso hP x y
    let j := sndIso hP x y
    have h₁ := @Functor.LaxMonoidal.μ_natural _ _ _ _ _ _ F μ.toLaxMonoidal _ _ _ _ i.hom j.hom
    have h₂ := @Functor.LaxMonoidal.μ_natural _ _ _ _ _ _ F ν.toLaxMonoidal _ _ _ _ i.hom j.hom
    exact (cancel_mono (F.map (i.hom ⊗ₘ j.hom))).1
      (h₁.symm.trans ((congrArg (_ ≫ ·) e).trans h₂))
  · rintro rfl
    exact isInducedMonoidal_monoidalGammaFunctor α hP hP'

end Published3.Links.InducedMonoidal

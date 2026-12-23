import Canon.Lemmas.AdditionalLemmas.GammaBraided
import Canon.Published3.HigherCat.GammaMonoidalFunctor

/-!
# The monoidal functor of a map of special Γ-categories is braided

A monoidal structure on the functor of underlying categories of a map of special Γ-categories is the
one that the map induces exactly when its isomorphisms of tensor products are
`HigherCat.SegalDiagram.tensorMapIso`.  With them the functor is braided.

## Main results

* `Published3.GammaCategory.isInducedMonoidal_iff_tensorMapIso`
* `Published3.GammaCategory.exists_braided_isInducedMonoidal`
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.Prod HigherCat HigherCat.SegalDiagram

namespace Published3.GammaCategory

variable {P P' : SegalGamma ⥤ Cat.{v, u}} (α : P ⟶ P') (hP : SegalDiagram P)
  (hP' : SegalDiagram P')

/-- A monoidal structure is the induced one exactly when its isomorphisms of tensor products are
those that come from the objects over `⟨2⟩`. -/
theorem isInducedMonoidal_iff_tensorMapIso
    (μ : @Functor.Monoidal _ _ (monoidalCategory hP) _ _ (monoidalCategory hP')
      (α.app (1 : ℕ)).toFunctor) :
    IsInducedMonoidal α hP hP' μ ↔ ∀ x y, μ.μ x y = (tensorMapIso α hP hP' x y).hom := by
  let := monoidalCategory hP
  let := monoidalCategory hP'
  let F := levelFunctor α 1
  have hp {W : gammaLevel P 2} (f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) :
      pushInto α (𝟙 ((gammaPr P f).obj W)) = eqToHom (obj_map_obj α f W) := by
    simp [pushInto]
  have key (W : gammaLevel P 2) : (tensorMapIso α hP hP' _ _).hom ≫
      F.map (hP.fold split₂ (W := W) (𝟙 _) (𝟙 _)) =
        hP'.fold split₂ (eqToHom (obj_map_obj α _ W)) (eqToHom (obj_map_obj α _ W)) ≫
          eqToHom (obj_map_obj α _ W).symm :=
    (map_fold α hP hP' split₂ (W := W) (𝟙 _) (𝟙 _)).trans
      (congrArg₂ (fun i j => hP'.fold split₂ i j ≫ _) (hp _) (hp _))
  refine ⟨fun h x y => ?_, fun h W => (congrArg (· ≫ _) (h _ _)).trans (key W)⟩
  let W := hP.lift ![x, y]
  let i := hP.fstIso x y
  let j := hP.sndIso x y
  have : IsIso (F.map (hP.fold split₂ (W := W) (𝟙 _) (𝟙 _))) :=
    (F.mapIso (hP.foldIso split₂ (W := W) (Iso.refl _) (Iso.refl _))).isIso_hom
  have e : μ.μ _ _ = (tensorMapIso α hP hP' _ _).hom :=
    (cancel_mono (F.map (hP.fold split₂ (W := W) (𝟙 _) (𝟙 _)))).1 ((h W).trans (key W).symm)
  have h₁ := @Functor.LaxMonoidal.μ_natural _ _ _ _ _ _ F μ.toLaxMonoidal _ _ _ _ i.hom j.hom
  have h₂ := tensorMapIso_naturality α hP hP' i.hom j.hom
  exact (cancel_mono (F.map (i.hom ⊗ₘ j.hom))).1
    (h₁.symm.trans ((congrArg (_ ≫ ·) e).trans h₂))

/-- A map of special Γ-categories induces a monoidal structure on the functor of the underlying
categories.  With it the functor is braided, and its comparison of units is `unitMapIso`. -/
theorem exists_braided_isInducedMonoidal :
    letI := hP.monoidalCategory
    letI := hP.symmetricCategory
    letI := hP'.monoidalCategory
    letI := hP'.symmetricCategory
    ∃ b : (α.app (1 : ℕ)).toFunctor.Braided, IsInducedMonoidal α hP hP' b.toMonoidal ∧
      b.ε = (unitMapIso α hP hP').hom := by
  obtain ⟨b, h, h'⟩ := AdditionalLemmas.exists_braided α hP hP'
  exact ⟨b, (isInducedMonoidal_iff_tensorMapIso α hP hP' _).2 h, h'⟩

end Published3.GammaCategory

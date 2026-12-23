/-
Braided monoidal functors from diagrams of categories over Segal's category.
-/
import Canon.Lemmas.CategoryTheory.BraidedTensorator
import Canon.Lemmas.StatementNotions.GammaReading

/-!
# Braided monoidal functors from special Γ-categories

The category at `⟨1⟩` of a special Γ-category is symmetric monoidal.  A functor from it to a braided
monoidal category is braided monoidal when it takes the fold of an object over `⟨2⟩` to the tensor
product of its two images, and objects from `⟨0⟩` to the unit, compatibly with the associators over
`⟨3⟩`, with the exchange over `⟨2⟩` and with the left unitors over `⟨1⟩`.

## Main results

* `Published3.GammaCategory.nonempty_braided_of_reading`
-/

universe v u v' u'

open CategoryTheory MonoidalCategory CategoryTheory.Prod HigherCat HigherCat.SegalDiagram
open StatementNotions

namespace Published3.GammaCategory

/-- **A functor with compatible comparisons is braided monoidal**: comparisons of tensor products
with folds and of units that respect associators, exchanges and left unitors make a functor out of
the category at `⟨1⟩` of a special Γ-category braided monoidal. -/
theorem nonempty_braided_of_reading {P : SegalGamma ⥤ Cat.{v, u}} {M : Type u'} [Category.{v'} M]
    [MonoidalCategory M] [BraidedCategory M] {F : gammaLevel P 1 ⥤ M} (R : GammaReading P F)
    (hP : SegalDiagram P)
    (assoc : ∀ W : gammaLevel P 3, (α_ _ _ _).hom ≫ F.obj ((gammaPr P _).obj W) ◁
        (R.split split₂₃ W).hom ≫ (R.split split₁₂₃' W).hom =
      (R.split split₁₂ W).hom ▷ F.obj ((gammaPr P _).obj W) ≫ (R.split split₁₂₃ W).hom)
    (left : ∀ W : gammaLevel P 1, (R.base W).hom ▷ F.obj ((gammaPr P _).obj W) ≫
      (R.split (GammaSplit.unitLeft (SegalGamma.segalMorphism 1 0)) W).hom = (λ_ _).hom)
    (braid : ∀ W : gammaLevel P 2, (β_ _ _).hom ≫ (R.split split₂.symm W).hom =
      (R.split split₂ W).hom) :
    letI := hP.monoidalCategory
    letI := hP.symmetricCategory
    Nonempty F.Braided := by
  let := hP.monoidalCategory
  let := hP.symmetricCategory
  let μ := R.tensorIso hP
  have nat : ∀ {x x' y y' : gammaLevel P 1} (f : x ⟶ x') (g : y ⟶ y'),
      (F.map f ⊗ₘ F.map g) ≫ (μ x' y').hom =
        (μ x y).hom ≫ F.map (hP.tensorFunctor.map (f ×ₘ g)) := fun f g =>
    (R.tensorNatIso hP).hom.naturality (f ×ₘ g)
  let η : 𝟙_ M ≅ F.obj hP.unitObj := R.unit.app (hP.lift Fin.elim0)
  have hη : ∀ W : gammaLevel P 1, η.hom ≫ F.map (hP.baseIso W).hom = (R.base W).hom := fun W => by
    have h := R.unit.hom.naturality (hP.zeroIso (hP.lift Fin.elim0)
      ((gammaPr P (gammaToZero 1)).obj W)).hom
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
      Functor.comp_map] at h
    simp [η, baseIso, GammaReading.base, h]
  refine F.nonempty_braided_of_tensorator μ η nat (fun x y z => ?_) (fun x => ?_) fun x y => ?_
  · change (μ x y).hom ▷ F.obj z ≫ (μ _ z).hom ≫ F.map (hP.assocIso x y z).hom =
      (α_ _ _ _).hom ≫ F.obj x ◁ (μ y z).hom ≫ (μ x _).hom
    rw [← cancel_mono (F.map (hP.foldIso split₁₂₃' (hP.tripleIso₁ x y z)
      (hP.foldIso split₂₃ (hP.tripleIso₂ x y z) (hP.tripleIso₃ x y z))).hom)]
    simp only [foldIso, asIso_hom, Category.assoc, ← F.map_comp, μ]
    rw [hP.assocIso_fold split₁₂ split₂₃ split₁₂₃ split₁₂₃', R.tensorIso_map_fold,
      R.tensorIso_map_fold, ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.id_comp, R.tensorIso_map_fold,
      R.tensorIso_map_fold]
    have h := congrArg (((F.map (hP.tripleIso₁ x y z).hom ⊗ₘ F.map (hP.tripleIso₂ x y z).hom) ⊗ₘ
      F.map (hP.tripleIso₃ x y z).hom) ≫ ·) (assoc (hP.lift ![x, y, z])).symm
    rw [← tensorHom_id, ← id_tensorHom, associator_naturality_assoc] at h
    simpa only [tensorHom_comp_tensorHom_assoc, Category.comp_id] using h
  · change (λ_ (F.obj x)).hom = η.hom ▷ F.obj x ≫ (μ _ x).hom ≫ F.map (hP.leftIso x).hom
    rw [← cancel_mono (F.map (hP.liftIso₁ x).hom)]
    simp only [Category.assoc, ← F.map_comp, μ]
    rw [hP.leftIso_fold (GammaSplit.unitLeft _), R.tensorIso_map_fold, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, hη]
    rw [← leftUnitor_naturality, ← left, ← id_tensorHom, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
  · change (μ x y).hom ≫ F.map (hP.braidIso x y).hom = (β_ _ _).hom ≫ (μ y x).hom
    rw [← cancel_mono (F.map (hP.foldIso split₂.symm (hP.sndIso x y) (hP.fstIso x y)).hom)]
    simp only [foldIso, asIso_hom, Category.assoc, ← F.map_comp, μ]
    rw [hP.braidIso_fold split₂, R.tensorIso_map_fold, R.tensorIso_map_fold, ← braid,
      BraidedCategory.braiding_naturality_assoc]

end Published3.GammaCategory

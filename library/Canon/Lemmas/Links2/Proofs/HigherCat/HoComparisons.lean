import Canon.Bridge.Proofs.HigherCat.HoMonoidal.Existence

/-!
# The comparisons of the homotopy category of a symmetric monoidal Segal space

Let `A` be a symmetric monoidal Segal space, given as a functor out of Segal's category `Γ`. The
diagram of the homotopy categories of its values gives a symmetric monoidal structure on the
homotopy category of `A⟨1⟩`, with a comparison `HigherCat.Bridge.hoTensorIso` of the tensor product
with the fold of `⟨2⟩` and a comparison `HigherCat.Bridge.hoUnitIso` of the unit with the image of
`A⟨0⟩`. These two are the data of the official notion `HigherCat.InducedComparisons`: they satisfy
its three laws.

## Main statement

* `Published2.Links.HigherCat.exists_inducedComparisons_tensorIso_unitIso`
-/

open CategoryTheory MonoidalCategory HigherCat HigherCat.Bridge

open Canon (GammaCategory)

namespace Published2.Links.HigherCat

/-- **The comparisons with the fold and with the unit.** For every symmetric monoidal Segal space,
the structure that the diagram of homotopy categories gives has official comparisons whose
comparison of the tensor product is `HigherCat.Bridge.hoTensorIso` and whose comparison of the unit
is `HigherCat.Bridge.hoUnitIso`. -/
theorem exists_inducedComparisons_tensorIso_unitIso
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)} (hA : IsSymmetricMonoidal A) :
    ∃ C : @InducedComparisons _ A (hoMonoidal hA) (hoSymmetric hA),
      @InducedComparisons.tensorIso _ A (hoMonoidal hA) (hoSymmetric hA) C = hoTensorIso hA ∧
        @InducedComparisons.unitIso _ A (hoMonoidal hA) (hoSymmetric hA) C = hoUnitIso hA := by
  let m := hoMonoidal hA
  let s := hoSymmetric hA
  refine ⟨⟨hA, hoTensorIso hA, hoUnitIso hA, fun T => ?_, fun T => ?_, fun X => ?_⟩, rfl, rfl⟩
  · rw [tensorIsoAt_hoTensorIso hA, tensorIsoAt_hoTensorIso hA, tensorIsoAt_hoTensorIso hA,
      tensorIsoAt_hoTensorIso hA]
    exact assoc_of_eq (pr_toCanonGamma_obj hA _ T) (pr_toCanonGamma_obj hA _ T)
      (pr_toCanonGamma_obj hA _ T) (pr_toCanonGamma_obj hA _ T) (pr_toCanonGamma_obj hA _ T)
      (pr_toCanonGamma_obj hA _ T) _ _ _ _ (GammaCategory.assocIso_eq _ _ _ _ _)
  · rw [tensorIsoAt_hoTensorIso hA]
    exact braiding_of_eq (pr_toCanonGamma_obj hA _ T) (pr_toCanonGamma_obj hA _ T)
      (pr_toCanonGamma_obj hA _ T) _ _
      (GammaCategory.braidIso_eq (P := hoGammaCategory hA)
        (isSum_toCanonGamma (𝟙 _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _))
        T)
  · rw [tensorIsoAt_hoTensorIso hA]
    let f₀ : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := SegalGamma.ofFun (m' := 0) ![0]
    have hz : toCanonGamma.map (f₀ ≫ SegalGamma.unitHom (1 : ℕ)) = Canon.SegalGamma.base 1 :=
      Canon.SegalGamma.hom_ext (by decide)
    have g := congrArg (fun z => ((hoGammaCategory hA).pr z).obj X) hz.symm
    have hX : X = ((hoGammaCategory hA).pr
        (toCanonGamma.map (@CategoryStruct.id SegalGamma _ (1 : ℕ)))).obj X :=
      (hoGammaIdIso_obj A X).symm.trans
        (pr_toCanonGamma_obj hA _ X)
    have hε : (hoUnitIso hA).hom.app ((hoCat.map (A.map f₀)).obj X) ≫
          (hoGammaCompIso A f₀ (SegalGamma.unitHom (1 : ℕ)) rfl X).inv =
        ((GammaCategory.baseIso (P := hoGammaCategory hA) (m := 1) X).hom ≫ eqToHom g) ≫
          eqToHom (pr_toCanonGamma_obj hA _ X).symm := by
      exact baseIso_levelFunctor_of_eq (P := hoGammaCategory hA) (toCanonGamma.map f₀) X
        (levelFunctor_toCanonGamma_obj hA f₀ X)
        ((congrArg (fun z => ((hoGammaCategory hA).pr z).obj _) toCanonGamma_map_unitHom).symm.trans
          (pr_toCanonGamma_obj hA _ _).symm)
        (hoGammaComp_obj A f₀ (SegalGamma.unitHom (1 : ℕ)) rfl X).symm g
        (pr_toCanonGamma_obj hA _ X).symm
    rw [hε]
    have e := isSum_toCanonGamma (m := 1) (SegalGamma.ofFun ![2])
      (a := f₀ ≫ SegalGamma.unitHom (1 : ℕ)) (b := 𝟙 _) (c := 𝟙 _)
      (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
      (SegalGamma.hom_ext (by decide))
    have p₁ := pr_toCanonGamma_obj hA (@CategoryStruct.id SegalGamma _ (1 : ℕ)) X
    have p₀ := pr_toCanonGamma_obj hA (f₀ ≫ SegalGamma.unitHom (1 : ℕ)) X
    have u := leftUnitor_pr (P := hoGammaCategory hA) hz e X g
    exact leftUnitor_of_eq (C := hoCat (A.obj (1 : ℕ))) hX p₀ p₁ p₁
      ((GammaCategory.baseIso (P := hoGammaCategory hA) (m := 1) X).hom ≫ eqToHom g)
      (GammaCategory.sumIso (P := hoGammaCategory hA) e X).hom
      (hoGammaIdIso A X).inv rfl (hoGammaIdIso A X).hom rfl u

end Published2.Links.HigherCat

import Canon.Lemmas.Links3.Proofs.HigherCat.Gamma

/-!
# Diagrams of n-uple simplicial spaces on Segal's category

A morphism of Segal's category is a based map of finite pointed sets, recorded in one of the two
forms of the category by its values away from the base point. The diagrams on `Γ × (Δ^op)^n` are
the functors from `Γ` to n-uple simplicial spaces.

## Main results

* `Published3.Links.GammaSpaces.homEquiv`: the morphisms correspond.
* `Published3.Links.GammaSpaces.gammaSpaceEquivalence`: the diagrams correspond.
* `Published3.Links.GammaSpaces.multiSimplicialSpace_eq`: the two categories of n-uple simplicial
  spaces are equal.
-/

universe u

open CategoryTheory HigherCat HigherCat.Bridge

namespace Published3.Links.GammaSpaces

/-- The morphisms of the two forms of Segal's category correspond: a based map is determined by its
values away from the base point. -/
def homEquiv (X Y : Canon.SegalGamma) :
    Canon.SegalGamma.Hom X Y ≃
      @Quiver.Hom HigherCat.SegalGamma _ X.card Y.card where
  toFun f := fromCanonGamma.map f
  invFun g := toCanonGamma.map g
  left_inv f := toCanonGamma_map_fromCanonGamma f
  right_inv g := fromCanonGamma_map_toCanonGamma g

/-- Away from the base point the based map of a morphism has the recorded values. -/
theorem homEquiv_apply_succ {X Y : Canon.SegalGamma} (f : Canon.SegalGamma.Hom X Y)
    (i : Fin X.card) :
    (homEquiv X Y f).hom.toFun i.succ = (finSuccEquiv _).symm (f.toFun i) :=
  rfl

/-- Identities and compositions correspond. -/
theorem homEquiv_comp {X Y Z : Canon.SegalGamma} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homEquiv X X (𝟙 X) = 𝟙 _ ∧ homEquiv X Z (f ≫ g) = homEquiv X Y f ≫ homEquiv Y Z g :=
  ⟨fromCanonGamma.map_id X, fromCanonGamma.map_comp f g⟩

/-- The two forms of Segal's category are equivalent, with equal objects. -/
def gammaEquivalence : Canon.SegalGamma ≌ HigherCat.SegalGamma :=
  .mk fromCanonGamma toCanonGamma (eqToIso Gamma.segalGamma_agreement.2.1.symm)
    (eqToIso Gamma.segalGamma_agreement.1)

/-- **Diagrams of n-uple simplicial spaces.**  The diagrams on `Γ × (Δ^op)^n` are the functors from
Segal's category to n-uple simplicial spaces. -/
def gammaSpaceEquivalence (n : ℕ) :
    Canon.GammaSpace.{u} n ≌ (HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{u} n) :=
  Functor.currying.symm.trans gammaEquivalence.congrLeft

/-- The functor of a diagram has as values the levels of the diagram. -/
theorem gammaSpaceEquivalence_obj {n : ℕ} (A : Canon.GammaSpace.{u} n) :
    (gammaSpaceEquivalence n).functor.obj A = ofGammaSpace A ∧
      ∀ m : ℕ, (ofGammaSpace A).obj m = A.level m :=
  ⟨rfl, fun _ => rfl⟩

/-- The two categories of n-uple simplicial spaces are equal. -/
theorem multiSimplicialSpace_eq (n : ℕ) :
    Cat.of (Canon.MultiSimplicialSpace.{u} n) = Cat.of (HigherCat.NUpleSimplicialSpace.{u} n) :=
  rfl

end Published3.Links.GammaSpaces

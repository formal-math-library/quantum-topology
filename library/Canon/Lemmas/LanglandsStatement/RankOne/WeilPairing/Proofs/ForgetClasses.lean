import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Proofs.ConstantTensor
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.GeneratorMultiplicative
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.ForgetConnection

/-!
# Classes of sheaves under forgetting the connection

The pullback of a sheaf from `T × Y_dR` to `T × Y` is natural in `Y`.  The pullback of the universal
local system on `LS × X_dR` to `LS × X` is that of the tautological bundle on `Maps(X, Z) × X`.

## Main results

* `LanglandsStatement.pullbackClass_toDeRham_comm`
* `LanglandsStatement.pullbackClass_toDeRham_universalBundle`
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet Limits AlgebraicGeometry DerivedGeometry InfinityCat

namespace LanglandsStatement

open ClassicalLanglands ClassicalPrestack DerivedGeometry.Prestack LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- Homotopic maps of the second factor pull classes back to the same classes. -/
theorem pullbackClass_prodMap_eq_of_comp (T : Prestack k) {A B B' C : Prestack k} {f : A ⟶ B}
    {g : B ⟶ C} {f' : A ⟶ B'} {g' : B' ⟶ C} (h : AreNaturallyEquivalentOver C.proj
      (Hom.points (f ≫ g)) (Hom.points (f' ≫ g'))) (c : SheafClasses (Prestack.prod T C)) :
    pullbackClass (Prestack.prod.map (𝟙 T) f) (pullbackClass (Prestack.prod.map (𝟙 T) g) c) =
      pullbackClass (Prestack.prod.map (𝟙 T) f')
        (pullbackClass (Prestack.prod.map (𝟙 T) g') c) := by
  have := animatedAlgebras.quasicategory k
  have := T.property.innerFibration
  have h₁ {D : Prestack k} (a : A ⟶ D) (b : D ⟶ C) :
      (Prestack.prod.map (𝟙 T) a ≫ Prestack.prod.map (𝟙 T) b) ≫ Prestack.prod.fst T C =
        Prestack.prod.fst T A := by
    rw [Category.assoc, Prestack.prod.map_fst, Category.comp_id, Prestack.prod.map_fst,
      Category.comp_id]
  have h₂ {D : Prestack k} (a : A ⟶ D) (b : D ⟶ C) :
      (Prestack.prod.map (𝟙 T) a ≫ Prestack.prod.map (𝟙 T) b) ≫ Prestack.prod.snd T C =
        Prestack.prod.snd T A ≫ a ≫ b := by
    rw [Category.assoc, Prestack.prod.map_snd, ← Category.assoc, Prestack.prod.map_snd,
      Category.assoc]
  rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass]
  refine congrArg (fun t : SheafClasses _ →* SheafClasses _ => t c)
    (pullbackClass_eq_of_areNaturallyEquivalentOver
      (InfinityCat.areNaturallyEquivalentOver_pairs T.property C.property ?_ ?_))
  · exact (congrArg₂ (AreNaturallyEquivalentOver T.proj) (congrArg Hom.points (h₁ f g)).symm
      (congrArg Hom.points (h₁ f' g')).symm).mp (CatTransfer.areNaturallyEquivalentOver_rfl _)
  · exact (congrArg₂ (AreNaturallyEquivalentOver C.proj) (congrArg Hom.points (h₂ f g)).symm
      (congrArg Hom.points (h₂ f' g')).symm).mp (CatTransfer.areNaturallyEquivalentOver_comp_left
        (Hom.points (Prestack.prod.snd T A)) h)

/-- **Forgetting connections is natural**, on classes of sheaves with parameters. -/
theorem pullbackClass_toDeRham_comm (T : Prestack k) {Y W : ClassicalPrestack k}
    (F : Y.toBasedCategory ⥤ᵇ W.toBasedCategory) (c : SheafClasses (Prestack.prod T W.deRham)) :
    pullbackClass (Prestack.prod.map (𝟙 T) (toPrestackMap F))
        (pullbackClass (Prestack.prod.map (𝟙 T) W.toDeRham) c) =
      pullbackClass (Prestack.prod.map (𝟙 T) Y.toDeRham)
        (pullbackClass (Prestack.prod.map (𝟙 T) (deRhamMap F)) c) :=
  pullbackClass_prodMap_eq_of_comp T (areNaturallyEquivalentOver_toDeRham F) c

variable (X : Over (Spec (CommRingCat.of k))) {Z : Prestack k}

/-- **The bundle of the universal local system** is the tautological bundle, along the map that
forgets connections. -/
theorem pullbackClass_toDeRham_universalBundle (L : (QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    pullbackClass (Prestack.prod.map (𝟙 (localSystems X Z)) (schemePrestack X).toDeRham)
        (sheafClass (universalBundle (X := X) L)) =
      pullbackClass (Prestack.prod.map (forgetConnection X Z) (𝟙 (schemePrestack X).toPrestack))
        (sheafClass (tautologicalLineBundle L (schemePrestack X).toPrestack)) := by
  have h {S S' : Prestack k} (f : S ⟶ S') :
      pullbackClass (Prestack.prod.map (𝟙 (maps S' Z)) f)
          (sheafClass (tautologicalLineBundle L S')) =
        pullbackClass (Prestack.prod.map (restrictMaps f Z) (𝟙 S))
          (sheafClass (tautologicalLineBundle L S)) := by
    rw [tautologicalLineBundle, tautologicalLineBundle, ← pullbackClass_sheafClass,
      ← pullbackClass_sheafClass, pullbackClass_pullbackClass, pullbackClass_pullbackClass]
    exact congrArg (fun f => pullbackClass f (sheafClass L))
      (ObjectProperty.hom_ext _ (prodMap_comp_eval f Z))
  exact h (schemePrestack X).toDeRham

end LanglandsStatement

end

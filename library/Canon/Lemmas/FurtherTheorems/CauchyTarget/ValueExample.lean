/-
Modular categories as values of homomorphisms to the Cauchy complete linear categories.
-/
import Canon.Lemmas.FurtherTheorems.CauchyTarget.AnomalyAction
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Comparison

/-!
# Modular categories as values

A modular category with roots of the anomaly is a modular object of the symmetric monoidal
bicategory of finite semisimple categories, and the inclusion of this bicategory into that of the
Cauchy complete categories has the category as its value at this object.

* `FurtherTheorems.CauchyTarget.exists_inclusion`: the modular objects of this bicategory are the modular
  categories with roots.
* `FurtherTheorems.CauchyTarget.exists_value_of_rootedCat`: the value at the modular object.
* `FurtherTheorems.CauchyTarget.exists_value_of_simple`: the action of the anomaly on the cylinder.
-/

universe u₁

open CategoryTheory Bicategory MonoidalCategory TensorCat FinSemisimpleLinCat DeligneSymMonBicat
open HandleCalculus.CompletedTensor BordismPresentation.Signature

namespace FurtherTheorems.CauchyTarget

variable {k : Type} [Field k]

/-- A braided equivalence for the cells of a pseudomonoid is one for the cells of its image under
the identity homomorphism. -/
theorem isBraidedEquivalenceOf_identityImage {V : DeligneSymMonBicat.{0, 0, u₁} k} {C : Type u₁}
    [Category.{0} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    {P : Pseudomonoid V.monoidal}
    {c : P.mul ≅ V.symmetric.braiding.bApp P.carrier P.carrier ≫ P.mul} {E : C ≌ P.carrier}
    (h : V.IsBraidedEquivalenceOf P.mul P.one P.assoc P.leftUnit P.rightUnit c E) :
    letI I := SymMonBicat.idHom V.toSymMonBicat
    V.IsBraidedEquivalenceOf _ _ (I.mapAssoc P) (I.mapLeftUnit P) (I.mapRightUnit P) (I.mapBraid c)
      E := by
  obtain ⟨hadd, hlin, τ, ε, hnat, hassoc, hleft, hright, hbraid⟩ := h
  refine ⟨hadd, hlin, τ, ε, hnat, fun X Y W => ?_, fun X => ?_, fun X => ?_, fun X Y => ?_⟩
  · exact (hassoc X Y W).trans (congrArg (fun s => _ ≫ _ ≫ s) (V.assocObj_id P _ _ _).symm)
  · exact (hleft X).trans (congrArg (fun s => _ ≫ _ ≫ s) (V.leftUnitObj_id P _).symm)
  · exact (hright X).trans (congrArg (fun s => _ ≫ _ ≫ s) (V.rightUnitObj_id P _).symm)
  · exact (hbraid X Y).trans (congrArg (fun s => _ ≫ s) (V.braidObj_id c _ _).symm)

/-- The modular category with roots which is made of a modular object of the finite semisimple
categories is associated to the inclusion of these categories into the Cauchy complete ones. -/
theorem isModularCategoryOf_of_data [IsAlgClosed k] {V : CompletedSymMonBicat k}
    {Z : SymmetricMonoidalHomomorphism (restriction V).toSymMonBicat V.toSymMonBicat}
    (hZ : (sameCells V).Homomorphism (SymMonBicat.idHom (restriction V).toSymMonBicat) Z)
    {D : ModularObjectData (restriction V).toSymMonBicat} (hD : D.IsModular)
    {Q : AnomalyRootedModularCat.{0, 0, 1} k} (hQ : IsRootedCategoryOfData (restriction V) D Q) :
    IsModularCategoryOf V Z D Q := by
  obtain ⟨E, _, _, hE, hθ, hroot⟩ := hQ
  have : IsIso (cylinderAnomaly D) :=
    ⟨D.bubble D.twist.inv (𝟙 _), (bubble_twistInv_comp_bubble_twist hD).2,
      (bubble_twistInv_comp_bubble_twist hD).1⟩
  let x : 𝟙 D.obj ≅ 𝟙 D.obj := asIso (cylinderAnomaly D)
  exact (isModularCategoryOf_iff V Q hZ hD).2
    ⟨x, E, rfl, isBraidedEquivalenceOf_identityImage (P := (balancedPart hD.1).toPseudomonoid) hE,
      fun X => (hθ X).trans ((restriction V).appIso_mapTwist_id D.twist _).symm,
      fun s => ((restriction V).appIso_mapTwist_id x _).trans (hroot s)⟩

/-- The modular objects of the finite semisimple categories are the modular categories with roots of
the anomaly: each makes one of its category, associated to the inclusion into the Cauchy complete
categories, and each is made of some modular object. -/
theorem exists_inclusion [IsAlgClosed k] (V : CompletedSymMonBicat k) :
    ∃ (M : SymMonBicat.{1, 1, 2}) (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat),
      (∀ D : ModularObjectData M, D.IsModular →
        ∃ Q : AnomalyRootedModularCat.{0, 0, 1} k, IsModularCategoryOf V Z D Q) ∧
        ∀ Q : AnomalyRootedModularCat.{0, 0, 1} k, ∃ D, IsModularCategoryOf V Z D Q := by
  obtain ⟨Z, hZ⟩ := exists_extension V (SymMonBicat.idHom (restriction V).toSymMonBicat)
  refine ⟨_, Z, fun D hD => ?_, fun Q => ?_⟩
  · obtain ⟨Q, hQ⟩ := exists_rootedCat_of_data (restriction V) D hD hD.1.2.2.2.1
    exact ⟨Q, isModularCategoryOf_of_data hZ hD hQ⟩
  · obtain ⟨D, hD, -, hQ⟩ := exists_data_of_rootedCat (restriction V) Q
    exact ⟨D, isModularCategoryOf_of_data hZ hD hQ⟩

/-- Every modular category with roots of the anomaly is that of a modular object of the finite
semisimple categories, and it is associated to the inclusion of these categories into the Cauchy
complete ones. -/
theorem exists_inclusion_of_rootedCat [IsAlgClosed k] (V : CompletedSymMonBicat k)
    (Q : AnomalyRootedModularCat.{0, 0, 1} k) :
    ∃ (D : ModularObjectData (restriction V).toSymMonBicat)
      (Z : SymmetricMonoidalHomomorphism (restriction V).toSymMonBicat V.toSymMonBicat),
      (sameCells V).Homomorphism (SymMonBicat.idHom (restriction V).toSymMonBicat) Z ∧
        D.IsModular ∧ IsRootedCategoryOfData (restriction V) D Q ∧ IsModularCategoryOf V Z D Q := by
  obtain ⟨D, hD, -, hQ⟩ := exists_data_of_rootedCat (restriction V) Q
  obtain ⟨Z, hZ⟩ := exists_extension V (SymMonBicat.idHom (restriction V).toSymMonBicat)
  exact ⟨D, Z, hZ, hD, hQ, isModularCategoryOf_of_data hZ hD hQ⟩

/-- Every modular category with roots of the anomaly is associated to a symmetric monoidal
homomorphism to the Cauchy complete linear categories, at a modular object of its source, and is
linearly equivalent to the value at this object. -/
theorem exists_value_of_rootedCat [IsAlgClosed k] (V : CompletedSymMonBicat k)
    (Q : AnomalyRootedModularCat.{0, 0, 1} k) :
    ∃ (M : SymMonBicat.{1, 1, 2}) (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat)
      (D : ModularObjectData M), IsModularCategoryOf V Z D Q ∧
        ∃ E : Q.carrier ≌ (value V Z D.obj).carrier, E.functor.Additive ∧ E.functor.Linear k := by
  obtain ⟨D, Z, -, -, -, h⟩ := exists_inclusion_of_rootedCat V Q
  obtain ⟨_, E, _, hE, _⟩ := id h
  obtain ⟨hadd, hlin, _⟩ := hE
  exact ⟨_, Z, D, h, E, hadd, hlin⟩

/-- A 2-cell which acts by a scalar on a finite semisimple category acts by it on the same category
among the Cauchy complete ones. -/
theorem appIso_eq_smul_of_same {A₀ : SemisimpleLinCat k} {A : TwoVect.{0, 0, 1} k}
    (hA : SameObj A₀ A) {x₀ : 𝟙 A₀ ≅ 𝟙 A₀} {x : 𝟙 A ≅ 𝟙 A} (hx : (same k).Iso x₀ x) {a : k}
    (h : ∀ y : A₀, (FinSemisimpleLinCat.appIso x₀ y).hom = a • 𝟙 y) (y : Ob A) :
    (appIso x y).hom = a • 𝟙 y := by
  cases hA
  obtain rfl := eq_inclIso hx
  exact h y

/-- For a modular category with simple unit object the anomaly on the cylinder acts on every object
of the value by the root of the anomaly. -/
theorem exists_value_of_simple [IsAlgClosed k] (V : CompletedSymMonBicat k)
    {Q : AnomalyRootedModularCat.{0, 0, 1} k} (hs : Simple (𝟙_ Q.carrier)) {a : k}
    (ha : ∀ s, Q.root s = a) :
    ∃ (M : SymMonBicat.{1, 1, 2}) (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat)
      (D : ModularObjectData M) (E : Q.carrier ≌ Ob (Z.obj D.obj)) (x : 𝟙 D.obj ≅ 𝟙 D.obj),
      IsModularCategoryOf V Z D Q ∧ E.functor.Additive ∧ E.functor.Linear k ∧
        (∀ X, E.functor.map (Q.twist.hom.app X) =
          (appIso (Z.mapTwist D.twist) (E.functor.obj X)).hom) ∧
        x.hom = cylinderAnomaly D ∧ ∀ y, (appIso (Z.mapTwist x) y).hom = a • 𝟙 y := by
  obtain ⟨D, Z, hZ, hD, hQ, h⟩ := exists_inclusion_of_rootedCat V Q
  obtain ⟨_, E, x, hE, hx, ht, -⟩ := id h
  obtain ⟨hadd, hlin, _⟩ := hE
  refine ⟨_, Z, D, E, x, h, hadd, hlin, ht, hx, ?_⟩
  let A : SemisimpleLinCat k := D.obj
  exact appIso_eq_smul_of_same (hZ.obj D.obj).out ((sameCells V).iso_mapTwist x) fun y =>
    ((restriction V).appIso_mapTwist_id x y).trans <|
      (congrArg (fun t : 𝟙 A ⟶ 𝟙 A => NatTrans.app t y) hx).trans
        (app_bubble_twist_of_simple hD.1 hQ hs ha y)

end FurtherTheorems.CauchyTarget

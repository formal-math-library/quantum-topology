import Canon.Bridge.Proofs.InfinityCat.Rigid.BilinearEdges
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.TensorUnit
import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.PrLTensor.Members
import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison

/-!
# Classes of morphisms of families of presentable infinity-categories

A morphism of families of presentable infinity-categories gives a functor between the products of
the members.  In the homotopy category of the operad, a morphism to a one-member family that uses
every member of its source is determined by this functor up to natural equivalence.

## Main definitions and results

* `InfinityCat.PrLTensor.functorOfHom`: the functor out of the product of all members.
* `InfinityCat.PrLTensor.homClass_eq_of_areNaturallyEquivalent`
* `InfinityCat.PrLTensor.areNaturallyEquivalent_functorOfHom`: the converse.
* `InfinityCat.PrLTensor.comp_pairHom_eq`: composites with a functor of two variables.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  SimplicialCategory
open InfinityCat.Operators

noncomputable section

namespace InfinityCat

/-- The product takes the vertex of a morphism of families to that of its functor. -/
theorem CatFamily.product_map_homEquiv' {X Y : CatFamily.{u}} (f : X ⟶ Y) :
    (product.map X Y).app _ (homEquiv' X Y f) =
      homEquiv' (productObj X) (productObj Y) (productHom f) :=
  (CoherentNerve.map_app_homEquiv' product f).trans (congrArg _ (piSSet_hom_ext fun _ => rfl))

namespace PrLTensor

open PresentableFamily

variable (hM : IsSymmetricMonoidal proj.{w, u}) {A B C : subcategory.{w, u}.Obj}
  {X Y Z : PresentableObj.{w, u}}

/-- The functor between the products of the members. -/
abbrev productFunctor (f : A ⟶ B) :
    piSSet (toCatFamily A).member ⟶ piSSet (toCatFamily B).member :=
  CatFamily.productHom (show toCatFamily A ⟶ toCatFamily B from f.1)

/-- The functor of products of a composite. -/
theorem productFunctor_comp (f : A ⟶ B) (g : B ⟶ C) :
    productFunctor (f ≫ g) = productFunctor f ≫ productFunctor g := by
  refine piSSet_hom_ext fun k => ?_
  ext c x
  exact CatFamily.operation_comp_app _ _ _ _ _

/-- The product takes an edge of a mapping object to one between the functors. -/
theorem δ_product_map {f : A ⟶ B} (i : Fin 2) (e : (sHom A B) _⦋1⦌)
    (h : (sHom A B).δ i e = homEquiv' A B f) :
    (sHom (CatFamily.productObj (toCatFamily A)) (CatFamily.productObj (toCatFamily B))).δ i
        ((CatFamily.product.map (toCatFamily A) (toCatFamily B)).app (op ⦋1⦌) e.1) =
      homEquiv' (CatFamily.productObj (toCatFamily A)) (CatFamily.productObj (toCatFamily B))
        (productFunctor f) :=
  (δ_naturality_apply (CatFamily.product.map (toCatFamily A) (toCatFamily B)) i e.1).symm.trans
    ((congrArg (fun z => (CatFamily.product.map (toCatFamily A) (toCatFamily B)).app (op ⦋0⦌) z)
      (congrArg Subtype.val (h.trans (subcategory.{w, u}.homEquiv'_val f)))).trans
        (CatFamily.product_map_homEquiv' (show toCatFamily A ⟶ toCatFamily B from f.1)))

/-- Morphisms of one class have naturally equivalent functors. -/
theorem areNaturallyEquivalent_productFunctor {f g : A ⟶ B}
    (h : homClass hM f = homClass hM g) :
    AreNaturallyEquivalent (productFunctor f) (productFunctor g) := by
  obtain ⟨e, h₁, h₀⟩ :=
    (CoherentNerve.homMk_nerveEdge_eq_iff (C := subcategory.{w, u}.Obj) f g).1 h.symm
  exact CatTransfer.areNaturallyEquivalent_of_edge _ (δ_product_map 1 e h₁) (δ_product_map 0 e h₀)

/-- Every morphism between the classes of families is the class of a morphism of families. -/
theorem exists_homClass_eq (m : familyClass hM A ⟶ familyClass hM B) :
    ∃ f : A ⟶ B, homClass hM f = m := by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
  obtain ⟨f, hf⟩ := CoherentNerve.exists_nerveEdge_eq e
  exact ⟨f, congrArg Truncated.HomotopyCategory.homMk (congrArg Edge.toTruncated (Edge.ext hf))⟩

/-- The functor out of the product of all members that a morphism to a one-member family gives. -/
abbrev functorOfHom (f : A ⟶ single Z) : piSSet (toCatFamily A).member ⟶ Z.carrier :=
  productFunctor f ≫ piSSetProj (X := (toCatFamily (single Z)).member) (0 : Fin 1)

/-- The functor of a composite of maps of families. -/
theorem functorOfHom_comp (f : A ⟶ B) (g : B ⟶ single Z) :
    functorOfHom (f ≫ g) = productFunctor f ≫ functorOfHom g :=
  (congrArg (· ≫ _) (productFunctor_comp f g)).trans (Category.assoc _ _ _)

/-- The functor of the map to a member is the projection. -/
theorem functorOfHom_memberHom (i : Fin A.1) :
    functorOfHom (memberHom A i) = piSSetProj (X := (toCatFamily A).member) i :=
  congrArg (· ≫ piSSetProj (X := (toCatFamily (single (A.2 i))).member) (0 : Fin 1))
    (productHom_memberHom A i)

/-- The functor of the identity. -/
theorem functorOfHom_id : functorOfHom (𝟙 (single X)) =
    piSSetProj (X := (toCatFamily (single X)).member) (0 : Fin 1) := by
  ext c x
  exact ConcreteCategory.congr_hom (congr_app
    (CatFamily.operation_id (toCatFamily (single X)) (0 : Fin 1)) c)
      (fun p : {i : Fin 1 // some i = some (0 : Fin 1)} => x p.1)

/-- Dropping a member and picking an object gives a constant functor. -/
theorem functorOfHom_objectHom (z : Z.carrier _⦋0⦌) :
    functorOfHom (dropHom X ≫ objectHom Z z) = SSet.const z := by
  ext c x
  refine (CatFamily.operation_comp_app (dropHom X).1 (objectHom Z z).1 (0 : Fin 1) c
    (fun p => x p.1)).trans ?_
  exact ConcreteCategory.congr_hom (congr_app (CatFamily.operation_homMk
    (X := toCatFamily emptyFamily.{w, u}) (Y := toCatFamily (single Z)) (FinPtd.fold.{u} 0)
    (fun _ => SSet.const z) (0 : Fin 1)) c) _

/-- **Morphisms to a one-member family that use every member have one class if their functors are
naturally equivalent.** -/
theorem homClass_eq_of_areNaturallyEquivalent {f g : A ⟶ single Z}
    (hf : ∀ i, CatFamily.index f.1 i = some (0 : Fin 1))
    (hg : ∀ i, CatFamily.index g.1 i = some (0 : Fin 1))
    (h : AreNaturallyEquivalent (functorOfHom f) (functorOfHom g)) :
    homClass hM f = homClass hM g := by
  obtain ⟨⟨α, F⟩, hF⟩ := f
  obtain ⟨⟨β, G⟩, hG⟩ := g
  obtain rfl : α = fun _ => some (0 : Fin 1) := funext hf
  obtain rfl : β = fun _ => some (0 : Fin 1) := funext hg
  let I (j : Fin 1) := (toCatFamily A).inputs (fun _ => some (0 : Fin 1)) j
  have key : ∀ j : Fin 1, AreNaturallyEquivalent ((homEquiv' (I j) _).symm (F j).1)
      ((homEquiv' (I j) _).symm (G j).1) := fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact h.comp_left (piSSetLift (X := (toCatFamily A).member) fun i => piSSetProj
      (X := fun p : {i : Fin (toCatFamily A).card // some (0 : Fin 1) = some (0 : Fin 1)} =>
        (toCatFamily A).member p.1) ⟨i, rfl⟩)
  choose s hs₁ hs₀ using fun j : Fin 1 => CatObj.exists_edge_mappingSpace
    (A := ⟨I j, inferInstance⟩) (B := (toCatFamily (single Z)).2 j) (key j)
  let e : (sHom (toCatFamily A) (toCatFamily (single Z))) _⦋1⦌ := ⟨fun _ => some (0 : Fin 1), s⟩
  have h₁ : (sHom (toCatFamily A) (toCatFamily (single Z))).δ 1 e =
      ⟨fun _ => some (0 : Fin 1), F⟩ :=
    Sigma.ext rfl (heq_of_eq (funext fun j => (hs₁ j).trans (Subtype.ext
      ((homEquiv' (I j) ((toCatFamily (single Z)).member j)).apply_symm_apply (F j).1))))
  have h₀ : (sHom (toCatFamily A) (toCatFamily (single Z))).δ 0 e =
      ⟨fun _ => some (0 : Fin 1), G⟩ :=
    Sigma.ext rfl (heq_of_eq (funext fun j => (hs₀ j).trans (Subtype.ext
      ((homEquiv' (I j) ((toCatFamily (single Z)).member j)).apply_symm_apply (G j).1))))
  have hv (H : CatFamily.mapObj (toCatFamily A) (toCatFamily (single Z)) _⦋0⦌) :=
    (SSet.unitHomEquiv (CatFamily.mapObj (toCatFamily A)
      (toCatFamily (single Z)))).apply_symm_apply H
  refine ((CoherentNerve.homMk_nerveEdge_eq_iff (C := subcategory.{w, u}.Obj) _ _).2
    ⟨⟨e, mem_fullSubcomplex_of_edge (Edge.mk e h₁ h₀) (hF (𝟙 _)) (hG (𝟙 _))⟩, ?_, ?_⟩).symm
  · exact (Subtype.ext (h₁.trans (hv ⟨fun _ => some (0 : Fin 1), F⟩).symm)).trans
      (subcategory.{w, u}.homEquiv'_val _).symm
  · exact (Subtype.ext (h₀.trans (hv ⟨fun _ => some (0 : Fin 1), G⟩).symm)).trans
      (subcategory.{w, u}.homEquiv'_val _).symm

section Lifts

/-- A morphism of families lies over its map of pointed finite sets. -/
theorem map_homClass (f : A ⟶ B) : (homotopyIndex proj.{w, u}).map (homClass hM f) =
    (show FinPtd.of.{u + 1} A.1 ⟶ FinPtd.of B.1 from CatFamily.index f.1) :=
  Arrow.mk_injective _ _ (homotopyIndex_map_homClass hM f)

/-- The class of a map of families lies over its map of pointed sets. -/
theorem isHomLift_homClass (f : A ⟶ B) : (homotopyIndex proj.{w, u}).IsHomLift
    (show FinPtd.of.{u + 1} A.1 ⟶ FinPtd.of B.1 from CatFamily.index f.1) (homClass hM f) := by
  rw [← map_homClass hM f]
  exact IsHomLift.map _ _

/-- A map of families whose class lies over a map of pointed sets has that map. -/
theorem index_eq_of_isHomLift {f : A ⟶ B} {φ : FinPtd.of.{u + 1} A.1 ⟶ FinPtd.of B.1}
    (h : (homotopyIndex proj.{w, u}).IsHomLift φ (homClass hM f)) : CatFamily.index f.1 = φ :=
  (map_homClass hM f).symm.trans (@IsHomLift.eq_of_isHomLift _ _ _ _ (homotopyIndex proj.{w, u})
    (familyClass hM A) (familyClass hM B) φ (homClass hM f) h).symm

/-- CoCartesian edges have coCartesian classes. -/
theorem isStronglyCocartesian_homClass {f : A ⟶ B} (hf : IsCoCartesianEdge proj.{w, u}
      ((CoherentNerve.ofNerve subcategory.{w, u}.Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) :
    (homotopyIndex proj.{w, u}).IsStronglyCocartesian
      (show FinPtd.of.{u + 1} A.1 ⟶ FinPtd.of B.1 from CatFamily.index f.1) (homClass hM f) := by
  have h : Operators.IsUniversalArrow (homotopyIndex proj.{w, u}) (homClass hM f) :=
    isUniversalArrow_edgeClass (symmetricMonoidal hM) hf
  exact h.isStronglyCocartesian (isHomLift_homClass hM f)

/-- The class of the map to a member is strongly cocartesian. -/
theorem isStronglyCocartesian_memberHom (i : Fin A.1) :
    (homotopyIndex proj.{w, u}).IsStronglyCocartesian (FinPtd.rho.{u + 1} A.1 i)
      (homClass hM (memberHom A i)) :=
  isStronglyCocartesian_homClass hM
    (isCoCartesianEdge_of_isUniversalHom _ (isUniversalHom_memberHom A i))

end Lifts

section Pairs

/-- The projections of a family of two. -/
def pairClass (X Y : PresentableObj.{w, u}) : ∀ i : Fin 2, familyClass hM (pairFamily X Y) ⟶
    ![familyClass hM (single X), familyClass hM (single Y)] i := fun i => match i with
  | 0 => homClass hM (memberHom (pairFamily X Y) 0)
  | 1 => homClass hM (memberHom (pairFamily X Y) 1)

/-- The maps of a pair to its members form a tuple of operators. -/
theorem isOperatorTuple_pairClass (X Y : PresentableObj.{w, u}) :
    IsOperatorTuple (homotopyIndex proj.{w, u}) (pairClass hM X Y) := fun i => match i with
  | 0 => isStronglyCocartesian_memberHom hM (A := pairFamily X Y) 0
  | 1 => isStronglyCocartesian_memberHom hM (A := pairFamily X Y) 1

/-- A morphism to a family of two is given by its components. -/
theorem exists_comp_pairClass (φ : Fin A.1 → Option (Fin 2))
    {f : familyClass hM A ⟶ familyClass hM (single X)}
    {g : familyClass hM A ⟶ familyClass hM (single Y)} {α β : FinPtd.of.{u + 1} A.1 ⟶ FinPtd.of 1}
    (hf : (homotopyIndex proj.{w, u}).IsHomLift α f)
    (hg : (homotopyIndex proj.{w, u}).IsHomLift β g)
    (hα : ofFun φ ≫ FinPtd.rho.{u + 1} 2 0 = α) (hβ : ofFun φ ≫ FinPtd.rho.{u + 1} 2 1 = β) :
    ∃ h : familyClass hM A ⟶ familyClass hM (pairFamily X Y),
      (homotopyIndex proj.{w, u}).IsHomLift (ofFun φ) h ∧
        h ≫ pairClass hM X Y 0 = f ∧ h ≫ pairClass hM X Y 1 = g := by
  subst hα hβ
  let F : ∀ i : Fin 2, familyClass hM A ⟶
      ![familyClass hM (single X), familyClass hM (single Y)] i := fun i =>
    match i with
    | 0 => f
    | 1 => g
  obtain ⟨h, ⟨h₁, h₂⟩, -⟩ := (isOperatorCategory_homotopyIndex
    (symmetricMonoidal hM)).existsUnique_components (pairClass hM X Y) rfl
      (isOperatorTuple_pairClass hM X Y) (familyClass hM A) (ofFun φ) F (fun i => match i with
        | 0 => hf
        | 1 => hg)
  exact ⟨h, h₁, h₂ 0, h₂ 1⟩

/-- The morphism of a functor of two variables. -/
abbrev pairHom (P : X.carrier ⊗ Y.carrier ⟶ Z.carrier)
    (hP : PreservesColimitsInEachVariable.{w} P) : pairFamily X Y ⟶ single Z :=
  bilinearHom X.isPresentable Y.isPresentable Z.isPresentable P hP

/-- The functor of a map out of a pair. -/
theorem functorOfHom_pairHom (P : X.carrier ⊗ Y.carrier ⟶ Z.carrier)
    (hP : PreservesColimitsInEachVariable.{w} P) : functorOfHom (pairHom P hP) =
      lift (piSSetProj (X := (toCatFamily (pairFamily X Y)).member) (0 : Fin 2))
        (piSSetProj (X := (toCatFamily (pairFamily X Y)).member) (1 : Fin 2)) ≫ P := by
  ext c x
  exact ConcreteCategory.congr_hom (congr_app (CatFamily.operation_homMk
    (X := toCatFamily (pairFamily X Y)) (Y := toCatFamily (single Z)) (FinPtd.fold.{u} 2)
    (bilinearOperation X.isPresentable Y.isPresentable P) (0 : Fin 1)) c)
      (fun p : {i : Fin 2 // some (0 : Fin 1) = some (0 : Fin 1)} => x p.1)

variable {a : familyClass hM A ⟶ familyClass hM (pairFamily X Y)} {f : A ⟶ single X}
  {g : A ⟶ single Y} (hf : a ≫ pairClass hM X Y 0 = homClass hM f)
  (hg : a ≫ pairClass hM X Y 1 = homClass hM g) {P : X.carrier ⊗ Y.carrier ⟶ Z.carrier}
  (hP : PreservesColimitsInEachVariable.{w} P) {k : A ⟶ single Z}

include hf hg

/-- The functor of a composite with a functor of two variables. -/
theorem areNaturallyEquivalent_functorOfHom (hk : homClass hM k = a ≫ homClass hM (pairHom P hP)) :
    AreNaturallyEquivalent (functorOfHom k) (lift (functorOfHom f) (functorOfHom g) ≫ P) := by
  obtain ⟨b, rfl⟩ := exists_homClass_eq hM a
  have h : ∀ {V : PresentableObj.{w, u}} (m : pairFamily X Y ⟶ single V) (l : A ⟶ single V),
      homClass hM b ≫ homClass hM m = homClass hM l →
        AreNaturallyEquivalent (productFunctor b ≫ functorOfHom m) (functorOfHom l) :=
    fun m l e => by
      rw [← functorOfHom_comp]
      exact (areNaturallyEquivalent_productFunctor hM
        ((homClass_comp hM b m).trans e)).comp_right _
  have h₀ := h (memberHom (pairFamily X Y) 0) _ hf
  have h₁ := h (memberHom (pairFamily X Y) 1) _ hg
  have h₂ := h _ _ hk.symm
  rw [functorOfHom_memberHom] at h₀ h₁
  rw [functorOfHom_pairHom] at h₂
  exact h₂.symm.trans ((h₀.prod_lift h₁).comp_right P)

/-- **A composite with a functor of two variables** is determined by its functor. -/
theorem comp_pairHom_eq {φ : Fin A.1 → Option (Fin 2)}
    (ha : (homotopyIndex proj.{w, u}).IsHomLift (ofFun φ) a) (hφ : ∀ i, (φ i).isSome)
    (hi : ∀ i, CatFamily.index k.1 i = some (0 : Fin 1))
    (h : AreNaturallyEquivalent (lift (functorOfHom f) (functorOfHom g) ≫ P) (functorOfHom k)) :
    a ≫ homClass hM (pairHom P hP) = homClass hM k := by
  obtain ⟨l, hl⟩ := exists_homClass_eq hM (a ≫ homClass hM (pairHom P hP))
  rw [← hl]
  refine homClass_eq_of_areNaturallyEquivalent hM (fun i => ?_) hi
    ((areNaturallyEquivalent_functorOfHom hM hf hg hP hl).trans h)
  refine (congrFun (index_eq_of_isHomLift hM (f := l) (φ := ofFun φ ≫ FinPtd.fold.{u + 1} 2)
    (hl.symm ▸ @IsHomLift.comp _ _ _ _ (homotopyIndex proj.{w, u}) _ _ _ _ _ _ _ _ a _ ha
      (isHomLift_homClass hM (pairHom P hP)))) i).trans ?_
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hφ i)
  exact congrArg (Option.bind · (FinPtd.fold.{u + 1} 2)) hj

end Pairs

end PrLTensor

end InfinityCat

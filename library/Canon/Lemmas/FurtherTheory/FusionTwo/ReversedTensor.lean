import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.Lemmas.Bicategory.PointwiseEquivalence

/-!
# The tensor product in the other order

A tensor product with an associator gives another one, `(X, Y) ↦ Y ⊗ X`, whose associator is the
inverse one at the factors in the other order; the unit stays and the unitors change places. On a
bicategory in which parallel 1-cells are isomorphic and parallel invertible 2-cells are equal this is
a monoidal structure.

## Main definitions

* `FurtherTheory.reverseTensor`: the tensor product in the other order.
* `FurtherTheory.reverseAssociator`, `FurtherTheory.reverseUnit`: the same with its associator, and its
  unit.
* `FurtherTheory.ofUniqueCells`: a tensor product with associator and unitors as a monoidal structure
  when 2-cells are unique.
-/

universe w v u w' v' u'

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherTheory

variable {B : Type u'} [Bicategory.{w', v'} B] {M : Type u} [Bicategory.{w, v} M]

/-- The tensor product in the other order. -/
def reverseTensor (T : M × M ⥤ᵖ M) : M × M ⥤ᵖ M :=
  (Bicategory.Prod.swap M M).toPseudofunctor.comp T

/-- The image of an identity in front of another 2-cell changes nothing. -/
theorem map₂_id_comp (F : B ⥤ᵖ M) {a b : B} (f : a ⟶ b) {h : F.obj a ⟶ F.obj b} (η : F.map f ⟶ h) :
    F.map₂ (𝟙 f) ≫ η = η := by
  rw [F.map₂_id, Category.id_comp]

/-- The components of an equivalence of pseudofunctors are equivalences. -/
theorem isEquivalence_app {P Q : B ⥤ᵖ M} {θ : P ⟶ Q} (h : Bicategory.IsEquivalence θ) (X : B) :
    Bicategory.IsEquivalence (θ.app X) := by
  obtain ⟨φ, ⟨η⟩, ⟨ε⟩⟩ := h
  exact ⟨φ.app X, ⟨⟨η.hom.as.app X, η.inv.as.app X, congrArg (fun t => t.as.app X) η.hom_inv_id,
      congrArg (fun t => t.as.app X) η.inv_hom_id⟩⟩,
    ⟨⟨ε.hom.as.app X, ε.inv.as.app X, congrArg (fun t => t.as.app X) ε.hom_inv_id,
      congrArg (fun t => t.as.app X) ε.inv_hom_id⟩⟩⟩

section Constraints

variable (T : M × M ⥤ᵖ M)

/-- The unit constraint of `Z ⊗ (Y ⊗ X)`, read as a bracketing to the left. -/
theorem tensorLeftAssoc_reverse_mapId (X : (M × M) × M) :
    ((tensorLeftAssoc (reverseTensor T)).mapId X).hom =
      ((tensorRightAssoc T).mapId ((X.2, X.1.2), X.1.1)).hom := by
  let R := ((Pseudofunctor.id M).prod T).comp T
  let Y : M × (M × M) := (X.2, (X.1.2, X.1.1))
  refine Eq.trans ?_ (map₂_id_comp R (𝟙 Y) (R.mapId Y).hom).symm
  exact congrArg₂ (fun a b => T.map₂ (f := 𝟙 X.2 ×ₘ T.map (𝟙 X.1.2 ×ₘ 𝟙 X.1.1))
    (g := 𝟙 X.2 ×ₘ 𝟙 (T.obj (X.1.2, X.1.1))) (𝟙 (𝟙 X.2) ×ₘ a) ≫ b)
    (map₂_id_comp T _ (T.mapId (X.1.2, X.1.1)).hom)
    (map₂_id_comp T _ (T.mapId (X.2, T.obj (X.1.2, X.1.1))).hom)

/-- The unit constraint of `(Z ⊗ Y) ⊗ X`, read as a bracketing to the right. -/
theorem tensorRightAssoc_reverse_mapId (X : (M × M) × M) :
    ((tensorRightAssoc (reverseTensor T)).mapId X).hom =
      ((tensorLeftAssoc T).mapId ((X.2, X.1.2), X.1.1)).hom := by
  let R := ((Pseudofunctor.id M).prod (reverseTensor T)).comp (reverseTensor T)
  let Y : M × (M × M) := (X.1.1, (X.1.2, X.2))
  refine (map₂_id_comp R (𝟙 Y) (R.mapId Y).hom).trans ?_
  exact congrArg₂ (fun a b => T.map₂ (f := T.map (𝟙 X.2 ×ₘ 𝟙 X.1.2) ×ₘ 𝟙 X.1.1)
    (g := 𝟙 (T.obj (X.2, X.1.2)) ×ₘ 𝟙 X.1.1) (a ×ₘ 𝟙 (𝟙 X.1.1)) ≫ b)
    (map₂_id_comp T _ (T.mapId (X.2, X.1.2)).hom)
    (map₂_id_comp T _ (T.mapId (T.obj (X.2, X.1.2), X.1.1)).hom)

/-- The unit constraint of `X ↦ X ⊗ I`, read as tensoring on the left in the other order. -/
theorem sectR_reverse_mapId (I X : M) :
    (((Bicategory.Prod.sectR I M).toPseudofunctor.comp (reverseTensor T)).mapId X).hom =
      (((Bicategory.Prod.sectL M I).toPseudofunctor.comp T).mapId X).hom :=
  congrArg (fun η => T.map₂ (𝟙 (𝟙 (X, I))) ≫ η) (map₂_id_comp T (𝟙 (X, I)) (T.mapId (X, I)).hom)

/-- The unit constraint of `X ↦ I ⊗ X`, read as tensoring on the right in the other order. -/
theorem sectL_reverse_mapId (I X : M) :
    (((Bicategory.Prod.sectL M I).toPseudofunctor.comp (reverseTensor T)).mapId X).hom =
      (((Bicategory.Prod.sectR I M).toPseudofunctor.comp T).mapId X).hom :=
  congrArg (fun η => T.map₂ (𝟙 (𝟙 (I, X))) ≫ η) (map₂_id_comp T (𝟙 (I, X)) (T.mapId (I, X)).hom)

/-- The composition constraint of `X ↦ X ⊗ I`, read as tensoring on the left in the other order. -/
theorem sectR_reverse_mapComp (I : M) {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (((Bicategory.Prod.sectR I M).toPseudofunctor.comp (reverseTensor T)).mapComp f g).hom =
      (((Bicategory.Prod.sectL M I).toPseudofunctor.comp T).mapComp f g).hom :=
  congrArg₂ (fun (ι : 𝟙 I ⟶ 𝟙 I ≫ 𝟙 I) η => T.map₂ (f := (f ≫ g) ×ₘ 𝟙 I)
    (g := (f ≫ g) ×ₘ (𝟙 I ≫ 𝟙 I)) (𝟙 (f ≫ g) ×ₘ ι) ≫ η) unitors_inv_equal.symm
      (map₂_id_comp T _ (T.mapComp (f ×ₘ 𝟙 I) (g ×ₘ 𝟙 I)).hom)

/-- The composition constraint of `X ↦ I ⊗ X`, read as tensoring on the right in the other order. -/
theorem sectL_reverse_mapComp (I : M) {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (((Bicategory.Prod.sectL M I).toPseudofunctor.comp (reverseTensor T)).mapComp f g).hom =
      (((Bicategory.Prod.sectR I M).toPseudofunctor.comp T).mapComp f g).hom :=
  congrArg₂ (fun (ι : 𝟙 I ⟶ 𝟙 I ≫ 𝟙 I) η => T.map₂ (f := 𝟙 I ×ₘ (f ≫ g))
    (g := (𝟙 I ≫ 𝟙 I) ×ₘ (f ≫ g)) (ι ×ₘ 𝟙 (f ≫ g)) ≫ η) unitors_inv_equal
      (map₂_id_comp T _ (T.mapComp (𝟙 I ×ₘ f) (𝟙 I ×ₘ g)).hom)

variable {X Y Z : (M × M) × M} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The composition constraint of `Z ⊗ (Y ⊗ X)`, read as a bracketing to the left. -/
theorem tensorLeftAssoc_reverse_mapComp :
    ((tensorLeftAssoc (reverseTensor T)).mapComp f g).hom =
      ((tensorRightAssoc T).mapComp ((f.2 ×ₘ f.1.2) ×ₘ f.1.1) ((g.2 ×ₘ g.1.2) ×ₘ g.1.1)).hom := by
  let R := ((Pseudofunctor.id M).prod T).comp T
  let u : ((X.2, (X.1.2, X.1.1)) : M × (M × M)) ⟶ (Y.2, (Y.1.2, Y.1.1)) := f.2 ×ₘ (f.1.2 ×ₘ f.1.1)
  let v : ((Y.2, (Y.1.2, Y.1.1)) : M × (M × M)) ⟶ (Z.2, (Z.1.2, Z.1.1)) := g.2 ×ₘ (g.1.2 ×ₘ g.1.1)
  refine Eq.trans ?_ (map₂_id_comp R (u ≫ v) (R.mapComp u v).hom).symm
  exact congrArg₂ (fun a b => T.map₂
      (f := (f.2 ≫ g.2) ×ₘ T.map ((f.1.2 ≫ g.1.2) ×ₘ (f.1.1 ≫ g.1.1)))
      (g := (f.2 ≫ g.2) ×ₘ (T.map (f.1.2 ×ₘ f.1.1) ≫ T.map (g.1.2 ×ₘ g.1.1)))
      (𝟙 (f.2 ≫ g.2) ×ₘ a) ≫ b)
    (map₂_id_comp T _ (T.mapComp (f.1.2 ×ₘ f.1.1) (g.1.2 ×ₘ g.1.1)).hom)
    (map₂_id_comp T _ (T.mapComp (f.2 ×ₘ T.map (f.1.2 ×ₘ f.1.1))
      (g.2 ×ₘ T.map (g.1.2 ×ₘ g.1.1))).hom)

/-- The composition constraint of `(Z ⊗ Y) ⊗ X`, read as a bracketing to the right. -/
theorem tensorRightAssoc_reverse_mapComp :
    ((tensorRightAssoc (reverseTensor T)).mapComp f g).hom =
      ((tensorLeftAssoc T).mapComp ((f.2 ×ₘ f.1.2) ×ₘ f.1.1) ((g.2 ×ₘ g.1.2) ×ₘ g.1.1)).hom := by
  let R := ((Pseudofunctor.id M).prod (reverseTensor T)).comp (reverseTensor T)
  let u : ((X.1.1, (X.1.2, X.2)) : M × (M × M)) ⟶ (Y.1.1, (Y.1.2, Y.2)) := f.1.1 ×ₘ (f.1.2 ×ₘ f.2)
  let v : ((Y.1.1, (Y.1.2, Y.2)) : M × (M × M)) ⟶ (Z.1.1, (Z.1.2, Z.2)) := g.1.1 ×ₘ (g.1.2 ×ₘ g.2)
  refine (map₂_id_comp R (u ≫ v) (R.mapComp u v).hom).trans ?_
  exact congrArg₂ (fun a b => T.map₂
      (f := T.map ((f.2 ≫ g.2) ×ₘ (f.1.2 ≫ g.1.2)) ×ₘ (f.1.1 ≫ g.1.1))
      (g := (T.map (f.2 ×ₘ f.1.2) ≫ T.map (g.2 ×ₘ g.1.2)) ×ₘ (f.1.1 ≫ g.1.1))
      (a ×ₘ 𝟙 (f.1.1 ≫ g.1.1)) ≫ b)
    (map₂_id_comp T _ (T.mapComp (f.2 ×ₘ f.1.2) (g.2 ×ₘ g.1.2)).hom)
    (map₂_id_comp T _ (T.mapComp (T.map (f.2 ×ₘ f.1.2) ×ₘ f.1.1)
      (T.map (g.2 ×ₘ g.1.2) ×ₘ g.1.1)).hom)

end Constraints

variable (S : TensorAssociator M)

/-- The inverse associator at the factors in the other order. -/
def reverseAssocHom :
    tensorLeftAssoc (reverseTensor S.tensor) ⟶ tensorRightAssoc (reverseTensor S.tensor) where
  app X := S.associator.inv.app ((X.2, X.1.2), X.1.1)
  naturality f := S.associator.inv.naturality ((f.2 ×ₘ f.1.2) ×ₘ f.1.1)
  naturality_naturality {_ _ f g} η := S.associator.inv.naturality_naturality
    (f := (f.2 ×ₘ f.1.2) ×ₘ f.1.1) (g := (g.2 ×ₘ g.1.2) ×ₘ g.1.1) ((η.2 ×ₘ η.1.2) ×ₘ η.1.1)
  naturality_id X := by
    rw [tensorLeftAssoc_reverse_mapId, tensorRightAssoc_reverse_mapId]
    exact S.associator.inv.naturality_id ((X.2, X.1.2), X.1.1)
  naturality_comp f g := by
    rw [tensorLeftAssoc_reverse_mapComp, tensorRightAssoc_reverse_mapComp]
    exact S.associator.inv.naturality_comp ((f.2 ×ₘ f.1.2) ×ₘ f.1.1) ((g.2 ×ₘ g.1.2) ×ₘ g.1.1)

/-- The inverse associator at the factors in the other order is an equivalence. -/
theorem reverseAssocHom_isEquivalence : Bicategory.IsEquivalence (reverseAssocHom S) :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun X => isEquivalence_app (θ := S.associator.inv)
    ⟨_, ⟨S.associator.counit.symm⟩, ⟨S.associator.unit.symm⟩⟩ ((X.2, X.1.2), X.1.1)

/-- The tensor product in the other order, with its associator. -/
noncomputable def reverseAssociator : TensorAssociator M where
  tensor := reverseTensor S.tensor
  associator := Bicategory.Equivalence.mkOfAdjointifyCounit
    (reverseAssocHom_isEquivalence S).choose_spec.1.some
    (reverseAssocHom_isEquivalence S).choose_spec.2.some

variable {S} (U : TensorUnit S)

/-- The right unitor as a left unitor of the tensor product in the other order. -/
def reverseLeftHom :
    (Bicategory.Prod.sectR U.unit M).toPseudofunctor.comp (reverseTensor S.tensor) ⟶
      Pseudofunctor.id M where
  app X := U.rightUnitor.hom.app X
  naturality f := U.rightUnitor.hom.naturality f
  naturality_naturality η := U.rightUnitor.hom.naturality_naturality η
  naturality_id X := by
    rw [sectR_reverse_mapId]
    exact U.rightUnitor.hom.naturality_id X
  naturality_comp f g := by
    rw [sectR_reverse_mapComp]
    exact U.rightUnitor.hom.naturality_comp f g

/-- The left unitor as a right unitor of the tensor product in the other order. -/
def reverseRightHom :
    (Bicategory.Prod.sectL M U.unit).toPseudofunctor.comp (reverseTensor S.tensor) ⟶
      Pseudofunctor.id M where
  app X := U.leftUnitor.hom.app X
  naturality f := U.leftUnitor.hom.naturality f
  naturality_naturality η := U.leftUnitor.hom.naturality_naturality η
  naturality_id X := by
    rw [sectL_reverse_mapId]
    exact U.leftUnitor.hom.naturality_id X
  naturality_comp f g := by
    rw [sectL_reverse_mapComp]
    exact U.leftUnitor.hom.naturality_comp f g

/-- The right unitor is an equivalence in its new place. -/
theorem reverseLeftHom_isEquivalence : Bicategory.IsEquivalence (reverseLeftHom U) :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun X => isEquivalence_app
    (θ := U.rightUnitor.hom) ⟨_, ⟨U.rightUnitor.unit⟩, ⟨U.rightUnitor.counit⟩⟩ X

/-- The left unitor is an equivalence in its new place. -/
theorem reverseRightHom_isEquivalence : Bicategory.IsEquivalence (reverseRightHom U) :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun X => isEquivalence_app
    (θ := U.leftUnitor.hom) ⟨_, ⟨U.leftUnitor.unit⟩, ⟨U.leftUnitor.counit⟩⟩ X

/-- The same unit for the tensor product in the other order. -/
noncomputable def reverseUnit : TensorUnit (reverseAssociator S) where
  unit := U.unit
  leftUnitor := Bicategory.Equivalence.mkOfAdjointifyCounit
    (reverseLeftHom_isEquivalence U).choose_spec.1.some
    (reverseLeftHom_isEquivalence U).choose_spec.2.some
  rightUnitor := Bicategory.Equivalence.mkOfAdjointifyCounit
    (reverseRightHom_isEquivalence U).choose_spec.1.some
    (reverseRightHom_isEquivalence U).choose_spec.2.some

/-- A composite of invertible 2-cells through a coherence isomorphism is invertible. -/
theorem isIso_bicategoricalComp {a b : M} {f g h i : a ⟶ b} [BicategoricalCoherence g h]
    (η : f ⟶ g) (θ : h ⟶ i) [IsIso η] [IsIso θ] : IsIso (η ⊗≫ θ) := by
  unfold bicategoricalComp
  infer_instance

attribute [local instance] isIso_bicategoricalComp

/-- When parallel 1-cells are isomorphic and parallel invertible 2-cells are equal, a tensor product
with an associator and unitors is a monoidal structure. -/
noncomputable def ofUniqueCells (h : ∀ {a b : M} (f g : a ⟶ b), Nonempty (f ≅ g))
    (h' : ∀ {a b : M} {f g : a ⟶ b} (η θ : f ⟶ g) [IsIso η] [IsIso θ], η = θ) :
    MonoidalBicategory M where
  toTensorAssociator := S
  pentagonator := ⟨fun _ _ _ _ => (h _ _).some, fun _ _ _ _ => h' _ _⟩
  associahedron _ _ _ _ _ := h' _ _
  tensorUnit := U
  twoUnitors := ⟨fun _ _ => (h _ _).some, fun _ _ => h' _ _, fun _ _ => (h _ _).some,
    fun _ _ => h' _ _, fun _ _ => (h _ _).some, fun _ _ => h' _ _⟩
  unitPrism₂ _ _ _ := h' _ _
  unitPrism₃ _ _ _ := h' _ _

end FurtherTheory

/-
Objects of composites with vector spaces or with a regular module category as pure tensors.
-/
import Canon.Lemmas.FusionFieldTheory.Converse.UniversalObject
import Canon.Lemmas.FusionFieldTheory.Dualizable.ReadingPureTensors
import Canon.Lemmas.TensorCat.Dual.VectRelativeDeligne
import Canon.Lemmas.TensorCat.FiniteModules.VectLinearFunctor

/-!
# Pure tensors over vector spaces and over a regular module category

Every object of a composite with a regular module category is one pure tensor; sums of pure
tensors along vector spaces are in `Dualizable.SplitPureTensors`.  The functors `e ↦ e ⊙ₗ a` out
of the regular module categories are bimodule functors.

## Main results

* `FusionFieldTheory.Dualizable.nonempty_iso_biproduct_of_summands`: two sums of additive
  functors that agree on the summands of an object agree on it.
* `FusionFieldTheory.Dualizable.exists_equivalence_composite_regularVect`,
  `FusionFieldTheory.Dualizable.exists_equivalence_composite_vectRegular`: single pure tensors.
* `FusionFieldTheory.Dualizable.exists_functor_tensor`: the tensor product as a functor.
* `FusionFieldTheory.Dualizable.exists_regularVect_hom`,
  `FusionFieldTheory.Dualizable.exists_vectRegular_hom`: the functors `e ↦ e ⊙ₗ a` and
  `e ↦ b ⊙ᵣ e`.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

noncomputable section

universe w v u v' u'

section Biproduct

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- A double biproduct in the other order. -/
def biproductSwap {J L : Type} [Finite J] [Finite L] (f : J → L → C) :
    (⨁ fun j => ⨁ f j) ≅ ⨁ fun l => ⨁ fun j => f j l :=
  biproductBiproductIso (fun _ => L) f ≪≫
    biproduct.whiskerEquiv (f := fun p : Σ _ : J, L => f p.1 p.2)
      (g := fun p : Σ _ : L, J => f p.2 p.1)
      ((Equiv.sigmaEquivProd J L).trans
        ((Equiv.prodComm J L).trans (Equiv.sigmaEquivProd L J).symm))
      (fun _ => Iso.refl _) ≪≫
    (biproductBiproductIso (fun _ => J) fun l j => f j l).symm

/-- An additive functor and a sum of additive functors that agree on the summands of an object
agree on that object. -/
theorem nonempty_iso_biproduct_of_summands {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasFiniteBiproducts D] (G : C ⥤ D) [G.Additive] {J : Type} [Finite J] (T : J → C ⥤ D)
    [∀ j, (T j).Additive] {I : Type} [Finite I] {R : I → C} {W : C} (e : W ≅ ⨁ R)
    (h : ∀ i, Nonempty (G.obj (R i) ≅ ⨁ fun j => (T j).obj (R i))) :
    Nonempty (G.obj W ≅ ⨁ fun j => (T j).obj W) :=
  ⟨G.mapIso e ≪≫ G.mapBiproduct R ≪≫ biproduct.mapIso (fun i => (h i).some) ≪≫
    biproductSwap (fun i j => (T j).obj (R i)) ≪≫
      biproduct.mapIso fun j => ((T j).mapBiproduct R).symm ≪≫ (T j).mapIso e.symm⟩

end Biproduct

variable {k : Type w} [Field k]

section Regular

variable {A E : FinTensorCat.{w, w, w + 1} k}

/-- A composite with the regular module category is the first factor, a pure tensor going to the
action. -/
theorem exists_equivalence_composite_regularVect {M : FinBimodCat k A E}
    {Q : FinBimodCat k A (FinTensorCat.vect k)} (c : Composite M (regularVect E) Q) :
    ∃ Φ : M.carrier ≌ Q.carrier, IsRightExactLinear k Φ.functor ∧
      ∀ (m : M.carrier) (e : E.carrier), Nonempty (Φ.functor.obj (m ⊙ᵣ e) ≅ pureTensor c m e) := by
  obtain ⟨Φ, hΦ, ⟨φ⟩⟩ := (isRelativeDeligneProduct_ofRightAction M.rightAction_bilinear
    M.isFiniteAbelian.abelian).exists_equivalence c.isRelativeDeligneProduct
  exact ⟨Φ, hΦ, fun m e => ⟨((BalancedFunctor.functorIso φ).app m).app e⟩⟩

/-- A composite with the regular module category is the second factor, a pure tensor going to the
action. -/
theorem exists_equivalence_composite_vectRegular {N : FinBimodCat k E A}
    {Q : FinBimodCat k (FinTensorCat.vect k) A} (c : Composite (vectRegular E) N Q) :
    ∃ Φ : N.carrier ≌ Q.carrier, IsRightExactLinear k Φ.functor ∧
      ∀ (e : E.carrier) (n : N.carrier), Nonempty (Φ.functor.obj (e ⊙ₗ n) ≅ pureTensor c e n) := by
  obtain ⟨Φ, hΦ, ⟨φ⟩⟩ := (isRelativeDeligneProduct_ofLeftAction N.leftAction_bilinear
    N.isFiniteAbelian.abelian).exists_equivalence c.isRelativeDeligneProduct
  exact ⟨Φ, hΦ, fun e n => ⟨((BalancedFunctor.functorIso φ).app e).app n⟩⟩

/-- Every object of a composite with the regular module category on the right is a pure tensor
with the unit. -/
theorem exists_iso_pureTensor_unit_right {M : FinBimodCat k A E}
    {Q : FinBimodCat k A (FinTensorCat.vect k)} (c : Composite M (regularVect E) Q)
    (q : Q.carrier) : ∃ m : M.carrier, Nonempty (q ≅ pureTensor c m (𝟙_ E.carrier)) := by
  obtain ⟨Φ, -, h⟩ := exists_equivalence_composite_regularVect c
  exact ⟨Φ.inverse.obj q,
    ⟨(Φ.counitIso.app q).symm ≪≫ Φ.functor.mapIso (ρᵣ (Φ.inverse.obj q)).symm ≪≫ (h _ _).some⟩⟩

/-- Every object of a composite with the regular module category on the left is a pure tensor
with the unit. -/
theorem exists_iso_pureTensor_unit_left {N : FinBimodCat k E A}
    {Q : FinBimodCat k (FinTensorCat.vect k) A} (c : Composite (vectRegular E) N Q)
    (q : Q.carrier) : ∃ n : N.carrier, Nonempty (q ≅ pureTensor c (𝟙_ E.carrier) n) := by
  obtain ⟨Φ, -, h⟩ := exists_equivalence_composite_vectRegular c
  exact ⟨Φ.inverse.obj q,
    ⟨(Φ.counitIso.app q).symm ≪≫ Φ.functor.mapIso (λₗ (Φ.inverse.obj q)).symm ≪≫ (h _ _).some⟩⟩

/-- A right exact bilinear functor into an abelian category factors on objects through a Deligne
tensor product by an additive functor. -/
theorem exists_functor_of_bilinear {M N P L : Type (w + 1)} [Category.{w} M] [Preadditive M]
    [Linear k M] [Category.{w} N] [Preadditive N] [Linear k N] [Category.{w} P] [Preadditive P]
    [Linear k P] [Category.{w} L] [Preadditive L] [Linear k L] {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T) (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›)
    (F : M ⥤ N ⥤ L) (hF : IsRightExactBilinear k F) :
    ∃ G : P ⥤ L, G.Additive ∧ ∀ m n, Nonempty (G.obj ((T.obj m).obj n) ≅ (F.obj m).obj n) := by
  obtain ⟨a, ha⟩ := hL
  subst ha
  have := hT.isEquivalence L
  let Φ := postcompBilinear k L T hT.isRightExactBilinear
  let G := Φ.objPreimage ⟨F, hF⟩
  let φ : T ⋙ (Functor.whiskeringRight N P L).obj G.obj ≅ F :=
    (rightExactBilinear k M N L).ι.mapIso (Φ.objObjPreimageIso ⟨F, hF⟩)
  exact ⟨G.obj, G.property.1, fun m n => ⟨(φ.app m).app n⟩⟩

/-- The tensor product is a functor on the composite of the two regular module categories along
vector spaces. -/
theorem exists_functor_tensor {P : FinBimodCat k E E}
    (c : Composite (regularVect E) (vectRegular E) P) :
    ∃ G : P.carrier ⥤ E.carrier, G.Additive ∧
      ∀ a b : E.carrier, Nonempty (G.obj (pureTensor c a b) ≅ a ⊗ b) :=
  exists_functor_of_bilinear c.isDeligneTensorProduct_vect E.isFiniteAbelian.abelian
    (curriedTensor E.carrier) E.tensor_bilinear

end Regular

section Hom

variable {A E : FinTensorCat.{w, w, w + 1} k}

/-- At the unit the lineators of a functor are compatible with the middle associators. -/
theorem middle_unit {D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k A D}
    (F : M.carrier ⥤ N.carrier) [F.LeftLinear A.carrier] [F.RightLinear D.carrier]
    (c : A.carrier) (m : M.carrier) :
    F.map (BimoduleCategory.middleAssocIso c m (𝟙_ D.carrier)).hom ≫
        δₗ F c (m ⊙ᵣ 𝟙_ D.carrier) ≫ c ⊴ₗ δᵣ F m (𝟙_ D.carrier) =
      δᵣ F (c ⊙ₗ m) (𝟙_ D.carrier) ≫ δₗ F c m ⊵ᵣ 𝟙_ D.carrier ≫
        (BimoduleCategory.middleAssocIso c (F.obj m) (𝟙_ D.carrier)).hom := by
  rw [← cancel_mono (c ⊴ₗ (ρᵣ (F.obj m)).hom)]
  simp only [Category.assoc]
  rw [← MonoidalLeftAction.actionHomRight_comp, δᵣ_unitality_hom, ← δₗ_naturality_right,
    ← F.map_comp_assoc, BimoduleCategory.triangle_right, BimoduleCategory.triangle_right,
    ← MonoidalRightAction.actionUnitIso_hom_naturality, reassoc_of% δᵣ_unitality_hom]

/-- A right exact linear functor that commutes with the left actions is a bimodule functor when
vector spaces act from the right. -/
theorem exists_hom_vect_right {M N : FinBimodCat k A (FinTensorCat.vect k)}
    (F : M.carrier ⥤ N.carrier) [F.LeftLinear A.carrier] (hF : IsRightExactLinear k F) :
    ∃ f : M ⟶ N, f.toFunctor = F := by
  let _ : MonoidalRightAction (FGModuleCat.{w} k) M.carrier := M.rightAction
  let _ : MonoidalRightAction (FGModuleCat.{w} k) N.carrier := N.rightAction
  have hM : IsRightExactBilinear k
      (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M.carrier) := M.rightAction_bilinear
  have hN : IsRightExactBilinear k
      (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N.carrier) := N.rightAction_bilinear
  have hT := FiniteModules.map_rightScalar_of_isRightExactLinear hM hN hF
  let hD := isRightExactBilinear_curriedTensor_of_rigid k (FGModuleCat.{w} k)
    fgModuleCat_nonempty_rigidCategory
  let r : F.RightLinear (FGModuleCat.{w} k) :=
    CommModules.rightLinearOfScalar hM hN hF hT hD
  let _ : F.RightLinear (FinTensorCat.vect k).carrier := r
  refine ⟨{ toFunctor := F, isRightExactLinear := hF, middle := fun c m d => ?_ }, rfl⟩
  -- both sides are natural in the vector space, so they are compared at the one-dimensional one
  refine CommModules.eq_of_natural_of_unit (S := k) (k := k)
    (Φ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M.carrier).flip.obj (c ⊙ₗ m) ⋙ F)
    (Ψ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N.carrier).flip.obj (F.obj m) ⋙
      (MonoidalLeftAction.curriedAction A.carrier N.carrier).obj c)
    ((hM.2 (c ⊙ₗ m)).comp hF)
    (fun X : (FinTensorCat.vect k).carrier =>
      F.map (BimoduleCategory.middleAssocIso c m X).hom ≫ δₗ F c (m ⊙ᵣ X) ≫
        c ⊴ₗ δᵣ F m X)
    (fun X : (FinTensorCat.vect k).carrier => δᵣ F (c ⊙ₗ m) X ≫ δₗ F c m ⊵ᵣ X ≫
        (BimoduleCategory.middleAssocIso c (F.obj m) X).hom) ?_ ?_ ?_ d
  · intro (X : (FinTensorCat.vect k).carrier) (X' : (FinTensorCat.vect k).carrier) (g : X ⟶ X')
    change F.map ((c ⊙ₗ m) ⊴ᵣ g) ≫ F.map _ ≫ δₗ F c (m ⊙ᵣ X') ≫ c ⊴ₗ δᵣ F m X' =
      (F.map _ ≫ δₗ F c (m ⊙ᵣ X) ≫ c ⊴ₗ δᵣ F m X) ≫ c ⊴ₗ (F.obj m ⊴ᵣ g)
    have h := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) (𝟙 m) g
    simp only [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
      MonoidalLeftAction.id_actionHomLeft, MonoidalRightAction.id_actionHomLeft,
      MonoidalLeftAction.actionHomRight_id, Category.id_comp, Category.comp_id] at h
    rw [← F.map_comp_assoc, h, F.map_comp_assoc, δₗ_naturality_right_assoc,
      ← MonoidalLeftAction.actionHomRight_comp, δᵣ_naturality_right,
      MonoidalLeftAction.actionHomRight_comp]
    simp only [Category.assoc]
  · intro (X : (FinTensorCat.vect k).carrier) (X' : (FinTensorCat.vect k).carrier) (g : X ⟶ X')
    change F.map ((c ⊙ₗ m) ⊴ᵣ g) ≫ δᵣ F (c ⊙ₗ m) X' ≫ δₗ F c m ⊵ᵣ X' ≫ _ =
      (δᵣ F (c ⊙ₗ m) X ≫ δₗ F c m ⊵ᵣ X ≫ _) ≫ c ⊴ₗ (F.obj m ⊴ᵣ g)
    have h := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) (𝟙 (F.obj m)) g
    simp only [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
      MonoidalLeftAction.id_actionHomLeft, MonoidalRightAction.id_actionHomLeft,
      MonoidalLeftAction.actionHomRight_id, Category.id_comp, Category.comp_id] at h
    rw [δᵣ_naturality_right_assoc, MonoidalRightAction.action_exchange_assoc, h]
    simp only [Category.assoc]
  · exact middle_unit F c m

/-- At the unit the lineators of a functor are compatible with the middle associators, from the
left. -/
theorem middle_unit_left {D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k A D}
    (F : M.carrier ⥤ N.carrier) [F.LeftLinear A.carrier] [F.RightLinear D.carrier]
    (m : M.carrier) (d : D.carrier) :
    F.map (BimoduleCategory.middleAssocIso (𝟙_ A.carrier) m d).hom ≫
        δₗ F (𝟙_ A.carrier) (m ⊙ᵣ d) ≫ 𝟙_ A.carrier ⊴ₗ δᵣ F m d =
      δᵣ F (𝟙_ A.carrier ⊙ₗ m) d ≫ δₗ F (𝟙_ A.carrier) m ⊵ᵣ d ≫
        (BimoduleCategory.middleAssocIso (𝟙_ A.carrier) (F.obj m) d).hom := by
  rw [← cancel_mono (λₗ (F.obj m ⊙ᵣ d)).hom]
  simp only [Category.assoc]
  rw [← MonoidalLeftAction.actionUnitIso_hom_naturality, δₗ_unitality_hom_assoc,
    ← F.map_comp_assoc, BimoduleCategory.triangle_left, BimoduleCategory.triangle_left,
    δᵣ_naturality_left, ← MonoidalRightAction.comp_actionHomLeft, δₗ_unitality_hom]

/-- A right exact linear functor that commutes with the right actions is a bimodule functor when
vector spaces act from the left. -/
theorem exists_hom_vect_left {M N : FinBimodCat k (FinTensorCat.vect k) A}
    (F : M.carrier ⥤ N.carrier) [F.RightLinear A.carrier] (hF : IsRightExactLinear k F) :
    ∃ f : M ⟶ N, f.toFunctor = F := by
  let _ : MonoidalLeftAction (FGModuleCat.{w} k) M.carrier := M.leftAction
  let _ : MonoidalLeftAction (FGModuleCat.{w} k) N.carrier := N.leftAction
  have hM : IsRightExactBilinear k
      (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M.carrier) := M.leftAction_bilinear
  have hN : IsRightExactBilinear k
      (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N.carrier) := N.leftAction_bilinear
  have hT := FiniteModules.map_leftScalar_of_isRightExactLinear hM hN hF
  let hD := isRightExactBilinear_curriedTensor_of_rigid k (FGModuleCat.{w} k)
    fgModuleCat_nonempty_rigidCategory
  let r : F.LeftLinear (FGModuleCat.{w} k) :=
    CommModules.leftLinearOfScalar hM hN hF hT hD
  let _ : F.LeftLinear (FinTensorCat.vect k).carrier := r
  refine ⟨{ toFunctor := F, isRightExactLinear := hF, middle := fun c m d => ?_ }, rfl⟩
  -- both sides are natural in the vector space, so they are compared at the one-dimensional one
  refine CommModules.eq_of_natural_of_unit (S := k) (k := k)
    (Φ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M.carrier).flip.obj m ⋙
      (MonoidalRightAction.curriedAction A.carrier M.carrier).obj d ⋙ F)
    (Ψ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N.carrier).flip.obj
      (F.obj m ⊙ᵣ d))
    ((hM.2 m).comp ((M.rightAction_bilinear.1 d).comp hF))
    (fun X : (FinTensorCat.vect k).carrier =>
      F.map (BimoduleCategory.middleAssocIso X m d).hom ≫ δₗ F X (m ⊙ᵣ d) ≫
        X ⊴ₗ δᵣ F m d)
    (fun X : (FinTensorCat.vect k).carrier => δᵣ F (X ⊙ₗ m) d ≫ δₗ F X m ⊵ᵣ d ≫
        (BimoduleCategory.middleAssocIso X (F.obj m) d).hom) ?_ ?_ ?_ c
  · intro (X : (FinTensorCat.vect k).carrier) (X' : (FinTensorCat.vect k).carrier) (g : X ⟶ X')
    change F.map ((g ⊵ₗ m) ⊵ᵣ d) ≫ F.map _ ≫ δₗ F X' (m ⊙ᵣ d) ≫ X' ⊴ₗ δᵣ F m d =
      (F.map _ ≫ δₗ F X (m ⊙ᵣ d) ≫ X ⊴ₗ δᵣ F m d) ≫ g ⊵ₗ (F.obj m ⊙ᵣ d)
    have h := BimoduleCategory.middleAssocIso_hom_naturality g (𝟙 m) (𝟙 d)
    simp only [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
      MonoidalRightAction.actionHomRight_id, MonoidalRightAction.id_actionHomLeft,
      MonoidalLeftAction.actionHomRight_id, Category.comp_id] at h
    rw [← F.map_comp_assoc, h, F.map_comp_assoc, δₗ_naturality_left_assoc,
      ← MonoidalLeftAction.action_exchange]
    simp only [Category.assoc]
  · intro (X : (FinTensorCat.vect k).carrier) (X' : (FinTensorCat.vect k).carrier) (g : X ⟶ X')
    change F.map ((g ⊵ₗ m) ⊵ᵣ d) ≫ δᵣ F (X' ⊙ₗ m) d ≫ δₗ F X' m ⊵ᵣ d ≫ _ =
      (δᵣ F (X ⊙ₗ m) d ≫ δₗ F X m ⊵ᵣ d ≫ _) ≫ g ⊵ₗ (F.obj m ⊙ᵣ d)
    have h := BimoduleCategory.middleAssocIso_hom_naturality g (𝟙 (F.obj m)) (𝟙 d)
    simp only [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
      MonoidalRightAction.actionHomRight_id, MonoidalRightAction.id_actionHomLeft,
      MonoidalLeftAction.actionHomRight_id, Category.comp_id] at h
    rw [δᵣ_naturality_left_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
      δₗ_naturality_left, MonoidalRightAction.comp_actionHomLeft_assoc, h]
    simp only [Category.assoc]
  · exact middle_unit_left F m d

/-- The functor `e ↦ e ⊙ₗ a` out of the regular module category is a bimodule functor. -/
theorem exists_regularVect_hom {M : FinBimodCat k E (FinTensorCat.vect k)} (a : M.carrier) :
    ∃ f : regularVect E ⟶ M, ∀ e : E.carrier, Nonempty (f.toFunctor.obj e ≅ e ⊙ₗ a) := by
  let F : (regularVect E).carrier ⥤ M.carrier :=
    (MonoidalLeftAction.curriedAction E.carrier M.carrier).flip.obj a
  let _ : F.LeftLinear E.carrier := leftLinearOfLineator F (fun c (x : E.carrier) => αₗ c x a)
    (fun {c c'} g (x : E.carrier) => by
      change (g ▷ x) ⊵ₗ a ≫ (αₗ c' x a).hom = (αₗ c x a).hom ≫ g ⊵ₗ (x ⊙ₗ a)
      simp)
    (fun c {x x' : E.carrier} (g : x ⟶ x') => by
      change (c ◁ g) ⊵ₗ a ≫ (αₗ c x' a).hom = (αₗ c x a).hom ≫ c ⊴ₗ (g ⊵ₗ a)
      simp)
    (fun c c' (x : E.carrier) => by
      change (αₗ (c ⊗ c') x a).hom ≫ (αₗ c c' (x ⊙ₗ a)).hom =
        (α_ c c' x).hom ⊵ₗ a ≫ (αₗ c (c' ⊗ x) a).hom ≫ c ⊴ₗ (αₗ c' x a).hom
      rw [MonoidalLeftAction.associator_actionHom])
    (fun (x : E.carrier) => by
      change (αₗ (𝟙_ E.carrier) x a).hom ≫ (λₗ (x ⊙ₗ a)).hom = (λ_ x).hom ⊵ₗ a
      rw [MonoidalLeftAction.leftUnitor_actionHom])
  obtain ⟨f, hf⟩ := exists_hom_vect_right F (M.leftAction_bilinear.2 a)
  exact ⟨f, fun e => ⟨eqToIso (congrArg (fun G => G.obj e) hf)⟩⟩

/-- The functor `e ↦ b ⊙ᵣ e` out of the regular module category is a bimodule functor. -/
theorem exists_vectRegular_hom {N : FinBimodCat k (FinTensorCat.vect k) E} (b : N.carrier) :
    ∃ f : vectRegular E ⟶ N, ∀ e : E.carrier, Nonempty (f.toFunctor.obj e ≅ b ⊙ᵣ e) := by
  let F : (vectRegular E).carrier ⥤ N.carrier :=
    (MonoidalRightAction.curriedAction E.carrier N.carrier).flip.obj b
  let _ : F.RightLinear E.carrier := rightLinearOfLineator F (fun (x : E.carrier) c => αᵣ b x c)
    (fun (x : E.carrier) {c c'} g => by
      change b ⊴ᵣ (x ◁ g) ≫ (αᵣ b x c').hom = (αᵣ b x c).hom ≫ (b ⊙ᵣ x) ⊴ᵣ g
      simp)
    (fun {x x' : E.carrier} (g : x ⟶ x') c => by
      change b ⊴ᵣ (g ▷ c) ≫ (αᵣ b x' c).hom = (αᵣ b x c).hom ≫ (b ⊴ᵣ g) ⊵ᵣ c
      simp)
    (fun (x : E.carrier) c c' => by
      change (αᵣ b x (c ⊗ c')).hom ≫ (αᵣ (b ⊙ᵣ x) c c').hom =
        b ⊴ᵣ (α_ x c c').inv ≫ (αᵣ b (x ⊗ c) c').hom ≫ (αᵣ b x c).hom ⊵ᵣ c'
      rw [← cancel_epi (b ⊴ᵣ (α_ x c c').hom), ← MonoidalRightAction.actionHomRight_comp_assoc,
        Iso.hom_inv_id, MonoidalRightAction.actionHomRight_id, Category.id_comp,
        MonoidalRightAction.actionHom_associator])
    (fun (x : E.carrier) => by
      change (αᵣ b x (𝟙_ E.carrier)).hom ≫ (ρᵣ (b ⊙ᵣ x)).hom = b ⊴ᵣ (ρ_ x).hom
      rw [MonoidalRightAction.actionHom_rightUnitor])
  obtain ⟨f, hf⟩ := exists_hom_vect_left F (N.rightAction_bilinear.2 b)
  exact ⟨f, fun e => ⟨eqToIso (congrArg (fun G => G.obj e) hf)⟩⟩

end Hom

end

end FusionFieldTheory.Dualizable

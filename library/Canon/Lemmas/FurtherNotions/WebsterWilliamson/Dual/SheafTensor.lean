import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Divisible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Exact
import Mathlib.CategoryTheory.Sites.Monoidal

/-!
# Tensor products of presheaves with sheaves

The tensor product of a presheaf of modules with a sheaf of modules is the sheaf of the tensor
products of their sections.

## Main definitions

* `WebsterWilliamson.sheafTensor J R`: the tensor product.
* `WebsterWilliamson.tensorSection N`: the tensor product of two sections.
* `WebsterWilliamson.sheafTensorComm J P Q`: the tensor products with two presheaves commute.
* `WebsterWilliamson.pulledTensorIso J K s P`: the inverse image of a tensor product.

## Main results

* `WebsterWilliamson.sheafTensor_hom_ext`: a map from a tensor product is determined by its values
  at the tensor products of sections.
-/

open CategoryTheory MonoidalCategory Limits Opposite TensorProduct

noncomputable section

namespace WebsterWilliamson

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [EssentiallySmall.{0} C]
  [EssentiallySmall.{0} D] (J : GrothendieckTopology C) (K : GrothendieckTopology D) (R : Type)
  [CommRing R]

/-- The tensor product of a presheaf with a sheaf. -/
def sheafTensor : (Cᵒᵖ ⥤ ModuleCat.{0} R) ⥤ Sheaf J (ModuleCat.{0} R) ⥤ Sheaf J (ModuleCat.{0} R) :=
  curriedTensor (Cᵒᵖ ⥤ ModuleCat.{0} R) ⋙
      (Functor.whiskeringLeft _ _ _).obj (sheafToPresheaf J _) ⋙
        (Functor.whiskeringRight _ _ _).obj (presheafToSheaf J _)

variable {J R} {P P' Q : Cᵒᵖ ⥤ ModuleCat.{0} R} {N N' : Sheaf J (ModuleCat.{0} R)}

section Sections

variable {X Y : Cᵒᵖ}

/-- The tensor product of two sections. -/
def tensorSection (N : Sheaf J (ModuleCat.{0} R)) : P.obj X →ₗ[R] N.obj.obj X →ₗ[R]
    (((sheafTensor J R).obj P).obj N).obj.obj X :=
  (TensorProduct.mk R (P.obj X) (N.obj.obj X)).compr₂
    ((toSheafify J (P ⊗ N.obj)).app X).hom

theorem map_tensorSection (f : X ⟶ Y) (p : P.obj X) (n : N.obj.obj X) :
    (((sheafTensor J R).obj P).obj N).obj.map f (tensorSection N p n) =
      tensorSection N (P.map f p) (N.obj.map f n) :=
  (NatTrans.naturality_apply (toSheafify J (P ⊗ N.obj)) f (p ⊗ₜ[R] n)).symm

theorem sheafTensor_map_tensorSection (f : P ⟶ P') (p : P.obj X) (n : N.obj.obj X) :
    (((sheafTensor J R).map f).app N).hom.app X (tensorSection N p n) =
      tensorSection N (f.app X p) n :=
  congr(($(toSheafify_naturality J (f ▷ N.obj))).app X (p ⊗ₜ[R] n)).symm

theorem sheafTensor_obj_map_tensorSection (g : N ⟶ N') (p : P.obj X) (n : N.obj.obj X) :
    (((sheafTensor J R).obj P).map g).hom.app X (tensorSection N p n) =
      tensorSection N' p (g.hom.app X n) :=
  congr(($(toSheafify_naturality J (P ◁ g.hom))).app X (p ⊗ₜ[R] n)).symm

/-- A map from a tensor product is determined by its values at the products of two sections. -/
theorem sheafTensor_hom_ext {f g : ((sheafTensor J R).obj P).obj N ⟶ N'}
    (h : ∀ X (p : P.obj X) (n : N.obj.obj X), f.hom.app X (tensorSection N p n) =
      g.hom.app X (tensorSection N p n)) : f = g :=
  ObjectProperty.hom_ext _ (sheafify_hom_ext J _ _ N'.property (NatTrans.ext (funext fun X ↦
    ModuleCat.hom_ext (TensorProduct.ext' (h X)))))

variable (φ : ∀ X, P.obj X →ₗ[R] N.obj.obj X →ₗ[R] N'.obj.obj X)
  (hφ : ∀ {X Y : Cᵒᵖ} (f : X ⟶ Y) (p : P.obj X) (n : N.obj.obj X),
    φ Y (P.map f p) (N.obj.map f n) = N'.obj.map f (φ X p n))

/-- The map from a tensor product that bilinear maps define. -/
def sheafTensorDesc : ((sheafTensor J R).obj P).obj N ⟶ N' :=
  ⟨sheafifyLift J
    { app X := ModuleCat.ofHom (TensorProduct.lift (φ X))
      naturality _ _ f := ModuleCat.hom_ext (TensorProduct.ext' (hφ f)) } N'.property⟩

theorem sheafTensorDesc_tensorSection (p : P.obj X) (n : N.obj.obj X) :
    (sheafTensorDesc φ hφ).hom.app X (tensorSection N p n) = φ X p n := by
  let η : P ⊗ N.obj ⟶ N'.obj :=
    { app X := ModuleCat.ofHom (TensorProduct.lift (φ X))
      naturality _ _ f := ModuleCat.hom_ext (TensorProduct.ext' (hφ f)) }
  exact congr(($(toSheafify_sheafifyLift J η N'.property)).app X (p ⊗ₜ[R] n))

end Sections

variable (P) in
instance : ((sheafTensor J R).obj P).Additive where
  map_add {_ _ f g} := by
    refine (congrArg (presheafToSheaf J _).map (?_ : _ = P ◁ f.hom + P ◁ g.hom)).trans
      (Functor.map_add _)
    ext Y : 2
    exact MonoidalPreadditive.whiskerLeft_add _ _

instance [∀ X, Module.Flat R (P.obj X)] : PreservesFiniteLimits ((sheafTensor J R).obj P) := by
  have := preservesFiniteLimits_tensorLeft P
  exact inferInstanceAs (PreservesFiniteLimits ((sheafToPresheaf J _ ⋙ tensorLeft P) ⋙
    presheafToSheaf J _))

instance isMonoidal_W : (J.W (A := ModuleCat.{0} R)).IsMonoidal :=
  GrothendieckTopology.W.transport_isMonoidal J _
    ((equivSmallModel.{0} C).inverse.inducedTopology J) (equivSmallModel.{0} C).inverse

variable (P) in
theorem isIso_map_whiskerLeft_toSheafify (X : Cᵒᵖ ⥤ ModuleCat.{0} R) :
    IsIso ((presheafToSheaf J _).map (P ◁ toSheafify J X)) :=
  (J.W_iff _).1 (MorphismProperty.whiskerLeft_mem J.W _ _ (J.W_toSheafify X))

variable (J P) in
/-- The tensor product with the sheaf of a presheaf is the sheaf of the tensor product. -/
def sheafifyTensorIso : tensorLeft P ⋙ presheafToSheaf J _ ≅
    presheafToSheaf J _ ⋙ (sheafTensor J R).obj P :=
  NatIso.ofComponents
    (fun X ↦ @asIso _ _ _ _ ((presheafToSheaf J _).map (P ◁ toSheafify J X))
      (isIso_map_whiskerLeft_toSheafify P X))
    fun f ↦ by
      refine ((presheafToSheaf J _).map_comp _ _).symm.trans (Eq.trans (congrArg _ ?_)
        ((presheafToSheaf J _).map_comp _ _))
      exact (whiskerLeft_comp _ _ _).symm.trans
        ((congrArg (P ◁ ·) (toSheafify_naturality J f)).trans (whiskerLeft_comp _ _ _))

instance : PreservesFiniteColimits ((sheafTensor J R).obj P) where
  preservesFiniteColimits K _ _ :=
    { preservesColimit {D} := by
        let i := sheafToPresheaf J (ModuleCat.{0} R)
        let a := presheafToSheaf J (ModuleCat.{0} R)
        have h : PreservesColimitsOfShape K (tensorLeft P) :=
          preservesColimitsOfShape_of_evaluation _ _ fun Y ↦
            inferInstanceAs (PreservesColimitsOfShape K ((evaluation _ _).obj Y ⋙
              tensorLeft (P.obj Y)))
        have h₁ : PreservesColimitsOfShape K (a ⋙ (sheafTensor J R).obj P) :=
          preservesColimitsOfShape_of_natIso (sheafifyTensorIso J P)
        have h₂ : PreservesColimit (D ⋙ i ⋙ a) ((sheafTensor J R).obj P) :=
          preservesColimit_of_preserves_colimit_cocone
            (isColimitOfPreserves a (colimit.isColimit (D ⋙ i)))
              (isColimitOfPreserves (a ⋙ (sheafTensor J R).obj P) (colimit.isColimit (D ⋙ i)))
        exact preservesColimit_of_iso_diagram _ (Functor.isoWhiskerLeft D
          (asIso (sheafificationAdjunction J _).counit)) }

section Commutativity

variable (J P Q) in
/-- The tensor product with two presheaves. -/
def sheafTensorAssoc : (sheafToPresheaf J _ ⋙ tensorLeft P ⋙ tensorLeft Q) ⋙ presheafToSheaf J _ ≅
    (sheafTensor J R).obj P ⋙ (sheafTensor J R).obj Q :=
  Functor.isoWhiskerLeft (sheafToPresheaf J _ ⋙ tensorLeft P) (sheafifyTensorIso J Q)

theorem sheafTensorAssoc_toSheafify {X : Cᵒᵖ} (p : P.obj X) (q : Q.obj X) (n : N.obj.obj X) :
    ((sheafTensorAssoc J P Q).hom.app N).hom.app X
        ((toSheafify J (Q ⊗ P ⊗ N.obj)).app X (q ⊗ₜ[R] (p ⊗ₜ[R] n))) =
      tensorSection (((sheafTensor J R).obj P).obj N) q (tensorSection N p n) :=
  congr(($(toSheafify_naturality J (Q ◁ toSheafify J (P ⊗ N.obj)))).app X
    (q ⊗ₜ[R] (p ⊗ₜ[R] n))).symm

/-- Two maps from a double tensor product. -/
theorem sheafTensor_hom_ext₂
    {f g : ((sheafTensor J R).obj Q).obj (((sheafTensor J R).obj P).obj N) ⟶ N'}
    (h : ∀ X (p : P.obj X) (q : Q.obj X) (n : N.obj.obj X),
      f.hom.app X (tensorSection (((sheafTensor J R).obj P).obj N) q (tensorSection N p n)) =
        g.hom.app X (tensorSection (((sheafTensor J R).obj P).obj N) q (tensorSection N p n))) :
    f = g := by
  refine (cancel_epi ((sheafTensorAssoc J P Q).hom.app N)).1 (ObjectProperty.hom_ext _
    (sheafify_hom_ext J _ _ N'.property (NatTrans.ext (funext fun X ↦ ModuleCat.hom_ext
      (TensorProduct.ext (LinearMap.ext fun q ↦ TensorProduct.ext' fun p n ↦ ?_))))))
  have h' := sheafTensorAssoc_toSheafify (J := J) (N := N) p q n
  exact (congrArg (f.hom.app X) h').trans ((h X p q n).trans (congrArg (g.hom.app X) h').symm)

variable (P Q) in
/-- The tensor products of presheaves commute. -/
def tensorLeftComm : tensorLeft P ⋙ tensorLeft Q ≅ tensorLeft Q ⋙ tensorLeft P :=
  (tensorLeftTensor Q P).symm ≪≫ (curriedTensor _).mapIso (β_ Q P) ≪≫ tensorLeftTensor P Q

omit [EssentiallySmall.{0} C] in
theorem tensorLeftComm_tmul {M : Cᵒᵖ ⥤ ModuleCat.{0} R} {X : Cᵒᵖ} (p : P.obj X) (q : Q.obj X)
    (m : M.obj X) : ((tensorLeftComm P Q).hom.app M).app X (q ⊗ₜ[R] (p ⊗ₜ[R] m)) =
      p ⊗ₜ[R] (q ⊗ₜ[R] m) := rfl

variable (J P Q) in
/-- The tensor products with two presheaves commute. -/
def sheafTensorComm : (sheafTensor J R).obj P ⋙ (sheafTensor J R).obj Q ≅
    (sheafTensor J R).obj Q ⋙ (sheafTensor J R).obj P :=
  (sheafTensorAssoc J P Q).symm ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerLeft _
    (tensorLeftComm P Q)) _ ≪≫ sheafTensorAssoc J Q P

theorem sheafTensorComm_tensorSection {X : Cᵒᵖ} (p : P.obj X) (q : Q.obj X) (n : N.obj.obj X) :
    ((sheafTensorComm J P Q).hom.app N).hom.app X
        (tensorSection (((sheafTensor J R).obj P).obj N) q (tensorSection N p n)) =
      tensorSection (((sheafTensor J R).obj Q).obj N) p (tensorSection N q n) := by
  have h : (sheafTensorAssoc J P Q).hom.app N ≫ (sheafTensorComm J P Q).hom.app N =
      (presheafToSheaf J _).map ((tensorLeftComm P Q).hom.app N.obj) ≫
        (sheafTensorAssoc J Q P).hom.app N :=
    (sheafTensorAssoc J P Q).hom_inv_id_app_assoc N _
  let t := (toSheafify J (Q ⊗ P ⊗ N.obj)).app X (q ⊗ₜ[R] (p ⊗ₜ[R] n))
  have h₁ := congr(($h).hom.app X t)
  have h₂ := sheafTensorAssoc_toSheafify (J := J) (N := N) p q n
  have h₃ := sheafTensorAssoc_toSheafify (J := J) (N := N) q p n
  have h₄ := congr(($(toSheafify_naturality J ((tensorLeftComm P Q).hom.app N.obj))).app X
    (q ⊗ₜ[R] (p ⊗ₜ[R] n)))
  refine (congrArg (((sheafTensorComm J P Q).hom.app N).hom.app X) h₂.symm).trans (h₁.trans ?_)
  exact (congrArg (((sheafTensorAssoc J Q P).hom.app N).hom.app X) h₄.symm).trans h₃

end Commutativity

section InverseImage

variable {K} (s : C ⥤ D) [s.IsContinuous J K] [s.IsCocontinuous J K] {P : Dᵒᵖ ⥤ ModuleCat.{0} R}
  {M : Sheaf K (ModuleCat.{0} R)}

variable (J K P) in
/-- The inverse image of a tensor product. -/
def pulledTensorIso :
    s.sheafPushforwardContinuous (ModuleCat.{0} R) J K ⋙ (sheafTensor J R).obj (s.op ⋙ P) ≅
      (sheafTensor K R).obj P ⋙ s.sheafPushforwardContinuous _ J K :=
  Functor.isoWhiskerLeft (sheafToPresheaf K _ ⋙ tensorLeft P)
    (s.pushforwardContinuousSheafificationCompatibility (ModuleCat.{0} R) J K)

theorem pulledTensorIso_tensorSection {X : Cᵒᵖ} (p : P.obj (s.op.obj X))
    (n : M.obj.obj (s.op.obj X)) :
    ((pulledTensorIso J K s P).hom.app M).hom.app X (tensorSection (P := s.op ⋙ P)
      ((s.sheafPushforwardContinuous (ModuleCat.{0} R) J K).obj M) p n) =
        (tensorSection M p n : (((sheafTensor K R).obj P).obj M).obj.obj (s.op.obj X)) :=
  congr(($(s.toSheafify_pullbackSheafificationCompatibility (ModuleCat.{0} R) J K
    (P ⊗ M.obj))).app X (p ⊗ₜ[R] n))

end InverseImage

end WebsterWilliamson

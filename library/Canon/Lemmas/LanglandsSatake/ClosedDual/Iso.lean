import Canon.Lemmas.Algebra.Homology.DerivedCategory.ContravariantDescent
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDualAction
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDualSetting
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.DirectImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.TransferData
import Canon.Lemmas.ClassicalLanglands.SixOperations.EmbeddingHomComparison
import Canon.Lemmas.LanglandsSatake.ClosedDual.Congr
import Canon.Lemmas.LanglandsSatake.ClosedDual.TensorHom

/-!
# Duality and the embedding image, from one quasi-isomorphism

For a closed immersion `g : X ⟶ Y` a quasi-isomorphism `D_{Y←X} ⊗ I_X ⟶ Hom(D_{Y←X}, g⁻¹I_Y)`
gives `g_* D_X ≅ D_Y g_*` on bounded complexes with coherent, and so with holonomic, cohomology.
The general statement is made for an arbitrary closed embedding of spaces and complexes equal to
the two behind the dualities.

## Main results

* `LanglandsSatake.nonempty_duality_embeddingImage_transfer`: as in the lemma of that name in
  `ClassicalLanglands`.
* `LanglandsSatake.nonempty_holDual_holPush_of_quasiIso`: as
  `ClassicalLanglands.ProperComparison.HolonomicPreservation.nonempty_holDual_holPush_of_quasiIso`.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  SheafOfModules ClassicalLanglands

namespace LanglandsSatake

open RelativeBimodule

attribute [local instance] sectionsAlgebra
attribute [local instance 10000] CategoryTheory.instHasWeakSheafifyOfHasSheafify

section Congr

/-- A quasi-isomorphism between complexes equal to two others gives one between those. The
sheaves of rings are only assumed equal, since the spaces beneath them can be spelled in two
ways. -/
theorem exists_quasiIso_of_heq {Z Z' : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
    {R' : Sheaf (Opens.grothendieckTopology Z') RingCat.{u}}
    {S J : CochainComplex (SheafOfModules.{u} R) ℤ} 
    {S' J' : HomologicalComplex (SheafOfModules.{u} R') (ComplexShape.up ℤ)}
    (hZ : Z = Z') (hR : HEq R R') (hS : HEq S S') (hJ : HEq J J') (b : S ⟶ J) [QuasiIso b] :
    ∃ b' : S' ⟶ J', QuasiIso b' := by
  subst hZ; cases hR; cases hS; cases hJ; exact ⟨b, inferInstance⟩

end Congr

section Comp

/-- Naturally isomorphic composites of additive functors carry a complex to K-injective complexes
together. -/
theorem isKInjective_map_map_of_comp_iso {A C : Type*} [Category A] [Category C] [Preadditive A]
    [Preadditive C] {Y X : TopCat.{u}} {R₁ : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    {R₂ : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (F : A ⥤ SheafOfModules.{u} R₁)
    {G : SheafOfModules.{u} R₁ ⥤ SheafOfModules.{u} R₂}
    {G' : SheafOfModules.{u} R₂ ⥤ SheafOfModules.{u} R₁} (adj : G' ⊣ G) [PreservesFiniteLimits G']
    [PreservesFiniteColimits G'] (L : A ⥤ C) (R : C ⥤ SheafOfModules.{u} R₂) [F.Additive]
    [G.Additive] [L.Additive] [R.Additive] (e : L ⋙ R ≅ F ⋙ G) (I : CochainComplex A ℤ)
    [CochainComplex.IsKInjective ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)] :
    CochainComplex.IsKInjective ((R.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) := by
  have : G'.Additive := adj.left_adjoint_additive
  have : CochainComplex.IsKInjective (((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    adj.isKInjective_map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
  exact CochainComplex.isKInjective_of_iso
    ((NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).app I).symm

end Comp

section Lift

/-- An isomorphism exchanging `F` with two contravariant functors on a subcategory restricts to
the functors induced on full subcategories inside it. -/
theorem nonempty_comp_iso_op_comp_of_lift {H H' B B' C C' : Type*} [Category H] [Category H']
    [Category B] [Category B'] [Category C] [Category C'] {ι : H ⥤ C} {ι' : H' ⥤ C'}
    (hι' : ι'.FullyFaithful)
    {D : Hᵒᵖ ⥤ H} {D' : H'ᵒᵖ ⥤ H'} {P : H ⥤ H'} {F G : C ⥤ C'} {d : Cᵒᵖ ⥤ C} {d' : C'ᵒᵖ ⥤ C'}
    (j : H ⥤ B) {κ : B ⥤ C} (hj : j ⋙ κ = ι) (hD : D ⋙ ι = ι.op ⋙ d)
    (hD' : D' ⋙ ι' = ι'.op ⋙ d') (eP : P ⋙ ι' ≅ ι ⋙ F) (j' : H ⥤ B') {κ' : B' ⥤ C}
    (hj' : j' ⋙ κ' = ι) (eM : κ' ⋙ F ≅ κ' ⋙ G)
    (e : κ.op ⋙ d ⋙ G ≅ κ.op ⋙ G.op ⋙ d') : Nonempty (D ⋙ P ≅ P.op ⋙ D') := by
  subst hj
  let eι : (j ⋙ κ) ⋙ F ≅ (j ⋙ κ) ⋙ G := Functor.isoWhiskerRight (eqToIso hj'.symm) F ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft j' eM ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (eqToIso hj') G
  exact ⟨(hι'.whiskeringRight _).preimageIso (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft D (eP ≪≫ eι) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (eqToIso hD) G ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight (Functor.opComp j κ) d) G ≪≫
    Functor.associator _ _ _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft j.op e ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.opComp j κ).symm (G.op ⋙ d') ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((Functor.opComp (j ⋙ κ) G).symm ≪≫ NatIso.op eι ≪≫
      NatIso.op eP ≪≫ Functor.opComp P ι') d' ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft P.op (eqToIso hD').symm ≪≫
    (Functor.associator _ _ _).symm)⟩

end Lift

section KInjective

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {K : Type u} [CommRing K]
  {α : CentralConstants K R} {γ : CentralConstants K A}
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj A.obj}
  (hT : T.HasConstants (α.pullback f) γ)
  {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {φ₀ π₀ : R.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ π : R ⟶ E}
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE]
  (h : IsTensorPair α.toRingHom α.toRingHom φ₀ π₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)

omit [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE] in
/-- The restriction of a complex K-injective for the first action is K-injective for the first
action. -/
theorem isKInjective_restrictScalars_map_biRestriction (hf : Topology.IsClosedEmbedding f)
    (hflat : T.IsStalkFlat) (hAnn : ∀ N, IsAnnihilated (T.sheafTensorOnSheaves.obj N))
    (I : CochainComplex (SheafOfModules.{u} E) ℤ)
    [CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)] :
    CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars (pairFirst γ (α.pullback f))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          (((biRestriction hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) := by
  let adj := T.embeddingAdjunction hf hAnn
  obtain ⟨h₁, h₂⟩ := hflat.preservesFiniteLimits_colimits_embeddingImage hf
  have : T.embeddingRestriction.Additive := adj.right_adjoint_additive
  exact isKInjective_map_map_of_comp_iso (SheafOfModules.restrictScalars φ) adj
    (biRestriction hT h hφ hπ) (SheafOfModules.restrictScalars (pairFirst γ (α.pullback f)))
    (biRestrictionIso hT h hφ hπ) I

end KInjective

section Embedding

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {Y : TopCat.{u}} {f : X.left.toTopCat ⟶ Y}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {α : CentralConstants k R}
  [HasDerivedCategory.{w'} (SheafOfModules.{u} R)]
  {T : RelativeBimodule (𝟙 X.left.toTopCat) (inverseImageRing f R.obj).obj
    (differentialOperatorSheaf X).obj}
  (hT : T.HasConstants (α.pullback f) (operatorConstants X))
  {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {φ₀ π₀ : R.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ π : R ⟶ E}
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE]
  (h : IsTensorPair α.toRingHom α.toRingHom φ₀ π₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)
  [PreservesFiniteLimits T.embeddingImage] [PreservesFiniteColimits T.embeddingImage]

attribute [local instance] additive_secondTensor_biOperators

/-- The embedding image of a dual is computed by complexes. -/
theorem nonempty_embeddingImage_dualityQIso :
    Nonempty (DerivedCategory.Q.op ⋙ duality X ⋙ T.embeddingImage.mapDerivedCategory ≅
      ((dualComplexFunctor X (dualityResolution X) ⋙
        T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
          (inverseImagePushforward f R).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
            DerivedCategory.Q) :=
  ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (dualityQIso X) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (T.embeddingImage.mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso
        (Iso.refl T.embeddingImage) (ComplexShape.up ℤ)).symm DerivedCategory.Q) ≪≫
    (Functor.associator _ _ _).symm⟩

/-- **The embedding image commutes with the dualities on bounded coherent complexes**, given a
quasi-isomorphism of the complexes behind them. -/
theorem nonempty_duality_embeddingImage_iso (hf : Topology.IsClosedEmbedding f)
    (hflat : T.IsStalkFlat) (hAnn : ∀ N, IsAnnihilated (T.sheafTensorOnSheaves.obj N))
    (I : CochainComplex (SheafOfModules.{u} E) ℤ)
    [CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)]
    (b : ((secondTensor hT (isTensorPair_biOperators X)
        (rfl : (firstFactor X).hom = firstFactorPresheaf X ≫ toBiOperatorSheaf X)
        (rfl : (secondFactor X).hom =
          secondFactorPresheaf X ≫ toBiOperatorSheaf X)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (dualityResolution X) ⟶
      ((biRestriction hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
    [hb : QuasiIso b] {D : (DerivedCategory (SheafOfModules.{u} R))ᵒᵖ ⥤
      DerivedCategory (SheafOfModules.{u} R)}
    (e : DerivedCategory.Q.op ⋙ D ≅
      SheafHomComplex.functor (fun U => h.map_mul_comm hφ hπ U.unop) I ⋙ DerivedCategory.Q) :
    Nonempty ((DerivedCategory.boundedHomologyIn (IsCoherentDModule (X := X))).ι.op ⋙ duality X ⋙
        T.embeddingImage.mapDerivedCategory ≅
      (DerivedCategory.boundedHomologyIn (IsCoherentDModule (X := X))).ι.op ⋙
        T.embeddingImage.mapDerivedCategory.op ⋙ D) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (inverseImageRing f R.obj))
  have := hflat.preservesFiniteLimits_sheafTensorOnSheaves
  have := hflat.preservesFiniteColimits_sheafTensorOnSheaves
  obtain ⟨h₁, h₂⟩ := preservesFiniteLimits_colimits_inverseImagePushforward R hf
  have : CochainComplex.IsKInjective (((SheafOfModules.restrictScalars (pairFirst
      (operatorConstants X) (α.pullback f))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((biRestriction hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) := by
    -- the two sides differ in the spelling of `X`: compare the functors, not their values
    have h₀ := (ObjectProperty.prop_inverseImage_iff (fun K => CochainComplex.IsKInjective K) _
      (((biRestriction hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).2
        (isKInjective_restrictScalars_map_biRestriction @hT h hφ hπ hf hflat hAnn I)
    exact (ObjectProperty.prop_inverseImage_iff (fun K => CochainComplex.IsKInjective K)
      ((SheafOfModules.restrictScalars (pairFirst (operatorConstants X)
        (α.pullback f))).mapHomologicalComplex (ComplexShape.up ℤ)) _).1 h₀
  have := isKInjective_firstFactor X (dualityResolution X)
  let push := (inverseImagePushforward f R).mapHomologicalComplex (ComplexShape.up ℤ)
  let image := T.embeddingImage.mapHomologicalComplex (ComplexShape.up ℤ)
  let F := (dualComplexFunctor X (dualityResolution X) ⋙
    T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ push
  let G := image.op ⋙ SheafHomComplex.functor (fun U => h.map_mul_comm hφ hπ U.unop) I
  let τ : F ⟶ G := Functor.whiskerRight (tensorHomComparison @hT (isTensorPair_biOperators X)
        (rfl : (firstFactor X).hom = firstFactorPresheaf X ≫ toBiOperatorSheaf X)
        (rfl : (secondFactor X).hom = secondFactorPresheaf X ≫ toBiOperatorSheaf X)
        (dualityResolution X) ≫ SheafHomComplex.postcomp
          (pairFirst_mul_pairSecond (operatorConstants X) (α.pullback f)) b) push ≫
    imageRestrictionComparison hT h hφ hπ hf hAnn I
  have hF : (HomologicalComplex.quasiIso (SheafOfModules.{u} (differentialOperatorSheaf X))
      (ComplexShape.up ℤ)).op.IsInvertedBy (F ⋙ DerivedCategory.Q) := fun K L g hg => by
    have : QuasiIso g.unop := hg
    have : QuasiIso ((dualComplexFunctor X (dualityResolution X)).map g) :=
      SheafHomComplex.quasiIso_complexMap (φ := firstFactor X) (ψ := secondFactor X)
        (dualityResolution X) (fun W => firstFactor_mul_secondFactor X W.unop) g.unop
    have : QuasiIso ((T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((dualComplexFunctor X (dualityResolution X)).map g)) :=
      HomologicalComplex.quasiIso_map_of_preservesHomology _ T.sheafTensorOnSheaves
    have : QuasiIso (push.map ((T.sheafTensorOnSheaves.mapHomologicalComplex
        (ComplexShape.up ℤ)).map ((dualComplexFunctor X (dualityResolution X)).map g))) :=
      HomologicalComplex.quasiIso_map_of_preservesHomology _ (inverseImagePushforward f R)
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 this
  have hG : (HomologicalComplex.quasiIso (SheafOfModules.{u} (differentialOperatorSheaf X))
      (ComplexShape.up ℤ)).op.IsInvertedBy (G ⋙ DerivedCategory.Q) :=
    DerivedCategory.isInvertedBy_op_comp_Q image _ fun K L g _ => by
      have : QuasiIso (image.map g) :=
        HomologicalComplex.quasiIso_map_of_preservesHomology _ T.embeddingImage
      exact SheafHomComplex.quasiIso_complexMap I (fun U => h.map_mul_comm hφ hπ U.unop)
        (image.map g)
  have : IsIso (imageRestrictionComparison hT h hφ hπ hf hAnn I) := by
    have := isIso_imageRestrictionComparison_app @hT h hφ hπ hf hAnn I
    exact NatIso.isIso_of_isIso_app _
  obtain ⟨eT⟩ := nonempty_embeddingImage_dualityQIso (T := T)
  refine DerivedCategory.nonempty_iso_of_le_quasiIsoLocus hF hG τ
    eT
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ((Functor.opComp _ _).symm ≪≫
        (NatIso.op T.embeddingImage.mapDerivedCategoryFactors).symm ≪≫ Functor.opComp _ _) D ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e ≪≫ (Functor.associator _ _ _).symm)
    _ (DerivedCategory.le_quasiIsoLocus_whiskerRight_comp (inverseImagePushforward f R)
      (tensorHomComparison @hT (isTensorPair_biOperators X)
        (rfl : (firstFactor X).hom = firstFactorPresheaf X ≫ toBiOperatorSheaf X)
        (rfl : (secondFactor X).hom = secondFactorPresheaf X ≫ toBiOperatorSheaf X)
        (dualityResolution X) ≫ SheafHomComplex.postcomp
          (pairFirst_mul_pairSecond (operatorConstants X) (α.pullback f)) b)
      (imageRestrictionComparison hT h hφ hπ hf hAnn I) hF hG _
      (quasiIso_tensorHomPostcomp_of_boundedCoherent @hT b))

end Embedding

section Transfer

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  (g : X ⟶ Y) [IsClosedImmersion g.left]
  [PreservesFiniteLimits (transferBimoduleLeft g).embeddingImage]
  [PreservesFiniteColimits (transferBimoduleLeft g).embeddingImage]

omit [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [IsClosedImmersion g.left]
  [PreservesFiniteLimits (transferBimoduleLeft g).embeddingImage]
  [PreservesFiniteColimits (transferBimoduleLeft g).embeddingImage] in
/-- `Hom(D_{Y←X}, g⁻¹I_Y)` as the value of the functor on complexes. -/
theorem embeddingDualityResolution_eq : embeddingDualityResolution g =
    ((transferBiRestriction g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (dualityResolution Y) :=
  eq_of_heq (obj_heq rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl)

/-- **The embedding image along a closed immersion commutes with the dualities on bounded coherent
complexes**, given a quasi-isomorphism of the complexes behind them. -/
theorem nonempty_duality_embeddingImage_transfer
    (b : transferDualityResolution g ⟶ embeddingDualityResolution g) [hb : QuasiIso b] :
    Nonempty ((DerivedCategory.boundedHomologyIn (IsCoherentDModule (X := X))).ι.op ⋙ duality X ⋙
        (transferBimoduleLeft g).embeddingImage.mapDerivedCategory ≅
      (DerivedCategory.boundedHomologyIn (IsCoherentDModule (X := X))).ι.op ⋙
        (transferBimoduleLeft g).embeddingImage.mapDerivedCategory.op ⋙ duality Y) := by
  have := isKInjective_firstFactor Y (dualityResolution Y)
  refine Exists.elim (exists_quasiIso_of_heq ?_ ?_ ?_ ?_ b) fun b' hb' =>
    nonempty_duality_embeddingImage_iso (no_implicit_lambda% hasConstants_transferBimoduleLeft g)
      (isTensorPair_biOperators Y) (toE := toBiOperatorSheaf Y) (φ := firstFactor Y)
      (π := secondFactor Y) rfl rfl g.left.isClosedEmbedding
      (isStalkFlat_transferBimoduleLeft_of_isClosedImmersion g)
      (isAnnihilated_sheafTensor_transferBimoduleLeft g) (dualityResolution Y) b' (hb := hb')
      (dualityQIso Y)
  · rfl
  · rfl
  · exact obj_heq rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl
  · exact (heq_of_eq (embeddingDualityResolution_eq g)).trans
      (obj_heq rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl)

end Transfer

section Holonomic

open ProperComparison

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **`g_* D_X ≅ D_Y g_*` on holonomic complexes** along a closed immersion, given a
quasi-isomorphism of the complexes behind them. -/
theorem nonempty_holDual_holPush_of_quasiIso (P : HolonomicPreservation.{w} k)
    {X Y : SmoothVariety k} (g : X ⟶ Y) [IsClosedImmersion (toSchemeHom g)]
    (b : transferDualityResolution g.hom ⟶ embeddingDualityResolution g.hom) [hb : QuasiIso b] :
    Nonempty (P.holDual X ⋙ P.holPush g ≅ (P.holPush g).op ⋙ P.holDual Y) := by
  have : IsClosedImmersion g.hom.left := inferInstanceAs (IsClosedImmersion (toSchemeHom g))
  have hflat := isStalkFlat_transferBimoduleLeft_of_isClosedImmersion g.hom
  obtain ⟨h₁, h₂⟩ :=
    hflat.preservesFiniteLimits_colimits_embeddingImage g.hom.left.isClosedEmbedding
  obtain ⟨e⟩ := nonempty_duality_embeddingImage_transfer g.hom b
  have hm : holonomicComplexes X.obj ≤ DerivedCategory.TStructure.t.minus := fun _ h => h.1.2
  have hc : holonomicComplexes X.obj ≤
      DerivedCategory.boundedHomologyIn (IsCoherentDModule (X := X.obj)) :=
    fun _ h => ⟨h.1, fun n => (h.2 n).1⟩
  exact nonempty_comp_iso_op_comp_of_lift (D := P.holDual X) (D' := P.holDual Y)
    (P := P.holPush g) (ι := (holonomicComplexes X.obj).ι) (F := directImage g.hom)
    (G := (transferBimoduleLeft g.hom).embeddingImage.mapDerivedCategory)
    (holonomicComplexes Y.obj).fullyFaithfulι (ObjectProperty.ιOfLE hc)
    (κ := (DerivedCategory.boundedHomologyIn (IsCoherentDModule (X := X.obj))).ι) rfl rfl rfl
    (ObjectProperty.liftCompιIso _ _ _) (ObjectProperty.ιOfLE hm)
    (κ' := DerivedCategory.TStructure.t.minus.ι) rfl
    (directImageIsoEmbeddingImage g.hom g.hom.left.isClosedEmbedding hflat) e

end Holonomic

end LanglandsSatake

end

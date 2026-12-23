import Canon.Lemmas.ClassicalLanglands.SixOperations.BoundedDevissage
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDerivedExchange
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageTriangulated
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.EffaceableHomology
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.PairTor
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.ProductPullback
import Canon.Lemmas.LanglandsSatake.Pinning.InverseImageDegreeZero

/-!
# The derived inverse image of an external product

For a map `f : X ⟶ Y` of smooth schemes the cohomology of `L(f × 1)^* (M ⊠ B)` is that of `Lf^* M`
times `B`: both sides agree in degree zero, and every module is a quotient of one with stalks
projective over the operators, on which neither has other cohomology.

## Main results

* `LanglandsSatake.nonempty_homology_derivedInverseImage_externalProduct`
* `LanglandsSatake.nonempty_derivedInverseImage_externalProduct_single`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands DerivedCategory TensorProduct

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [CharZero k] {X Y T : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth T.hom]

omit [CharZero k] [Smooth Y.hom] in
/-- Every module is a quotient of one with stalks projective over the operators. -/
theorem exists_epi_projective_stalks (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    ∃ (Q : SheafOfModules.{u} (differentialOperatorSheaf Y)) (π : Q ⟶ M), Epi π ∧ ∀ y,
      Projective ((DerivedTensor.moduleStalk (differentialOperatorSheaf Y).obj y).obj Q.val) := by
  let adj := PresheafOfModules.sheafificationAdjunction.{u}
    (𝟙 (differentialOperatorSheaf Y).obj)
  let a := PresheafOfModules.sheafification (𝟙 (differentialOperatorSheaf Y).obj)
  have : a.IsLeftAdjoint := adj.isLeftAdjoint
  have : IsIso (adj.counit.app M) := NatIso.isIso_app_of_isIso (α := adj.counit) M
  have : Epi (a.map ((inducedAction (constantsHom Y)).app M.val)) := a.map_epi _
  exact ⟨a.obj ((induced (constantsHom Y)).obj M.val),
    a.map ((inducedAction (constantsHom Y)).app M.val) ≫ adj.counit.app M, epi_comp _ _,
    projective_moduleStalk_sheafification (constantsHom Y)
      (isSplitEpi_inducedAction_app_induced (constantsHom Y) M.val)⟩

/-- A stalk projective over the operators is flat over the functions. -/
theorem flat_stalk_of_projective (Q : SheafOfModules.{u} (differentialOperatorSheaf Y))
    (y : Y.left)
    [hQ : Projective ((DerivedTensor.moduleStalk (differentialOperatorSheaf Y).obj y).obj Q.val)] :
    Module.Flat (Y.left.presheaf.stalk y) ↑(TopCat.Presheaf.stalk Q.val.presheaf y) := by
  obtain ⟨U, hyU, hU, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := Y) y
  have : Module.Projective (OperatorStalk Y y) ↑(TopCat.Presheaf.stalk Q.val.presheaf y) :=
    (IsProjective.iff_projective _).2 hQ
  exact (stalkFrame Y hU c hyU).isFlatLeft_of_projective
    (M := ↑(TopCat.Presheaf.stalk Q.val.presheaf y))

omit [Smooth X.hom] in
/-- An inverse image of a module with flat stalks has flat stalks. -/
theorem flat_stalk_transferPullback (g : X ⟶ Y)
    (Q : SheafOfModules.{u} (differentialOperatorSheaf Y)) (x : X.left)
    [Module.Flat (Y.left.presheaf.stalk (g.left x))
      ↑(TopCat.Presheaf.stalk Q.val.presheaf (g.left x))] :
    Module.Flat (X.left.presheaf.stalk x)
      ↑(TopCat.Presheaf.stalk (transferPullback g Q).val.presheaf x) := by
  let := (g.left.stalkMap x).hom.toAlgebra
  obtain ⟨e, -⟩ := exists_transferStalkEquiv g x
  exact Module.Flat.of_linearEquiv (e Q).symm

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [Smooth (X ⨯ T).hom] [Smooth (Y ⨯ T).hom] (f : X ⟶ Y)
  (B : SheafOfModules.{u} (differentialOperatorSheaf T))

omit [CharZero k] [Smooth X.hom] [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The projection to the second factor of a product over a field is flat when the first factor is
smooth. -/
theorem flat_prod_snd (X T : Over (Spec (CommRingCat.of k))) [Smooth X.hom] :
    Flat (prod.snd : X ⨯ T ⟶ T).left :=
  MorphismProperty.of_isPullback (isPullback_prod_left X T) inferInstance

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] [Smooth T.hom] [Smooth (X ⨯ T).hom]
  [Smooth (Y ⨯ T).hom] in
/-- A module without higher Tor along a map has no higher inverse images along it. -/
theorem isZero_homology_derivedInverseImage_of_acyclic {Z' Z : Over (Spec (CommRingCat.of k))}
    (g : Z' ⟶ Z) (M : SheafOfModules.{u} (differentialOperatorSheaf Z))
    (hM : ∀ z, (transferBimodule g).IsTorAcyclicAt z
      ((DerivedTensor.moduleStalk (differentialOperatorSheaf Z).obj (g.left z)).obj M.val))
    {i : ℤ} (hi : i ≠ 0) :
    IsZero ((homologyFunctor _ i).obj ((derivedInverseImage g).obj
      ((singleFunctor _ 0).obj M))) :=
  SheafOfModules.isZero_of_stalkAb _ fun z =>
    RelativeBimodule.isZero_stalk_homology_derivedTensor_single (constantsHom Z)
      (transferBimodule g) M z (hM z) hi

omit [Smooth X.hom] [Smooth Y.hom] [Smooth (X ⨯ T).hom] [Smooth (Y ⨯ T).hom] in
/-- A tensor product with an inverse image from the base has no higher inverse images along maps
over which the base stays flat, if the first factor has flat stalks. -/
theorem isZero_homology_derivedInverseImage_tensor {Z' Z : Over (Spec (CommRingCat.of k))}
    [Smooth Z.hom] (g : Z' ⟶ Z) (q : Z ⟶ T) [Flat q.left] [Flat (g ≫ q).left]
    (P : SheafOfModules.{u} (differentialOperatorSheaf Z))
    (hP : ∀ z, Module.Flat (Z.left.presheaf.stalk (g.left z))
      ↑(TopCat.Presheaf.stalk P.val.presheaf (g.left z)))
    {i : ℤ} (hi : i ≠ 0) :
    IsZero ((homologyFunctor _ i).obj ((derivedInverseImage g).obj
      ((singleFunctor _ 0).obj (tensorOverFunctions P (transferPullback q B))))) :=
  isZero_homology_derivedInverseImage_of_acyclic g (tensorOverFunctions P (transferPullback q B))
    (fun z => isTorAcyclicAt_tensor_transferPullback g q P B z (hP z)) hi

omit [Smooth (X ⨯ T).hom] in
/-- The external product with a module with projective stalks has no higher Tor. -/
theorem isZero_homology_derivedInverseImage_externalProduct
    (Q : SheafOfModules.{u} (differentialOperatorSheaf Y))
    (hQ : ∀ y, Projective ((DerivedTensor.moduleStalk (differentialOperatorSheaf Y).obj y).obj Q.val))
    {i : ℤ} (hi : i ≠ 0) :
    IsZero ((homologyFunctor _ i).obj ((derivedInverseImage (prod.map f (𝟙 T))).obj
      ((singleFunctor _ 0).obj (((externalProduct Y T).obj Q).obj B)))) := by
  have := flat_prod_snd Y T
  have : Flat (prod.map f (𝟙 T) ≫ (prod.snd : Y ⨯ T ⟶ T)).left := by
    rw [prod.map_snd, Category.comp_id]
    exact flat_prod_snd X T
  have h := isZero_homology_derivedInverseImage_tensor B (prod.map f (𝟙 T))
    (prod.snd : Y ⨯ T ⟶ T) (transferPullback (prod.fst : Y ⨯ T ⟶ Y) Q)
    (fun z => by
      have := flat_stalk_of_projective Q
        ((prod.fst : Y ⨯ T ⟶ Y).left ((prod.map f (𝟙 T)).left z)) (hQ := hQ _)
      exact flat_stalk_transferPullback _ Q _) hi
  rw [externalProduct_obj_obj]
  exact h

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] [Smooth T.hom] [Smooth (X ⨯ T).hom]
  [Smooth (Y ⨯ T).hom] in
/-- A module with projective stalks has no higher derived inverse images. -/
theorem isZero_homology_derivedInverseImage_of_projective
    (Q : SheafOfModules.{u} (differentialOperatorSheaf Y))
    (hQ : ∀ y, Projective ((DerivedTensor.moduleStalk (differentialOperatorSheaf Y).obj y).obj Q.val))
    {i : ℤ} (hi : i ≠ 0) :
    IsZero ((homologyFunctor _ i).obj
      ((derivedInverseImage f).obj ((singleFunctor _ 0).obj Q))) :=
  isZero_homology_derivedInverseImage_of_acyclic f Q (fun x =>
    @RelativeBimodule.IsTorAcyclicAt.of_projective _ _ _ _ _ (transferBimodule f) _ _
      (hQ (f.left x))) hi

/-- **The cohomology of `L(f × 1)^* (M ⊠ B)` is that of `Lf^* M` times `B`.** -/
theorem nonempty_homology_derivedInverseImage_externalProduct
    (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) (i : ℤ) :
    Nonempty ((homologyFunctor _ i).obj ((derivedInverseImage (prod.map f (𝟙 T))).obj
        ((singleFunctor _ 0).obj (((externalProduct Y T).obj M).obj B))) ≅
      ((externalProduct X T).obj ((homologyFunctor _ i).obj
        ((derivedInverseImage f).obj ((singleFunctor _ 0).obj M)))).obj B) := by
  obtain ⟨θ⟩ := nonempty_externalProduct_transferPullback_iso B f
  refine nonempty_homology_exchange_of_effaceable (derivedInverseImage (prod.map f (𝟙 T)))
    (derivedInverseImage f) ((externalProduct Y T).flip.obj B) ((externalProduct X T).flip.obj B)
    (fun _ => inferInstance) (fun _ => inferInstance) ?_ (fun N => ?_) M i
  · exact Functor.isoWhiskerLeft _ (RelativeBimodule.derivedTensorSingleHomologyIso
      (constantsHom (Y ⨯ T)) (transferBimodule (prod.map f (𝟙 T)))) ≪≫ θ ≪≫
      Functor.isoWhiskerRight (RelativeBimodule.derivedTensorSingleHomologyIso
        (constantsHom Y) (transferBimodule f)).symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Functor.associator _ _ _)
  · obtain ⟨Q, π, hπ, hQ⟩ := exists_epi_projective_stalks N
    exact ⟨Q, π, hπ, fun j hj =>
      ⟨isZero_homology_derivedInverseImage_externalProduct f B Q hQ hj.ne,
        isZero_homology_derivedInverseImage_of_projective f Q hQ hj.ne⟩⟩

/-- **`L(f × 1)^* (M ⊠ B) ≅ (N ⊠ B)[-n]` if `Lf^* M ≅ N[-n]`.** -/
theorem nonempty_derivedInverseImage_externalProduct_single (n : ℤ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf Y))
    (N : SheafOfModules.{u} (differentialOperatorSheaf X))
    (e : (derivedInverseImage f).obj ((singleFunctor _ 0).obj M) ≅ (singleFunctor _ n).obj N) :
    Nonempty ((derivedInverseImage (prod.map f (𝟙 T))).obj
        ((singleFunctor _ 0).obj (((externalProduct Y T).obj M).obj B)) ≅
      (singleFunctor _ n).obj (((externalProduct X T).obj N).obj B)) := by
  let E := (externalProduct X T).flip.obj B
  let K := (derivedInverseImage (prod.map f (𝟙 T))).obj
    ((singleFunctor _ 0).obj (((externalProduct Y T).obj M).obj B))
  have hN : ∀ j, j ≠ n → IsZero ((homologyFunctor _ j).obj ((singleFunctor _ n).obj N)) :=
    fun j hj => hj.lt_or_gt.elim
      (fun h => isZero_of_isGE ((singleFunctor _ n).obj N) n j h)
      fun h => isZero_of_isLE ((singleFunctor _ n).obj N) n j h
  have hz : ∀ j, j ≠ n → IsZero ((homologyFunctor _ j).obj K) := fun j hj =>
    (E.map_isZero (IsZero.of_iso (hN j hj) ((homologyFunctor _ j).mapIso e))).of_iso
      (nonempty_homology_derivedInverseImage_externalProduct f B M j).some
  have : K.IsGE n := (isGE_iff _ _).2 fun j hj => hz j hj.ne
  have : K.IsLE n := (isLE_iff _ _).2 fun j hj => hz j hj.ne'
  obtain ⟨a⟩ := nonempty_iso_single_homology K n
  obtain ⟨b⟩ := nonempty_homology_derivedInverseImage_externalProduct f B M n
  exact ⟨a ≪≫ (singleFunctor _ n).mapIso (b ≪≫ E.mapIso ((homologyFunctor _ n).mapIso e ≪≫
    (singleFunctorCompHomologyFunctorIso _ n).app N))⟩

end LanglandsSatake

end

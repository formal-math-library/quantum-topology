/-
Centred bimodule categories and their functors: the structures of the proofs and the official ones.
-/
import Canon.BraidedDualizability.Base.Proofs.CenteredHom
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Pairing
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.TargetTransport

/-!
# Centred bimodule categories and their functors

Let `k` be a field in the universe `u`, and let all categories have objects in `Type (u + 1)` and
morphisms in `Type u`, as in the official definitions. A central algebra of the proofs,
`Canon.CentralAlgebra`, has a central functor for each of the two braided tensor categories, an
official one, `PrTensor.CentralAlg`, has one central functor on pairs. The translations `algBack`
and `alg` keep the tensor category.

For central algebras `Z` and `W` of the proofs, the centred bimodule categories of the proofs
between `Z` and `W` are the official ones between `algBack Z` and `algBack W`. The functors of the
proofs between two of them, `Canon.CenteredBimodule.Hom`, are the official ones,
`PrTensor.CenteredBimod.Hom`, with the same underlying functor, the same composition and the same
transformations.

## Main definitions and statements

* `Published2.Links.BraidedMorita.centeredEquiv`: centred bimodule categories.
* `Published2.Links.BraidedMorita.homEquiv`: their functors.
* `Published2.Links.BraidedMorita.homEquiv_comp`: composites of functors.
* `Published2.Links.BraidedMorita.transformationEquiv`: transformations of functors.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open BraidedDualizability Canon.Bridge.PrTensorCells

universe u

namespace Published2.Links.BraidedMorita

variable {k : Type u} [Field k]

section Structures

variable {V : Type*} [Category V] [MonoidalCategory V]
  {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type*} [Category D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {F F' : V ⥤ Canon.DrinfeldCenter C} [F.Monoidal] [F'.Monoidal]
  {G G' : V ⥤ Canon.DrinfeldCenter D} [G.Monoidal] [G'.Monoidal]
  {M : Type*} [Category M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [Canon.BimoduleCategory k C D M]
  {N : Type*} [Category N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  [MonoidalRightAction D N] [Canon.BimoduleCategory k C D N]

/-- Moving a centred structure forth and back along the source changes nothing. -/
theorem mapSource_symm_mapSource (φ : F ≅ F') [NatTrans.IsMonoidal φ.hom]
    [NatTrans.IsMonoidal φ.symm.hom] (η : Canon.CenteredStructure k F G M) :
    CenteredTransport.mapSource φ.symm (CenteredTransport.mapSource φ η) = η := by
  refine CenteredTransport.ext fun a m => ?_
  have h : (φ.hom.app a).f ≫ (φ.inv.app a).f = 𝟙 _ :=
    congrArg Center.Hom.f (φ.hom_inv_id_app a)
  rw [CenteredTransport.mapSource_iso_hom, CenteredTransport.mapSource_iso_hom,
    ← MonoidalLeftAction.comp_actionHomLeft_assoc]
  exact (congrArg (fun t => t ⊵ₗ m ≫ (η.iso a m).hom) h).trans (by simp)

/-- A bimodule functor that is centred stays so when the central functors of the source are
replaced by isomorphic ones. -/
theorem isCentered_mapSource (φ : F ≅ F') [NatTrans.IsMonoidal φ.hom]
    {T : Canon.BimoduleFunctor k C D M N} {η : Canon.CenteredStructure k F G M}
    {η' : Canon.CenteredStructure k F G N} (h : T.IsCentered η η') :
    T.IsCentered (CenteredTransport.mapSource φ η) (CenteredTransport.mapSource φ η') :=
  fun a m => by
    rw [CenteredTransport.mapSource_iso_hom, CenteredTransport.mapSource_iso_hom, Functor.map_comp,
      Category.assoc, ← h a m]
    simp

/-- A bimodule functor that is centred stays so when the central functors of the target are
replaced by isomorphic ones. -/
theorem isCentered_mapTarget (ψ : G ≅ G') [NatTrans.IsMonoidal ψ.hom]
    {T : Canon.BimoduleFunctor k C D M N} {η : Canon.CenteredStructure k F G M}
    {η' : Canon.CenteredStructure k F G N} (h : T.IsCentered η η') :
    T.IsCentered (CenteredTransport.mapTarget ψ η) (CenteredTransport.mapTarget ψ η') :=
  fun a m => by
    rw [CenteredTransport.mapTarget_iso_hom, CenteredTransport.mapTarget_iso_hom, Functor.map_comp,
      reassoc_of% (h a m), Category.assoc]
    simp

/-- A bimodule functor is centred exactly when it is so after the central functors of the source
are replaced by isomorphic ones. -/
theorem isCentered_mapSource_iff (φ : F ≅ F') [NatTrans.IsMonoidal φ.hom]
    [NatTrans.IsMonoidal φ.symm.hom] {T : Canon.BimoduleFunctor k C D M N}
    {η : Canon.CenteredStructure k F G M} {η' : Canon.CenteredStructure k F G N} :
    T.IsCentered (CenteredTransport.mapSource φ η) (CenteredTransport.mapSource φ η') ↔
      T.IsCentered η η' :=
  ⟨fun h => by simpa only [mapSource_symm_mapSource] using isCentered_mapSource φ.symm h,
    isCentered_mapSource φ⟩

/-- A bimodule functor is centred exactly when it is so after the central functors of the target
are replaced by isomorphic ones. -/
theorem isCentered_mapTarget_iff (ψ : G ≅ G') [NatTrans.IsMonoidal ψ.hom]
    [NatTrans.IsMonoidal ψ.symm.hom] {T : Canon.BimoduleFunctor k C D M N}
    {η : Canon.CenteredStructure k F G M} {η' : Canon.CenteredStructure k F G N} :
    T.IsCentered (CenteredTransport.mapTarget ψ η) (CenteredTransport.mapTarget ψ η') ↔
      T.IsCentered η η' :=
  ⟨fun h => by
    simpa only [AdjointOne.mapTarget_symm_mapTarget] using isCentered_mapTarget ψ.symm h,
    isCentered_mapTarget ψ⟩

end Structures

section Transport

variable {A B : Canon.BraidedTensorCat.{u, u, u + 1} k} {T : Canon.TensorCat.{u, u, u + 1} k}
  {s t : Canon.CentralStructure k A.carrier B.carrier T.carrier}

/-- Moving the source forth and back changes nothing. -/
theorem source_symm_source (e : CentralStructureIso s t) {D : Canon.CentralAlgebra A B}
    (M : Canon.CenteredBimodule (⟨T, s⟩ : Canon.CentralAlgebra A B) D) :
    e.symm.source (e.source M) = M := by
  have : NatTrans.IsMonoidal e.leftIso.symm.hom := e.symm.leftIso_isMonoidal
  have : NatTrans.IsMonoidal e.rightIso.symm.hom := e.symm.rightIso_isMonoidal
  exact congrArg₂ (Canon.CenteredBimodule.mk _) (mapSource_symm_mapSource _ _)
    (mapSource_symm_mapSource _ _)

/-- Centred bimodules along an isomorphism of the central structures of the source. -/
noncomputable def sourceEquiv (e : CentralStructureIso s t) (D : Canon.CentralAlgebra A B) :
    Canon.CenteredBimodule (⟨T, s⟩ : Canon.CentralAlgebra A B) D ≃
      Canon.CenteredBimodule (⟨T, t⟩ : Canon.CentralAlgebra A B) D where
  toFun := e.source
  invFun := e.symm.source
  left_inv := source_symm_source e
  right_inv := source_symm_source e.symm

/-- Centred bimodules along an isomorphism of the central structures of the target. -/
noncomputable def targetEquiv (e : CentralStructureIso s t) (C : Canon.CentralAlgebra A B) :
    Canon.CenteredBimodule C (⟨T, s⟩ : Canon.CentralAlgebra A B) ≃
      Canon.CenteredBimodule C (⟨T, t⟩ : Canon.CentralAlgebra A B) where
  toFun := e.target
  invFun := e.symm.target
  left_inv := AdjointOne.target_symm_target e
  right_inv := AdjointOne.target_symm_target e.symm

/-- The functors between two centred bimodules do not change when the central structures of the
source are replaced by isomorphic ones. -/
noncomputable def homSourceEquiv (e : CentralStructureIso s t) {D : Canon.CentralAlgebra A B}
    (M N : Canon.CenteredBimodule (⟨T, s⟩ : Canon.CentralAlgebra A B) D) :
    Canon.CenteredBimodule.Hom M N ≃ Canon.CenteredBimodule.Hom (e.source M) (e.source N) :=
  have : NatTrans.IsMonoidal e.leftIso.symm.hom := e.symm.leftIso_isMonoidal
  have : NatTrans.IsMonoidal e.rightIso.symm.hom := e.symm.rightIso_isMonoidal
  { toFun F := ⟨F.functor, F.preservesColimits, (isCentered_mapSource_iff _).2 F.centered_left,
      (isCentered_mapSource_iff _).2 F.centered_right⟩
    invFun F := ⟨F.functor, F.preservesColimits, (isCentered_mapSource_iff _).1 F.centered_left,
      (isCentered_mapSource_iff _).1 F.centered_right⟩
    left_inv _ := rfl
    right_inv _ := rfl }

/-- The functors between two centred bimodules do not change when the central structures of the
target are replaced by isomorphic ones. -/
noncomputable def homTargetEquiv (e : CentralStructureIso s t) {C : Canon.CentralAlgebra A B}
    (M N : Canon.CenteredBimodule C (⟨T, s⟩ : Canon.CentralAlgebra A B)) :
    Canon.CenteredBimodule.Hom M N ≃ Canon.CenteredBimodule.Hom (e.target M) (e.target N) :=
  have : NatTrans.IsMonoidal e.leftIso.symm.hom := e.symm.leftIso_isMonoidal
  have : NatTrans.IsMonoidal e.rightIso.symm.hom := e.symm.rightIso_isMonoidal
  { toFun F := ⟨F.functor, F.preservesColimits, (isCentered_mapTarget_iff _).2 F.centered_left,
      (isCentered_mapTarget_iff _).2 F.centered_right⟩
    invFun F := ⟨F.functor, F.preservesColimits, (isCentered_mapTarget_iff _).1 F.centered_left,
      (isCentered_mapTarget_iff _).1 F.centered_right⟩
    left_inv _ := rfl
    right_inv _ := rfl }

end Transport

variable {A B : PrTensor.BrTensCat k}

/-- The centred bimodule categories of the proofs between two official central algebras are the
official ones, with the same underlying bimodule category. -/
noncomputable def officialEquiv (C D : PrTensor.CentralAlg A B) :
    Canon.CenteredBimodule (alg C) (alg D) ≃ PrTensor.CenteredBimod C D where
  toFun := centeredBack
  invFun := centered
  left_inv := centered_centeredBack
  right_inv := centeredBack_centered

/-- The functors of the proofs between two official centred bimodule categories are the official
ones, with the same underlying functor. -/
noncomputable def officialHomEquiv {C D : PrTensor.CentralAlg A B}
    (P Q : PrTensor.CenteredBimod C D) :
    Canon.CenteredBimodule.Hom (centered P) (centered Q) ≃ (P ⟶ Q) where
  toFun := centeredHomBack
  invFun := centeredHom
  left_inv _ := rfl
  right_inv _ := rfl

/-- The centred bimodule categories of the proofs between two central algebras are the official
ones between the corresponding official central algebras, with the same underlying bimodule
category. -/
noncomputable def centeredEquiv (Z W : Canon.CentralAlgebra (br A) (br B)) :
    Canon.CenteredBimodule Z W ≃ PrTensor.CenteredBimod (algBack Z) (algBack W) :=
  (sourceEquiv (algBackIso Z).symm W).trans
    ((targetEquiv (algBackIso W).symm (alg (algBack Z))).trans
      (officialEquiv (algBack Z) (algBack W)))

/-- The underlying categories agree. -/
theorem centeredEquiv_carrier {Z W : Canon.CentralAlgebra (br A) (br B)}
    (M : Canon.CenteredBimodule Z W) : (centeredEquiv Z W M).carrier = M.carrier :=
  rfl

/-- The underlying functor of an official functor of centred bimodule categories. -/
abbrev underlying {C D : PrTensor.CentralAlg A B} {P Q : PrTensor.CenteredBimod C D} (G : P ⟶ Q) :
    P.carrier ⥤ Q.carrier :=
  G.toHom.toBimoduleFunctor.toFunctor

/-- The functors of the proofs between two centred bimodule categories are the official ones
between the corresponding official centred bimodule categories. -/
noncomputable def homEquiv {Z W : Canon.CentralAlgebra (br A) (br B)}
    (P Q : PrTensor.CenteredBimod (algBack Z) (algBack W)) :
    Canon.CenteredBimodule.Hom ((centeredEquiv Z W).symm P) ((centeredEquiv Z W).symm Q) ≃
      (P ⟶ Q) :=
  (homSourceEquiv (algBackIso Z) _ _).symm.trans
    ((homTargetEquiv (algBackIso W) (centered P) (centered Q)).symm.trans (officialHomEquiv P Q))

/-- The underlying functors agree. -/
theorem homEquiv_toFunctor {Z W : Canon.CentralAlgebra (br A) (br B)}
    {P Q : PrTensor.CenteredBimod (algBack Z) (algBack W)}
    (F : Canon.CenteredBimodule.Hom ((centeredEquiv Z W).symm P) ((centeredEquiv Z W).symm Q)) :
    underlying (homEquiv P Q F) = F.functor.toFunctor :=
  rfl

/-- Composites of functors correspond. -/
theorem homEquiv_comp {Z W : Canon.CentralAlgebra (br A) (br B)}
    {P Q R : PrTensor.CenteredBimod (algBack Z) (algBack W)}
    (F : Canon.CenteredBimodule.Hom ((centeredEquiv Z W).symm P) ((centeredEquiv Z W).symm Q))
    (G : Canon.CenteredBimodule.Hom ((centeredEquiv Z W).symm Q) ((centeredEquiv Z W).symm R))
    (H : Canon.CenteredBimodule.Hom ((centeredEquiv Z W).symm P) ((centeredEquiv Z W).symm R))
    (h : H.functor = F.functor.comp G.functor) :
    homEquiv P R H = homEquiv P Q F ≫ homEquiv Q R G := by
  obtain ⟨H, h1, h2, h3⟩ := H
  subst h
  rfl

/-- Transformations correspond. -/
noncomputable def transformationEquiv {Z W : Canon.CentralAlgebra (br A) (br B)}
    {P Q : PrTensor.CenteredBimod (algBack Z) (algBack W)}
    (F G : Canon.CenteredBimodule.Hom ((centeredEquiv Z W).symm P) ((centeredEquiv Z W).symm Q)) :
    (F.functor ⟶ G.functor) ≃ (homEquiv P Q F ⟶ homEquiv P Q G) :=
  (transEquiv (F := (homEquiv P Q F).toHom) (G := (homEquiv P Q G).toHom)).symm

end Published2.Links.BraidedMorita

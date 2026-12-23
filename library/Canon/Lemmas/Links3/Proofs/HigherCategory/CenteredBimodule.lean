import Canon.BraidedDualizability.Base.Proofs.CenteredHom
import Canon.BraidedDualizability.CentralAdjunction.Proofs.BimoduleTransport
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Pairing
import Canon.PrTensor.CenteredFunctor

/-!
# Braided tensor categories and centred bimodules

`Canon.BraidedTensorCat` and `PrTensor.BrTensCat` bundle the same data. A centred bimodule category
between two central algebras has one centred structure on the pairs of objects of `A` and of `B`
in `PrTensor.CenteredBimod`, and two, one for `A` and one for `B`, in `Canon.CenteredBimodule`.

## Main definitions

* `Published3.Links.brTensCatEquiv`: braided tensor categories correspond.
* `Published3.Links.centeredBimodEquiv`: centred bimodules between official central algebras
  correspond, the two centred structures being the restrictions of the one.
* `Published3.Links.centeredBimoduleEquiv`: so do those between any central algebras in the sense of
  `Canon.CentralAlgebra`.

## Main results

* `Published3.Links.isCenteredFunctor_iff`: a bimodule functor is a morphism of centred bimodules
  exactly when it commutes with both centred structures.
-/

universe u

open CategoryTheory MonoidalCategory Canon.Bridge.PrTensorCells BraidedDualizability
open scoped MonoidalLeftAction MonoidalRightAction

namespace Published3.Links

/-- **Braided tensor categories.** The two notions of a braided tensor category carry the same
data: a category, its linear structure, its tensor product and its braiding. -/
def brTensCatEquiv (k : Type u) [Field k] :
    PrTensor.BrTensCat k ≃ Canon.BraidedTensorCat.{u, u, u + 1} k where
  toFun := br
  invFun := brBack
  left_inv := brBack_br
  right_inv := br_brBack

variable {k : Type u} [Field k]

/-- Moving a centred structure along monoidal isomorphisms of both central functors, and back,
changes nothing. -/
theorem mapSource_mapTarget_symm {A C D M : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
    [Category.{u} C] [MonoidalCategory C] [Preadditive C] [Linear k C] [Category.{u} D]
    [MonoidalCategory D] [Preadditive D] [Linear k D] [Category.{u} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [Canon.BimoduleCategory k C D M]
    {F F' : A ⥤ Canon.DrinfeldCenter C} [F.Monoidal] [F'.Monoidal]
    {G G' : A ⥤ Canon.DrinfeldCenter D} [G.Monoidal] [G'.Monoidal] (φ : F ≅ F')
    [NatTrans.IsMonoidal φ.hom] [NatTrans.IsMonoidal φ.symm.hom] (ψ : G ≅ G')
    [NatTrans.IsMonoidal ψ.hom] [NatTrans.IsMonoidal ψ.symm.hom]
    (η : Canon.CenteredStructure k F' G' M) :
    CenteredTransport.mapSource φ (CenteredTransport.mapTarget ψ
      (CenteredTransport.mapSource φ.symm (CenteredTransport.mapTarget ψ.symm η))) = η := by
  refine CenteredTransport.ext fun a m => ?_
  have h : (φ.inv.app a).f ≫ (φ.hom.app a).f = 𝟙 _ :=
    congrArg Center.Hom.f (φ.inv_hom_id_app a)
  have h' : (ψ.inv.app a).f ≫ (ψ.hom.app a).f = 𝟙 _ :=
    congrArg Center.Hom.f (ψ.inv_hom_id_app a)
  change (φ.inv.app a).f ⊵ₗ m ≫ ((φ.hom.app a).f ⊵ₗ m ≫
    (η.iso a m).hom ≫ m ⊴ᵣ (ψ.inv.app a).f) ≫ m ⊴ᵣ (ψ.hom.app a).f = _
  rw [Category.assoc, Category.assoc, ← MonoidalRightAction.actionHomRight_comp, h',
    ← MonoidalLeftAction.comp_actionHomLeft_assoc, h]
  simp

section Transport

variable {A B : Canon.BraidedTensorCat.{u, u, u + 1} k} {T T' : Canon.TensorCat.{u, u, u + 1} k}
  {s t : Canon.CentralStructure k A.carrier B.carrier T.carrier}
  {s' t' : Canon.CentralStructure k A.carrier B.carrier T'.carrier}

/-- Moving a centred bimodule along isomorphisms of the central structures of both algebras, and
back, changes nothing. -/
theorem source_target_symm (e : CentralStructureIso s t) (e' : CentralStructureIso s' t')
    (M : Canon.CenteredBimodule (⟨T, t⟩ : Canon.CentralAlgebra A B) ⟨T', t'⟩) :
    e.source (e'.target (e.symm.source (e'.symm.target M))) = M :=
  have : NatTrans.IsMonoidal e.leftIso.symm.hom := e.symm.leftIso_isMonoidal
  have : NatTrans.IsMonoidal e.rightIso.symm.hom := e.symm.rightIso_isMonoidal
  have : NatTrans.IsMonoidal e'.leftIso.symm.hom := e'.symm.leftIso_isMonoidal
  have : NatTrans.IsMonoidal e'.rightIso.symm.hom := e'.symm.rightIso_isMonoidal
  congrArg₂ (Canon.CenteredBimodule.mk M.toTensorCatBimodule)
    (mapSource_mapTarget_symm e.leftIso e'.leftIso M.centeredLeft)
    (mapSource_mapTarget_symm e.rightIso e'.rightIso M.centeredRight)

/-- Centred bimodules move along isomorphisms of the central structures of both algebras. -/
noncomputable def moveEquiv (e : CentralStructureIso s t) (e' : CentralStructureIso s' t') :
    Canon.CenteredBimodule (⟨T, s⟩ : Canon.CentralAlgebra A B) ⟨T', s'⟩ ≃
      Canon.CenteredBimodule (⟨T, t⟩ : Canon.CentralAlgebra A B) ⟨T', t'⟩ where
  toFun M := e.source (e'.target M)
  invFun M := e.symm.source (e'.symm.target M)
  left_inv := source_target_symm e.symm e'.symm
  right_inv := source_target_symm e e'

end Transport

variable {A B : PrTensor.BrTensCat k}

attribute [local instance] algLeftMonoidal algRightMonoidal brBraided bimoduleCategory

/-- **Centred bimodules.** A centred structure on the pairs of objects of `A` and `B` is the same as
one for `A` and one for `B`, its restrictions. -/
noncomputable def centeredBimodEquiv (C D : PrTensor.CentralAlg A B) :
    PrTensor.CenteredBimod C D ≃ Canon.CenteredBimodule (alg C) (alg D) where
  toFun := centered
  invFun := centeredBack
  left_inv := centeredBack_centered
  right_inv := centered_centeredBack

/-- **Centred bimodules of any central algebras.** The central algebras `Z` and `W` are given by two
central functors each; their centred bimodules correspond to the official ones of the central
algebras with the products of these functors. -/
noncomputable def centeredBimoduleEquiv (Z W : Canon.CentralAlgebra (br A) (br B)) :
    PrTensor.CenteredBimod (algBack Z) (algBack W) ≃ Canon.CenteredBimodule Z W :=
  (centeredBimodEquiv (algBack Z) (algBack W)).trans (moveEquiv (algBackIso Z) (algBackIso W))

/-- The correspondence keeps the bimodule category. -/
theorem toTensorCatBimodule_centeredBimoduleEquiv (Z W : Canon.CentralAlgebra (br A) (br B))
    (M : PrTensor.CenteredBimod (algBack Z) (algBack W)) :
    (centeredBimoduleEquiv Z W M).toTensorCatBimodule = bimod M.toBimodCatB :=
  rfl

/-- **Morphisms of centred bimodules.** A bimodule functor commutes with the centred structures on
pairs exactly when it commutes with both restrictions. -/
theorem isCenteredFunctor_iff {C D : PrTensor.CentralAlg A B} {M N : PrTensor.CenteredBimod C D}
    (F : M.toBimodCatB ⟶ N.toBimodCatB) :
    PrTensor.CenteredBimod.IsCenteredFunctor M N F ↔
      (bimodHom F).IsCentered (centeredBimodEquiv C D M).centeredLeft
          (centeredBimodEquiv C D N).centeredLeft ∧
        (bimodHom F).IsCentered (centeredBimodEquiv C D M).centeredRight
          (centeredBimodEquiv C D N).centeredRight := by
  constructor
  · intro h
    exact ⟨fun a m => (μ_comm_iff_δ_comm F.toBimoduleFunctor.toFunctor _ _ m _ _).2 (h _ m),
      fun b m => (μ_comm_iff_δ_comm F.toBimoduleFunctor.toFunctor _ _ m _ _).2 (h _ m)⟩
  · rintro ⟨hl, hr⟩ p m
    exact centering_comm_of_restrictions F
      (fun a m => (μ_comm_iff_δ_comm _ _ _ m _ _).1 (hl a m))
      (fun b m => (μ_comm_iff_δ_comm _ _ _ m _ _).1 (hr b m)) p m

end Published3.Links

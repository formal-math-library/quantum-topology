/-
Sub-4-categories of the Morita 4-category of braided tensor categories.
-/
import Canon.BraidedDualizability.Base.Proofs.CenteredComposite
import Canon.BraidedDualizability.CentralAdjunction.Proofs.RegularIso
import Canon.Lemmas.Links2.Proofs.BraidedMorita.Composition
import Canon.Lemmas.Links2.Proofs.BraidedMorita.InducedFunctors
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Subcategory
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.UnitLaw.Left
import Canon.PrTensor.SubBrTens

/-!
# Sub-4-categories of the Morita 4-category of braided tensor categories

Let `k` be a field in the universe `u`, and let all categories have objects in `Type (u + 1)` and
morphisms in `Type u`, as in the official definitions.  A sub-4-category is given by classes of
braided tensor categories, central algebras, centred bimodule categories and functors of these,
which are closed under units, identities, compositions and products.  The proofs ask in addition
that the composites and products exist, and they do not ask that the source and the target of a cell
belong to the sub-4-category.

The official cells that belong to a sub-4-category of the proofs together with their sources and
targets form an official sub-4-category.

## Main definitions

* `Published2.Links.BraidedMorita.subBrTens S`: the official sub-4-category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor Canon.Bridge.PrTensorCells
  BraidedDualizability

universe u

namespace Published2.Links.BraidedMorita

variable {k : Type u} [Field k]

/-- A closed collection of cells contains with a central algebra those with an isomorphic central
structure. -/
theorem algebra_of_centralStructureIso (S : Canon.BraidedMoritaSubcategory k)
    {A B : Canon.BraidedTensorCat.{u, u, u + 1} k} {T : Canon.TensorCat.{u, u, u + 1} k}
    {s t : Canon.CentralStructure k A.carrier B.carrier T.carrier} (e : CentralStructureIso s t)
    (hA : S.object A) (hB : S.object B) (h : S.algebra (⟨T, s⟩ : Canon.CentralAlgebra A B)) :
    S.algebra (⟨T, t⟩ : Canon.CentralAlgebra A B) :=
  (S.isClosed.algebra_comp hA hA hB _ _ (S.isClosed.id_algebra A hA) h).2 _
    ⟨e.compositionTarget (Canon.CentralAlgebraComposition.leftUnit _)⟩

section Composite

open Functor.LaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided
  bimoduleCategory carrier_monoidalPreadditive carrier_monoidalLinear leftFunctorMonoidal
  rightFunctorMonoidal algLeftMonoidal algRightMonoidal

variable {A B : BrTensCat k} {C D E : CentralAlg A B} {M : CenteredBimod C D}
  {N : CenteredBimod D E} {Q : CenteredBimod C E}

/-- The balanced functor of an official composite carries the centred structures of its factors to
those of the composite. -/
theorem carriesCentering_bimodComposite (c : CenteredBimod.Composite M N Q) :
    (bimodComposite c.toComposite).CarriesCentering (centered M).centeredLeft
        (centered N).centeredLeft (centered Q).centeredLeft ∧
      (bimodComposite c.toComposite).CarriesCentering (centered M).centeredRight
        (centered N).centeredRight (centered Q).centeredRight := by
  have key : ∀ (p : A.carrier × B.bop.carrier) (m : M.carrier) (n : N.carrier),
      (Q.centering p ((c.toComposite.functor.functor.obj m).obj n)).hom ≫
        μᵣ (c.toComposite.functor.functor.obj m) n (E.functor.obj p).1 = _ := fun p m n =>
    (congrArg (· ≫ _) (c.centering_eq p m n)).trans (by
      simp only [Category.assoc]
      erw [Functor.RightLinear.δᵣ_comp_μᵣ, Category.comp_id])
  exact ⟨fun a m n => key (a, 𝟙_ B.bop.carrier) m n, fun b m n => key (𝟙_ A.carrier, b) m n⟩

end Composite

section Official

variable (S : Canon.BraidedMoritaSubcategory k)

/-- The official central algebras that belong to a collection of the proofs with their source and
target. -/
def IsOne {A B : BrTensCat k} (C : CentralAlg A B) : Prop :=
  S.object (br A) ∧ S.object (br B) ∧ S.algebra (alg C)

/-- The official centred bimodule categories that belong to a collection of the proofs with their
source and target. -/
def IsTwo {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D) : Prop :=
  IsOne S C ∧ IsOne S D ∧ S.bimodule (centered M)

/-- The official functors of centred bimodule categories that belong to a collection of the proofs
with their source and target. -/
def IsThree {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D} (f : M ⟶ N) :
    Prop :=
  IsTwo S M ∧ IsTwo S N ∧ S.functor (centeredHom f)

variable {S}

/-- The chosen central algebras are closed under composition. -/
theorem isOne_composite {X Y Z : BrTensCat k} {C : CentralAlg X Y} {D : CentralAlg Y Z}
    {E : CentralAlg X Z} (c : CentralAlg.Composite C D E) (hC : IsOne S C) (hD : IsOne S D) :
    IsOne S E :=
  ⟨hC.1, hD.2.1, (S.isClosed.algebra_comp hC.1 hC.2.1 hD.2.1 _ _ hC.2.2 hD.2.2).2 _
    ⟨algComposition c⟩⟩

/-- The chosen central algebras are closed under products. -/
theorem isOne_product {X Y X' Y' XX YY : BrTensCat k} {C : CentralAlg X Y} {C' : CentralAlg X' Y'}
    {PX : BrTensCat.Product X X' XX} {PY : BrTensCat.Product Y Y' YY} {E : CentralAlg XX YY}
    (P : CentralAlg.Product C C' PX PY E) (hC : IsOne S C) (hC' : IsOne S C') : IsOne S E :=
  ⟨(S.isClosed.product _ _ hC.1 hC'.1).2 _ ⟨brProduct PX⟩,
    (S.isClosed.product _ _ hC.2.1 hC'.2.1).2 _ ⟨brProduct PY⟩,
    (S.isClosed.algebra_product hC.1 hC'.1 hC.2.1 hC'.2.1 _ _ _ _ hC.2.2 hC'.2.2).2 _
      ⟨algProduct P⟩⟩

/-- The chosen centred bimodule categories are closed under composition along a 1-morphism. -/
theorem isTwo_composite {X Y : BrTensCat k} {C D E : CentralAlg X Y} {M : CenteredBimod C D}
    {N : CenteredBimod D E} {Q : CenteredBimod C E} (c : CenteredBimod.Composite M N Q)
    (hM : IsTwo S M) (hN : IsTwo S N) : IsTwo S Q :=
  ⟨hM.1, hN.2.1, (S.isClosed.bimodule_comp hM.1.1 hM.1.2.1 hM.1.2.2 hM.2.1.2.2 hN.2.1.2.2 _ _
    hM.2.2 hN.2.2).2 _ (isComposite_centered c)⟩

/-- The chosen centred bimodule categories are closed under composition along an object. -/
theorem isTwo_hcomposite {X Y Z : BrTensCat k} {C₁ D₁ : CentralAlg X Y} {C₂ D₂ : CentralAlg Y Z}
    {M : CenteredBimod C₁ D₁} {N : CenteredBimod C₂ D₂} {CC DD : CentralAlg X Z}
    {cC : CentralAlg.Composite C₁ C₂ CC} {cD : CentralAlg.Composite D₁ D₂ DD}
    {Q : CenteredBimod CC DD} (c : CenteredBimod.HComposite M N cC cD Q) (hM : IsTwo S M)
    (hN : IsTwo S N) : IsTwo S Q :=
  ⟨isOne_composite cC hM.1 hN.1, isOne_composite cD hM.2.1 hN.2.1,
    (S.isClosed.bimodule_hcomp hM.1.1 hM.1.2.1 hN.1.2.1 _ _ hM.1.2.2 hN.1.2.2 hM.2.1.2.2
      hN.2.1.2.2 _ _ hM.2.2 hN.2.2).2 _ ⟨hcompositeForward c⟩⟩

/-- The chosen centred bimodule categories are closed under products. -/
theorem isTwo_product {X Y X' Y' XX YY : BrTensCat k} {C D : CentralAlg X Y}
    {C' D' : CentralAlg X' Y'} {M : CenteredBimod C D} {M' : CenteredBimod C' D'}
    {PX : BrTensCat.Product X X' XX} {PY : BrTensCat.Product Y Y' YY} {CC DD : CentralAlg XX YY}
    {PC : CentralAlg.Product C C' PX PY CC} {PD : CentralAlg.Product D D' PX PY DD}
    {Q : CenteredBimod CC DD} (P : CenteredBimod.Product M M' PC PD Q) (hM : IsTwo S M)
    (hM' : IsTwo S M') : IsTwo S Q :=
  ⟨isOne_product PC hM.1 hM'.1, isOne_product PD hM.2.1 hM'.2.1,
    (S.isClosed.bimodule_product hM.1.1 hM'.1.1 hM.1.2.1 hM'.1.2.1 _ _ hM.1.2.2 hM.2.1.2.2
      hM'.1.2.2 hM'.2.1.2.2 _ _ hM.2.2 hM'.2.2).2 _ ⟨centeredProduct P⟩⟩

variable (S)

/-- **The official sub-4-category of a sub-4-category of the proofs**: the official cells that
belong to it with their sources and targets. -/
def subBrTens : SubBrTens k where
  obj A := S.object (br A)
  one C := IsOne S C
  two M := IsTwo S M
  three f := IsThree S f
  obj_source h := h.1
  obj_target h := h.2.1
  one_source h := h.1
  one_target h := h.2.1
  two_source h := h.1
  two_target h := h.2.1
  obj_vect := S.isClosed.unit
  obj_product T hX hY := (S.isClosed.product _ _ hX hY).2 _ ⟨brProduct T⟩
  one_regular {X} hX := ⟨hX, hX, algebra_of_centralStructureIso S (regularIso X) hX hX
    (S.isClosed.id_algebra _ hX)⟩
  one_composite := isOne_composite
  one_product := isOne_product
  two_regular hC := ⟨hC, hC, S.isClosed.id_bimodule hC.1 hC.2.1 _ hC.2.2⟩
  two_composite := isTwo_composite
  two_hcomposite := isTwo_hcomposite
  two_product := isTwo_product
  three_id {_ _ _ _ M} hM := by
    obtain ⟨⟨H, h₁, h₂, h₃⟩, h, hH⟩ := S.isClosed.id_functor hM.1.1 hM.1.2.1 hM.1.2.2 hM.2.1.2.2 _
      hM.2.2
    dsimp only at h
    subst h
    exact ⟨hM, hM, hH⟩
  three_comp {_ _ _ _ _ _ _ f g} hf hg := by
    obtain ⟨⟨H, h₁, h₂, h₃⟩, h, hH⟩ := S.isClosed.functor_comp hf.1.1.1 hf.1.1.2.1 hf.1.1.2.2
      hf.1.2.1.2.2 hf.1.2.2 hf.2.1.2.2 hg.2.1.2.2 _ _ hf.2.2 hg.2.2
    dsimp only at h
    subst h
    exact ⟨hf.1, hg.2.1, hH⟩
  three_induced {_ _ _ _ _ _ _ _ _ _ _} c c' {_ _ _} hh hf hg :=
    ⟨isTwo_composite c hf.1 hg.1, isTwo_composite c' hf.2.1 hg.2.1,
      (S.isClosed.functor_vcomp hf.1.1.1 hf.1.1.2.1 hf.1.1.2.2 hf.1.2.1.2.2 hg.1.2.1.2.2 _ _
        (isBalancedDeligneKellyProduct_bimodComposite c.toComposite)
        (carriesCentering_bimodComposite c).1 (carriesCentering_bimodComposite c).2
        (isBalancedDeligneKellyProduct_bimodComposite c'.toComposite)
        (carriesCentering_bimodComposite c').1 (carriesCentering_bimodComposite c').2
        hf.1.2.2 hg.1.2.2 hf.2.1.2.2 hg.2.1.2.2 _ _ hf.2.2 hg.2.2).2 _
          ((isInducedFunctor_iff c c' _ _ _).1 hh)⟩
  three_hinduced c c' _ _ _ hh hf hg :=
    ⟨isTwo_hcomposite c hf.1 hg.1, isTwo_hcomposite c' hf.2.1 hg.2.1,
      (S.isClosed.functor_hcomp hf.1.1.1 hf.1.1.2.1 hg.1.1.2.1 hf.1.1.2.2 hg.1.1.2.2 hf.1.2.1.2.2
        hg.1.2.1.2.2 _ _ hf.1.2.2 hg.1.2.2 hf.2.1.2.2 hg.2.1.2.2 _ _ hf.2.2 hg.2.2).2 _
          ((isHInducedFunctor_iff c c' _ _ _).1 hh)⟩
  three_product E E' _ _ _ hh hf hf' :=
    ⟨isTwo_product E hf.1 hf'.1, isTwo_product E' hf.2.1 hf'.2.1,
      (S.isClosed.functor_product hf.1.1.1 hf'.1.1.1 hf.1.1.2.1 hf'.1.1.2.1 hf.1.1.2.2
        hf.1.2.1.2.2 hf'.1.1.2.2 hf'.1.2.1.2.2 _ _ hf.1.2.2 hf'.1.2.2 hf.2.1.2.2 hf'.2.1.2.2 _ _
          hf.2.2 hf'.2.2).2 _ ((isProductFunctor_iff E E' _ _ _).1 hh)⟩

end Official

end Published2.Links.BraidedMorita

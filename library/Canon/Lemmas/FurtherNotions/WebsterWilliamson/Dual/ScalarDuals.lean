import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.Scalars
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.ScalarSums
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.TorsionKernels
import Canon.Lemmas.WeightDuality.SheafScalars

/-!
# Duals of extensions of scalars

Let `O` be a finite free algebra over `A`. The dual of an extension of scalars from `A` to `O` is a
part of a sum of copies of the extension of the dual.

## Main result

* `WebsterWilliamson.QuotientStack.exists_embedsUpTo_ext_scalarExtension`: the result on the maps to
  the shifts of the constant adic sheaf.
-/

open CategoryTheory DerivedCategory Limits Opposite
open FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson

attribute [local instance] Abelian.hasFiniteBiproducts

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {A O : Type} [CommRing A] [CommRing O] [Algebra A O] [Module.Free A O]
  [Module.Finite A O] [HasFrobeniusForm A O]

variable (O) in
/-- An extension of scalars, over the smaller ring, is a sum of copies of the complex. -/
theorem exists_sum_scalarExtension (K : Plus (WeilSheaf S F A)) :
    ∃ (n : ℕ) (p : Fin n → ((scalarRestriction S F A O).mapDerivedPlus.obj
        ((scalarExtension S F A O).mapDerivedPlus.obj K) ⟶ K)) (q : Fin n → (K ⟶ _)),
      ∑ i, p i ≫ q i = 𝟙 _ := by
  obtain ⟨σ, -, h⟩ := isSum_scalarExtension (O := O) (Plus.ι.obj K)
  let e := (Fintype.equivFin (Module.Free.ChooseBasisIndex A O)).symm
  refine ⟨_, fun i ↦ ObjectProperty.homMk (Adjunction.scalarCounit
    (restrictionExtensionAdjunction S F A O).mapDerived _ (Module.Free.chooseBasis A O (e i))),
      fun i ↦ ObjectProperty.homMk (σ (e i)), Plus.ι.map_injective ?_⟩
  rw [Functor.map_sum]
  exact (e.sum_comp fun i ↦ Adjunction.scalarCounit
    (restrictionExtensionAdjunction S F A O).mapDerived _ (Module.Free.chooseBasis A O i) ≫
      σ i).trans h

variable (O) in
/-- The sheaf of the maps between two extensions of scalars is a part of a sum of copies of an
extension of scalars. -/
theorem exists_embedsUpTo_scalarExtension (K L : Plus (WeilSheaf S F A)) :
    ∃ n : ℕ, EmbedsUpTo (1 : O) (((sheafMaps (etaleTopology S F) O).obj
        ((scalarExtension S F A O).rightDerivedFunctorPlus.obj L)).obj
          (op ((scalarExtension S F A O).mapDerivedPlus.obj K)))
      (⨁ fun _ : Fin n ↦ (scalarExtension S F A O).obj
        (((sheafMaps (etaleTopology S F) A).obj L).obj (op K))) := by
  obtain ⟨n, p, q, hpq⟩ := exists_sum_scalarExtension O K
  let adj := restrictionExtensionAdjunction S F A O
  let G := (sheafMaps (etaleTopology S F) A).obj L
  let M := (scalarExtension S F A O).mapDerivedPlus.obj K
  let i : (scalarRestriction S F A O).obj (((sheafMaps (etaleTopology S F) O).obj
      ((scalarExtension S F A O).rightDerivedFunctorPlus.obj L)).obj (op M)) ≅
        G.obj (op ((scalarRestriction S F A O).mapDerivedPlus.obj M)) :=
    (sheafMapsScalarIso (etaleTopology S F) adj L).symm.app (op M)
  have hG : ∑ i, G.map (q i).op ≫ G.map (p i).op = 𝟙 _ := by
    rw [← G.map_id, ← op_id, ← hpq, op_sum, G.map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (G.map_comp _ _).symm
  refine ⟨n, biproduct.lift fun j ↦ adj.homEquiv _ _ (i.hom ≫ G.map (q j).op), fun Z g hg ↦ ?_⟩
  have h₁ (j) : (scalarRestriction S F A O).map g ≫ i.hom ≫ G.map (q j).op = 0 := by
    refine (adj.homEquiv _ _).injective ?_
    have h := congr($hg ≫ biproduct.π _ j)
    rw [Category.assoc, biproduct.lift_π, zero_comp, ← adj.homEquiv_naturality_left] at h
    refine h.trans ?_
    rw [adj.homEquiv_unit, Functor.map_zero, comp_zero]
  have h₂ : (scalarRestriction S F A O).map g = 0 := by
    refine (cancel_mono i.hom).1 ?_
    rw [zero_comp, ← Category.comp_id ((scalarRestriction S F A O).map g ≫ i.hom), ← hG,
      Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Category.assoc, Category.assoc _ i.hom, h₁, zero_comp]
  rw [one_smul]
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext
    (LinearMap.ext fun x ↦ ?_)))
  exact ConcreteCategory.congr_hom (congr(($h₂).hom.app p)) x

variable (O) in
/-- The same for the maps to the shifts of the constant adic sheaf. -/
theorem exists_embedsUpTo_ext_scalarExtension (ℓ : ℕ) (K : Plus (WeilSheaf S F A)) (j : ℤ) :
    ∃ n : ℕ, EmbedsUpTo (1 : O) (((sheafMaps (etaleTopology S F) O).obj
        (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦j⟧)).obj
          (op ((scalarExtension S F A O).mapDerivedPlus.obj K)))
      (⨁ fun _ : Fin n ↦ (scalarExtension S F A O).obj (((sheafMaps (etaleTopology S F) A).obj
        (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ A) 1 ∅))⟦j⟧)).obj
          (op K))) := by
  obtain ⟨β⟩ := nonempty_adicQuotients_iso ℓ A O
  let T := scalarExtension S F A O
  have e : T.obj (locallyConstantSheaf F (adicQuotients ℓ A) 1 ∅) ≅
      locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅ := by
    have e := scalarExtensionLocallyConstantIso (S := S) (F := F) β ∅ 1
    rwa [map_one, map_one, map_one] at e
  let e' : T.rightDerivedFunctorPlus.obj
      (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ A) 1 ∅))⟦j⟧) ≅
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦j⟧ :=
    (rightDerivedExactIso T).app _ ≪≫ (T.mapDerivedPlus.commShiftIso j).app _ ≪≫
      (shiftFunctor _ j).mapIso ((singlePlusIso T).app _ ≪≫ (Plus.singleFunctor _ 0).mapIso e)
  obtain ⟨n, h⟩ := exists_embedsUpTo_scalarExtension O K
    (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ A) 1 ∅))⟦j⟧)
  exact ⟨n, h.of_iso (((sheafMaps (etaleTopology S F) O).mapIso e'.symm).app _) (Iso.refl _)⟩

end WebsterWilliamson.QuotientStack

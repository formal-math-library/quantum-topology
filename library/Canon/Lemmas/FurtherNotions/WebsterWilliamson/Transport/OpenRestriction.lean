import Canon.Lemmas.MicrolocalSheaf.Derived.BaseChange
import Canon.Lemmas.MicrolocalSheaf.Derived.ImageIdentities
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClosedTransport

/-!
# Restriction to open subspaces

Restriction to an open subspace has the extension by zero as left adjoint, which respects closed
subsets. A complex of sheaves is zero if the derived direct images of its restrictions to small open
subspaces are zero, along maps to any spaces.

## Main results

* `FurtherNotions.WebsterWilliamson.extendPlusAdjunction`
* `FurtherNotions.WebsterWilliamson.isZero_of_forall_exists_opens`
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Topology TopCat.Sheaf.Microlocal TopCat.SheafComplex
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {R : Type u} [Ring R] {X Y : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

section Extension

variable {j : X ⟶ Y} (hj : IsOpenEmbedding j)

variable (R) in
/-- Extension by zero along an open embedding is left adjoint to the inverse image. -/
def extendPlusAdjunction : (extendByZero (R := R) hj).mapDerivedPlus ⊣ inverseImagePlus R j :=
  (extendByZeroAdjunction hj).derivedPlus.ofNatIsoRight (Functor.rightDerivedPlusIsoOfExact _)

variable [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- The stalk of an extension by zero at a point of the open subspace. -/
def extendStalkPlusIso (x : X) :
    (extendByZero (R := R) hj).mapDerivedPlus ⋙ stalkPlus R (j x) ≅ stalkPlus R x :=
  Functor.isoWhiskerLeft DerivedCategory.Plus.ι
    ((Functor.mapDerivedComp (extendByZero hj) (moduleStalk R (j x))).symm ≪≫
      NatIso.mapDerived (extendByZeroStalkIso hj x))

/-- Extension by zero respects a closed subset and its trace. -/
theorem respectsClosed_extend (C : Closeds Y) : RespectsClosed
    (extendByZero (R := R) hj).mapDerivedPlus (C.preimage j.hom.continuous) C where
  hasStalksIn {E} h y hy := by
    by_cases hy' : y ∈ Set.range j
    · obtain ⟨x, rfl⟩ := hy'
      exact (h x hy).of_iso ((extendStalkPlusIso hj x).app E)
    · exact hasStalksIn_derivedExtendByZero hj _ y hy'
  isIso {E F} φ hφ y hy := by
    by_cases hy' : y ∈ Set.range j
    · obtain ⟨x, rfl⟩ := hy'
      exact (NatIso.isIso_map_iff (extendStalkPlusIso (R := R) hj x) φ).2 (hφ x hy)
    · exact ⟨0, (hasStalksIn_derivedExtendByZero hj _ y hy').eq_of_src _ _,
        (hasStalksIn_derivedExtendByZero hj _ y hy').eq_of_src _ _⟩

end Extension

/-- The inverse image of a complex along an open embedding. -/
def openRestrictPlusIso {j : X ⟶ Y} (hj : IsOpenEmbedding j)
    (K : HomotopyCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) Y)) :
    (inverseImagePlus R j).obj (DerivedCategory.Plus.Qh.obj K) ≅
      DerivedCategory.Plus.Qh.obj ((openRestrict hj).mapHomotopyCategoryPlus.obj K) :=
  have := preservesFiniteLimits_of_natIso (hj.sheafPullbackIso (ModuleCat.{u} R))
  have := preservesFiniteColimits_of_natIso (hj.sheafPullbackIso (ModuleCat.{u} R))
  (NatIso.mapDerivedPlus (hj.sheafPullbackIso (ModuleCat.{u} R))).app _ ≪≫
    (openRestrict hj).mapDerivedPlusFactors.app K

/-- A complex is zero if small open subspaces have maps along which the direct images of its
restrictions are zero. -/
theorem isZero_of_forall_exists_opens {E : DPlus R X}
    (h : ∀ (x : X) (N : Opens X), x ∈ N → ∃ W ≤ N, x ∈ W ∧ ∃ (S : TopCat.{u})
      (g : (Opens.toTopCat X).obj W ⟶ S),
        IsZero ((directImagePlus R g).obj ((inverseImagePlus R W.inclusion').obj E))) :
    IsZero E := by
  obtain ⟨K, hK, ⟨e⟩⟩ := exists_injective_model E
  refine IsZero.of_iso ?_ e.symm
  have key (x : X) : RelAcyclicAt K.obj.as ⊥ ⊤ x := fun k V hxV c hc ↦ by
    obtain ⟨W, hWV, hxW, S, g, hg⟩ := h x V hxV
    have hj : IsOpenEmbedding W.inclusion' := W.isOpenEmbedding
    have hK' (n : ℤ) := (extendByZeroRestrictAdjunction (R := R) hj).map_injective _ (hK n)
    let J := (TopCat.Sheaf.pushforward (ModuleCat.{u} R) g).mapHomotopyCategoryPlus.obj
      ((openRestrict hj).mapHomotopyCategoryPlus.obj K)
    have hJ (n : ℤ) : Injective (J.obj.as.X n) := injective_pushforward g _ (hK' n)
    have hJ' : IsZero (DerivedCategory.Plus.Qh.obj J) := by
      have := (TopCat.Sheaf.pushforward (ModuleCat.{u} R) g).isIso_rightDerivedUnit_of_injective
        (K := (openRestrict hj).mapHomotopyCategoryPlus.obj K) hK'
      refine hg.of_iso (asIso ((TopCat.Sheaf.pushforward (ModuleCat.{u} R)
        g).rightDerivedFunctorPlusUnit.app _) ≪≫ (directImagePlus R g).mapIso ?_)
      exact (openRestrictPlusIso hj K).symm ≪≫ (inverseImagePlus R W.inclusion').mapIso e
    obtain ⟨n₀, hn₀⟩ := exists_forall_lt_isZero J
    let W' : Opens X := hj.functor.obj ((Opens.map g).obj ⊤)
    have hW' : W' ≤ V := fun _ ⟨y, _, hy⟩ ↦ hy ▸ hWV y.2
    obtain ⟨b, -, hb⟩ := isRelCoboundary_of_forall_relAcyclicAt (F := J.obj.as) (U := ⊥) (U' := ⊤)
      (fun n ↦ have := hJ n; MicrolocalSheaf.isFlasque_of_injective _) hn₀ k ⊤ le_top
      (fun y _ ↦ (relAcyclicAt_bot_iff y).2 fun k ↦ exactAt_stalk_of_isZero
        (Functor.map_isZero _ (Functor.map_isZero _ hJ')))
      (res K.obj.as (le_inf hW' le_top) c) ⟨fun j ↦ (hc.res (le_inf hW' le_top)).1 j, isRel_bot _⟩
    let b' : sec K.obj.as (k - 1) W' := b
    exact ⟨W', hW', ⟨⟨x, hxW⟩, trivial, rfl⟩, res K.obj.as inf_le_left b', isRel_bot _,
      (res_diff inf_le_left b').symm.trans ((congrArg (res K.obj.as inf_le_left) hb).trans
        (res_res inf_le_left (le_inf hW' le_top) c))⟩
  refine IsZero.of_full_of_faithful_of_isZero DerivedCategory.Plus.ι _ ?_
  refine IsZero.of_iso ((DerivedCategory.isZero_Q_obj_iff_exactAt K.obj.as).2 fun n ↦ ?_)
    ((DerivedCategory.quotientCompQhIso _).app K.obj.as)
  rw [HomologicalComplex.exactAt_iff, TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  exact fun x ↦ (HomologicalComplex.exactAt_iff _ _).1 ((relAcyclicAt_bot_iff x).1 (key x) n)

end FurtherNotions.WebsterWilliamson

import Canon.AlgebraicTopology.Quasicategory.IndCompletion
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.InfinityCat.Stable.StableIso

/-!
# Ind-categories as opposite categories of right exact functors

A presheaf of spaces `F : Cᵒᵖ ⟶ S` is left exact exactly when its opposite `C ⟶ Sᵒᵖ` is right
exact.  So, when the left exact presheaves are the Ind-objects, the Ind-category is the opposite
of the right exact functors from `C` to the opposite of the spaces, and it is stable when these
form a stable ∞-category (Lurie, *Higher algebra*, Proposition 1.1.3.6).

## Main results

* `InfinityCat.homOfVertex_ihomOpIso`: reversal on objects of functor categories.
* `InfinityCat.isStableCategory_indCategory_of_rightExactFunctors`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor

/-- A map read off a vertex, by evaluation. -/
theorem homOfVertex_eq_lift_ev {K X : SSet.{u}} (F : ((ihom K).obj X) _⦋0⦌) :
    homOfVertex F = lift (𝟙 K) (SSet.const F) ≫ (ihom.ev K).app X := by
  have e : lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ K ◁ SSet.const F =
      lift (𝟙 K) (SSet.const F) := by
    rw [lift_whiskerLeft, SSet.comp_const]
  rw [homOfVertex, SSet.yonedaEquiv_symm_zero, MonoidalClosed.uncurry_eq, ← Category.assoc, e]

/-- The reversal isomorphism sends a map to its opposite. -/
theorem homOfVertex_ihomOpIso (K X : SSet.{u}) (F : ((ihom K).obj X) _⦋0⦌) :
    homOfVertex ((ihomOpIso K X).hom.app _ (opObjEquiv.symm F)) =
      opFunctor.map (homOfVertex F) := by
  have hl : lift (𝟙 K.op) (opFunctor.map (SSet.const (X := K) F)) =
      opFunctor.map (lift (𝟙 K) (SSet.const F)) ≫
        prodComparison opFunctor K ((ihom K).obj X) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
        ← Functor.map_comp, lift_fst, opFunctor.map_id]
    · rw [lift_snd, Category.assoc, CartesianMonoidalCategory.prodComparison_snd,
        ← Functor.map_comp, lift_snd]
  have hc : SSet.const (X := K.op) ((ihomOpIso K X).hom.app _ (opObjEquiv.symm F)) =
      opFunctor.map (SSet.const (X := K) F) ≫ (ihomOpIso K X).hom := by
    rw [SSet.opFunctor_map_const, SSet.const_comp]
  rw [homOfVertex_eq_lift_ev, homOfVertex_eq_lift_ev, hc, ← lift_whiskerLeft, Category.assoc]
  erw [expComparison_ev opFunctor K X]
  rw [hl, Category.assoc, IsIso.hom_inv_id_assoc, Functor.map_comp]

/-- A full simplicial subset reversed and read through an isomorphism is the full simplicial
subset on the corresponding vertices. -/
theorem exists_op_fullSubcomplex_iso {A B : SSet.{u}} (Φ : A.op ≅ B) {P : Set (A _⦋0⦌)}
    {Q : Set (B _⦋0⦌)} (h : ∀ a, a ∈ P ↔ Φ.hom.app _ (opObjEquiv.symm a) ∈ Q) :
    ∃ e : (fullSubcomplex A P : SSet.{u}).op ≅ (fullSubcomplex B Q : SSet.{u}),
      e.hom ≫ (fullSubcomplex B Q).ι = opFunctor.map (fullSubcomplex A P).ι ≫ Φ.hom := by
  let f := opFunctor.map (fullSubcomplex A P).ι ≫ Φ.hom
  have hf : Subcomplex.range f ≤ fullSubcomplex B Q := range_le_fullSubcomplex f fun y =>
    (h _).1 ((vertex_mem_fullSubcomplex_iff _).1 (opObjEquiv y).2)
  have : IsIso (Subcomplex.lift f hf) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have e := congrArg Subtype.val hxy
      have inj : Function.Injective (Φ.hom.app n) := fun a b hab => by
        have := congrArg (Φ.inv.app n) hab
        rwa [Iso.hom_inv_id_app_apply, Iso.hom_inv_id_app_apply] at this
      exact Subtype.ext (congrArg opObjEquiv (inj e))
    · let x : A.op.obj n := Φ.inv.app n y.1
      have hx : opObjEquiv x ∈ (fullSubcomplex A P).obj n := fun v => by
        rw [h]
        have e : opObjEquiv.symm (A.map v.op (opObjEquiv x)) =
            A.op.map (SimplexCategory.rev.map v).op x := by
          rw [op_map]
          refine congrArg (fun w => opObjEquiv.symm (A.map (Quiver.Hom.op w) (opObjEquiv x))) ?_
          exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by simp))
        rw [e, NatTrans.naturality_apply]
        show B.map _ (Φ.hom.app n (Φ.inv.app n y.1)) ∈ Q
        rw [Iso.inv_hom_id_app_apply]
        exact y.2 _
      refine ⟨opObjEquiv.symm ⟨_, hx⟩, Subtype.ext ?_⟩
      show Φ.hom.app n (Φ.inv.app n y.1) = y.1
      rw [Iso.inv_hom_id_app_apply]
  exact ⟨asIso (Subcomplex.lift f hf), Subcomplex.lift_ι f hf⟩

variable {C : SSet.{u + 1}}

/-- **The Ind-category is stable when the right exact maps to the opposite of the spaces form a
stable ∞-category and the Ind-objects are the left exact presheaves.** -/
theorem isStableCategory_indCategory_of_rightExactFunctors {κ : Cardinal.{u}} {hκ : κ.IsRegular}
    (hmem : ∀ F : (presheaves.{u} C) _⦋0⦌,
      F ∈ (indCategory C κ hκ).obj (op ⦋0⦌) ↔ IsLeftExact (homOfVertex F))
    (hst : IsStableCategory
      (rightExactFunctors C.op.op kanComplexNerve.{u}.op : SSet.{u + 1})) :
    IsStableCategory (indCategory C κ hκ : SSet.{u + 1}) := by
  unfold indCategory at hmem ⊢
  rw [show ∀ (X : SSet.{u + 1}) (S : X _⦋0⦌ → Prop),
    X.fullSubcomplex S = fullSubcomplex X {v | S v} from fun _ _ => rfl] at hmem ⊢
  obtain ⟨e, -⟩ := exists_op_fullSubcomplex_iso (ihomOpIso C.op kanComplexNerve.{u})
    (Q := {G | IsRightExact (homOfVertex G)}) fun F => by
      rw [← vertex_mem_fullSubcomplex_iff, hmem]
      show IsRightExact _ ↔ IsRightExact (homOfVertex _)
      rw [homOfVertex_ihomOpIso]
  exact isStableCategory_of_iso (opFunctorCompOpFunctorIso.app _)
    (isStableCategory_op (isStableCategory_of_iso e.symm hst))

end InfinityCat

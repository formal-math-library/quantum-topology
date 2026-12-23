import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.InitialOverEdge
import Canon.Lemmas.InfinityCat.KanExtension.RestrictionOver
import Canon.Lemmas.InfinityCat.ModuleCategory.SectionEquivalence

/-!
# Maps with the same restriction

Two maps with the same restriction and the same composite to the base are equivalent over the base
if both are initial over their restriction (Lurie, *Higher topos theory*, 4.3.2.16).

## Main results

* `InfinityCat.areNaturallyEquivalentOver_of_isInitialOver`
-/

universe u

open CategoryTheory Simplicial SSet Opposite MonoidalCategory CartesianMonoidalCategory Limits
open MonoidalClosed (uncurry pre)

namespace InfinityCat

variable {C N X S : SSet.{u}} {j : C ⟶ N} {q : X ⟶ S}

/-- **Maps that are initial over the same restriction are equivalent** over the base. -/
theorem areNaturallyEquivalentOver_of_isInitialOver [Quasicategory X] [InnerFibration q]
    {a a' : N ⟶ X} (hj : j ≫ a = j ≫ a') (hq : a ≫ q = a' ≫ q)
    (ha : IsInitialOver (restrictOver j q) (homVertexEquiv N X a))
    (ha' : IsInitialOver (restrictOver j q) (homVertexEquiv N X a')) :
    AreNaturallyEquivalentOver q a a' := by
  have hs : ∀ a : N ⟶ X, ((ihom N).map q).app _ (homVertexEquiv N X a) =
      homVertexEquiv N S (a ≫ q) := fun a => (homVertexEquiv N S).symm.injective (by
    rw [homVertexEquiv_symm_map_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply])
  have he : (restrictOver j q).app _ (homVertexEquiv N X a) =
      (restrictOver j q).app _ (homVertexEquiv N X a') := by
    refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_) <;>
      refine SSet.yonedaEquiv.injective ?_
    · rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
        restrictOver, pullback.lift_fst, HigherCat.pre_app_homVertexEquiv,
        HigherCat.pre_app_homVertexEquiv, hj]
    · rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
        restrictOver, pullback.lift_snd, hs, hs, hq]
  obtain ⟨b, hb, ⟨I⟩⟩ : ∃ b : Edge ((restrictOver j q).app _ (homVertexEquiv N X a))
      ((restrictOver j q).app _ (homVertexEquiv N X a')),
        b.edge = (Edge.id ((restrictOver j q).app _ (homVertexEquiv N X a))).edge ∧
          Nonempty b.InvStruct := by
    rw [← he]
    exact ⟨Edge.id _, rfl, ⟨Edge.InvStruct.invStructId _⟩⟩
  obtain ⟨E, hE, ⟨J⟩⟩ := ha.exists_invertible_lift ha' b I
  refine areNaturallyEquivalentOver_of_transformation (uncurry (SSet.yonedaEquiv.symm E.edge))
    ?_ ?_ ?_ (isInvertibleTransformation_uncurry ⟨J.ofEq rfl⟩)
  · refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _).symm.trans ?_
    rw [yonedaEquiv_symm_app_zero, E.src_eq, Equiv.symm_apply_apply]
  · refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _).symm.trans ?_
    rw [yonedaEquiv_symm_app_one, E.tgt_eq, Equiv.symm_apply_apply]
  · have hE' : SSet.yonedaEquiv.symm E.edge ≫ (ihom N).map q =
        SSet.const (homVertexEquiv N S (a ≫ q)) := by
      refine SSet.yonedaEquiv.injective ?_
      rw [← pullback.lift_snd ((pre j).app X) ((ihom N).map q) ((pre j).naturality q).symm,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, NatTrans.comp_app_apply]
      refine (congrArg _ (hE.trans hb)).trans ?_
      rw [← Edge.map_edge, Edge.map_id, ← NatTrans.comp_app_apply, restrictOver, pullback.lift_snd,
        hs]
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => ((ihom N).obj S).map φ.op _) (Subsingleton.elim _ _)
    have hc : ∀ w : ((ihom N).obj S) _⦋0⦌,
        uncurry (SSet.const w : Δ[1] ⟶ _) = fst _ _ ≫ (homVertexEquiv N S).symm w := fun w => by
      rw [MonoidalClosed.uncurry_eq, homVertexEquiv_symm_eq_lift_ev, ← Category.assoc (fst N Δ[1])]
      refine congrArg (· ≫ (ihom.ev N).app S) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
        simp
    rw [← MonoidalClosed.uncurry_natural_right, hE', hc, Equiv.symm_apply_apply]

end InfinityCat

import Canon.Lemmas.InfinityCat.CatTransfer.WeakEquivalence
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CentreSection
import Canon.Lemmas.FieldTheoryResults.DefectTriple.UncurriedEquivalence

/-!
# Two centres of one algebra

Two centres of an algebra are final objects of one ∞-category of actions, so an invertible arrow
joins them, and their underlying functors of two variables are naturally equivalent over the
pointed finite sets.

## Main result

* `FurtherTheory.SetCentres.areNaturallyEquivalentOver_of_centres`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat FactorizationHomology ChainFactorization
  MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FurtherTheory.SetCentres

/-- An invertible edge in a part of the maps to `V` over one map to the base gives a natural
equivalence over the base of the maps at its ends. -/
theorem areNaturallyEquivalentOver_of_isInvertibleEdge {A X V S : SSet.{u}} {q : V ⟶ S}
    [InnerFibration q] (m : A ⟶ (ihom X).obj V) (c : ((ihom X).obj S) _⦋0⦌)
    (hm : m ≫ (ihom X).map q = SSet.const c) {a b : A _⦋0⦌} {e : Edge a b}
    (he : IsInvertibleEdge e) :
    AreNaturallyEquivalentOver q ((homVertexEquiv X V).symm (m.app _ a))
      ((homVertexEquiv X V).symm (m.app _ b)) := by
  obtain ⟨h₀, h₁⟩ := CatTransfer.homVertexEquiv_symm_ends (e.map m)
  refine areNaturallyEquivalentOver_of_transformation _ h₀ h₁ ?_ fun k => ?_
  · have he' : yonedaEquiv.symm (e.map m).edge = yonedaEquiv.symm e.edge ≫ m :=
      (yonedaEquiv_symm_comp _ _).symm
    rw [he', ← MonoidalClosed.uncurry_natural_right, Category.assoc, hm, comp_const,
      ← homVertexEquiv_symm_map_app, homVertexEquiv_symm_eq_lift_ev, MonoidalClosed.uncurry_eq,
      comp_lift_assoc, comp_const, Category.comp_id]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    have h : ((ihom X).map q).app _ (m.app _ a) = c :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hm _) a).trans (by simp [SSet.const])
    rw [whiskerLeft_snd, lift_snd, comp_const, h]
  · refine isInvertibleEdge_of_edge_eq (f := ((e.map m).map (lift (SSet.const k) (𝟙 _) ≫
      (ihom.ev X).app V))) ?_ ((he.map m).map _)
    rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]
    change ((ihom.ev X).app V).app (op ⦋1⦌) (_, _) = ((ihom.ev X).app V).app (op ⦋1⦌) (_, _)
    refine congrArg (((ihom.ev X).app V).app _) (Prod.ext ?_ ?_)
    · rfl
    · exact (SSet.yonedaEquiv.apply_symm_apply _).symm

/-- Two centres of an algebra are naturally equivalent over the pointed finite sets. -/
theorem areNaturallyEquivalentOver_of_centres {E V : SSet.{u}} (p : E ⟶ NFin.{u})
    (q : V ⟶ NFin.{u}) [InnerFibration q] {B : (FunTensor p q : SSet.{u}) _⦋0⦌}
    {F F' : (algebraActions p q B : SSet.{u}) _⦋0⦌} (h : IsCentre p q B F)
    (h' : IsCentre p q B F') :
    AreNaturallyEquivalentOver q ((homVertexEquiv _ V).symm F.1)
      ((homVertexEquiv _ V).symm F'.1) := by
  have := FieldTheoryResults.DefectTriple.quasicategory_algebraActions p q B
  have hF := (isStronglyFinal_iff_isHomTerminal F).2 h
  have hF' := (isStronglyFinal_iff_isHomTerminal F').2 h'
  obtain ⟨e⟩ := hF'.nonempty_edge F
  exact areNaturallyEquivalentOver_of_isInvertibleEdge (algebraActions p q B).ι
    (homVertexEquiv _ NFin.{u} (smashProj moduleEnvelope p))
    ((congrArg (Subcomplex.homOfLE (inf_le_left.trans inf_le_left : algebraActions p q B ≤ _) ≫ ·)
      (fibre_ι_comp _ _)).trans (comp_const _ _)) (hF.isInvertibleEdge hF' e)

end FurtherTheory.SetCentres

end

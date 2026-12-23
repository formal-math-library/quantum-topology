import Canon.FactorizationHomology.Models.Member
import Canon.Lemmas.FurtherTheory.GluedHomology.FamilyIso
import Canon.Published2.OperadicNerve.Inert

/-!
# Picking one member of a family of manifolds

The proofs describe a morphism of finite families of manifolds by a pointed map of their disjoint
unions, the official families by embeddings of the members. The functor `MfldOp.Fam.ofGoodCover`
passes from the first to the second description and is an isomorphism on the spaces of morphisms.
It sends the morphism that picks one member to the official inert morphism that picks this member.
-/

universe u

open CategoryTheory InfinityCat FurtherTheory.GluedHomology
open FurtherTheory.GluedHomology.MfldOp.Fam (ofGoodCoverObj)
open FactorizationHomology (IsFinitaryManifold)
open FactorizationHomology.MfldOp.Fam (memberHom memberPt memberPt_self memberPt_of_ne singleObj)

namespace Published2.Links.FactorizationHomology

variable {n : ℕ} {P : ManifoldClass.{u} n}
  (h : ∀ (M : Type u) [TopologicalSpace M], IsFinitaryManifold n M → P.Mem M)

/-- **Picking one member of a family is inert.** The morphism of the proofs from a finite family of
manifolds with a finite good cover to one of its members is, in every class of manifolds that
contains them, the official inert morphism that picks this member. -/
theorem ofGoodCover_map_memberHom (x : _root_.FactorizationHomology.MfldOp.Fam.{u} n)
    (j : Fin x.1) :
    (MfldOp.Fam.ofGoodCover h).map (memberHom x j) = OperadicNerve.inert (ofGoodCoverObj h x)
      ⟨fun _ : Fin 1 => j, Function.injective_of_subsingleton _⟩ := by
  obtain ⟨F, hF⟩ : ∃ F : ofGoodCoverObj h x ⟶ ofGoodCoverObj h (singleObj (x.2 j)),
      F = OperadicNerve.inert (ofGoodCoverObj h x)
        ⟨fun _ : Fin 1 => j, Function.injective_of_subsingleton _⟩ := ⟨_, rfl⟩
  have hj : F.1 j = Sum.inr ⟨0, 𝟙 ((ofGoodCoverObj h x).2 j)⟩ := by
    have key : ∀ k : Fin 1, (Sum.inr ⟨k, 𝟙 ((ofGoodCoverObj h x).2 j)⟩ :
        MfldOp.Fam.Component h x (singleObj (x.2 j)) j) = Sum.inr ⟨0, 𝟙 _⟩ := fun k => by
      rw [Subsingleton.elim k 0]
    exact (congrFun (congrArg Subtype.val hF) j).trans ((dif_pos ⟨0, rfl⟩).trans (key _))
  have hi : ∀ i, i ≠ j → F.1 i = Sum.inl PUnit.unit := fun i hi =>
    (congrFun (congrArg Subtype.val hF) i).trans (dif_neg fun ⟨_, e⟩ => hi e.symm)
  refine Eq.trans (MfldOp.Fam.glue_injective ((MfldOp.Fam.glue_membersEquiv _).trans
    (Subtype.ext (Prod.ext (funext fun i => ?_) (ContinuousMap.ext ?_))))) hF
  · change (if i = j then some 0 else none) = MfldOp.Fam.Component.index (F.1 i)
    by_cases hij : i = j
    · rw [hij, hj, if_pos rfl]
      rfl
    · rw [hi i hij, if_neg hij]
      rfl
  · rintro (⟨i, p⟩ | _)
    · change memberPt x j i p = MfldOp.Fam.Component.map (F.1 i) p
      by_cases hij : i = j
      · subst hij
        rw [hj, memberPt_self]
        rfl
      · rw [hi i hij, memberPt_of_ne x hij]
        rfl
    · rfl

end Published2.Links.FactorizationHomology

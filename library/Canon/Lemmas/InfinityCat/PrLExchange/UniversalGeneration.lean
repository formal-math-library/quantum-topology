/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.EdgeColimit
import Canon.Lemmas.InfinityCat.PrLExchange.FoldUniversal
import Canon.Lemmas.InfinityCat.PrLExchange.GeneratedSquares
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.CopowerDetection

/-!
# The values of a universal functor generate

The part of the target of a universal functor that its values generate under small colimits has the
universal property too, so it is everything.  For instance the objects of the form `x ⊗ y` generate
a tensor product.

## Main results

* `InfinityCat.IsUniversalFor.generatesSmall`
* `InfinityCat.PrLTensor.generatesSmall_of_fold`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

/-- The full part on a set of objects. -/
abbrev fullPart (T : SSet.QCat.{u}) (Q : Set (T.obj _⦋0⦌)) : SSet.QCat.{u} :=
  ⟨(fullSubcomplex T.obj Q : SSet.{u}), have := T.property; quasicategory_fullSubcomplex Q⟩

/-- **The values of a universal functor generate** its target under small colimits. -/
theorem IsUniversalFor.generatesSmall {W T : SSet.QCat.{u}} (hT : HasSmall.{w} T)
    {M : ∀ E : SSet.QCat.{u}, (W ⟶ E) → Prop} {P : W ⟶ T} (hP : IsUniversalFor.{w} M P)
    (hM : ∀ (Q : Set (T.obj _⦋0⦌)) (hQ : ∀ k, P.hom.app _ k ∈ Q),
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (h : K ⊗ Δ[1] ⟶ T.obj) (x : T.obj _⦋0⦌),
        IsColimitCocone h x → (∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ Q) → x ∈ Q) →
      M (fullPart T Q) (ObjectProperty.homMk (Subcomplex.lift P.hom
        (range_le_fullSubcomplex P.hom hQ)))) :
    GeneratesSmall.{w} T.obj (Set.range (P.hom.app (op ⦋0⦌))) := by
  intro Q hPQ hcl t
  have := T.property
  have hQ (k) : P.hom.app _ k ∈ Q := hPQ ⟨k, rfl⟩
  let ι : fullPart T Q ⟶ T := ObjectProperty.homMk (fullSubcomplex T.obj Q).ι
  obtain ⟨φ, hφ, ⟨i⟩⟩ := hP.exists_extension (E := fullPart T Q) (fun K hK =>
    hasColimitsOfShape_fullSubcomplex (hT K hK) (hcl K hK)) (hM Q hQ hcl)
  have hφι : SSet.PreservesSmallColimits.{w} (φ ≫ ι).hom :=
    (preservesSmallColimits_fullSubcomplex_lift_iff hT _ hcl φ.hom).1 hφ
  have hid : SSet.PreservesSmallColimits.{w} (𝟙 T : T ⟶ T).hom :=
    PresentableObj.preservesSmallColimits_id _
  let j : P ≫ φ ≫ ι ≅ P ≫ 𝟙 T :=
    (Bicategory.associator P φ ι).symm ≪≫ Bicategory.whiskerRightIso i ι ≪≫
      eqToIso (ObjectProperty.hom_ext _ (Subcomplex.lift_ι P.hom
        (range_le_fullSubcomplex P.hom hQ))) ≪≫ (Bicategory.rightUnitor P).symm
  obtain ⟨a, ha⟩ := (hP.bijective hT hφι hid).2 j.hom
  obtain ⟨b, hb⟩ := (hP.bijective hT hid hφι).2 j.inv
  have hab : a ≫ b = 𝟙 _ := (hP.bijective hT hφι hφι).1
    ((Bicategory.whiskerLeft_comp P a b).trans ((congrArg₂ (· ≫ ·) ha hb).trans
      (j.hom_inv_id.trans (Bicategory.whiskerLeft_id P _).symm)))
  have hba : b ≫ a = 𝟙 _ := (hP.bijective hT hid hid).1
    ((Bicategory.whiskerLeft_comp P b a).trans ((congrArg₂ (· ≫ ·) hb ha).trans
      (j.inv_hom_id.trans (Bicategory.whiskerLeft_id P _).symm)))
  have hi := @TwoCells.isIso_app _ _ _ _ a ⟨b, hab, hba⟩ t
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (TwoCells.app a t)
  have hei : InfinityCat.IsInvertibleEdge e := (isInvertibleEdge_iff_isIso_class e).2 (he ▸ hi)
  -- a set of objects that is closed under small colimits is closed under invertible edges
  obtain ⟨c, hc₀, hc⟩ := (isColimitCocone_const_stdSimplex_zero _).exists_of_invertible_edge e hei
  refine hcl Δ[0] (fun n => ?_) c t hc fun k => ?_
  · obtain ⟨⟨m⟩⟩ := n
    exact Countable.toSmall _
  · rw [hc₀, comp_const, SSet.const_app_vertex]
    exact (vertex_mem_fullSubcomplex_iff _).1 (φ.hom.app _ t).2

/-- **Tensor products are generated** by the tensor products of objects. -/
theorem PrLTensor.generatesSmall_of_fold {x y : PrLTensor.{w, w + 1} _⦋0⦌} (e : Edge x y)
    (he : IsCoCartesianEdge proj.{w, w + 1} e.edge) {n : ℕ}
    (hp : proj.{w, w + 1}.app (op ⦋1⦌) e.edge = (NFin.fold.{w + 2} n).edge)
    (hT : HasSmall.{w} (CatInfty.obj (toCatInfty.app _ y))) :
    GeneratesSmall.{w} (CatInfty.obj (toCatInfty.app _ y)).obj
      (Set.range ((CatInfty.functor (e.map toCatInfty)).hom.app (op ⦋0⦌))) := by
  have := (CatInfty.obj (toCatInfty.app _ y)).property
  refine (isUniversalFor_of_fold e he hp).generatesSmall hT fun Q hQ hcl i v => ?_
  refine (preservesSmallColimits_fullSubcomplex_lift_iff hT _ hcl _).2 ?_
  exact (congrArg SSet.PreservesSmallColimits.{w} ((Category.assoc _ _ _).trans (congrArg
    (piSSetInsert i v ≫ ·) (Subcomplex.lift_ι (CatInfty.functor (e.map toCatInfty)).hom
      (range_le_fullSubcomplex _ hQ))))).mpr (preservesColimitsSeparately_of_fold e hp i v)

end InfinityCat

end

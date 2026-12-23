import Canon.Bridge.Proofs.InfinityCat.PrLimits.LimitsL
import Canon.Lemmas.ComplementaryLemmas.Spectral.CoproductPowersNerve
import Canon.Lemmas.HigherCat.Proofs.RowColimits
import Canon.Lemmas.InfinityCat.CatTransfer.DescendedFamily
import Canon.Lemmas.InfinityCat.EdgeSubcomplexEquivalence
import Canon.Lemmas.InfinityCat.FamilyColimitPrL.Proofs.Subcategory
import Canon.Lemmas.InfinityCat.LocalObjects.ColimitComparison
import Canon.Lemmas.InfinityCat.PrLExchange.Proofs.AssociatedDescent
import Canon.Lemmas.InfinityCat.PrLExchange.Proofs.ComparisonDescent
import Canon.Lemmas.InfinityCat.PrLExchange.Proofs.DescendsFromLimits
import Canon.Lemmas.InfinityCat.PrLExchange.Proofs.EquivalentFamilies
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.UliftTensorColimits

/-!
# Limits of presentable infinity-categories are coCartesian sections

A cone of presentable infinity-categories and cocontinuous functors is a limit cone exactly when the
coCartesian sections of the family it gives on the cone are those over the base.

See more: Lurie, *Higher topos theory*, Corollary 3.3.3.2 and Proposition 5.5.3.13.

## Main results

* `InfinityCat.isColimitCocone_op_iff_descends`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.MarkedPair (Descends)
open InfinityCat.BarRealization

noncomputable section

namespace InfinityCat

/-- A morphism of presentable infinity-categories whose functor is an equivalence is invertible. -/
theorem PrL.isInvertibleEdge_of_isEquivalence_functor {x y : PrL.{w, u} _⦋0⦌} (e : Edge x y)
    (h : IsEquivalence (CatInfty.functor (e.map PrL.inclusion)).hom) : IsInvertibleEdge e := by
  have : Quasicategory CatInfty.{u} := quasicategory_catInfty
  obtain ⟨i, hi⟩ := exists_iso_prL.{w, u}
  have he : IsInvertibleEdge (e.map i.hom) := by
    refine isInvertibleEdge_edgeSubcomplex _ (isInvertibleEdge_of_edge_eq
      (f := e.map PrL.inclusion)
      (congrArg (fun φ : PrL.{w, u} ⟶ CatInfty.{u} => φ.app _ e.edge) hi).symm
      (isInvertibleEdge_catInfty_of_isEquivalence _ h)) fun g hg => ?_
    have hF := CatTransfer.isEquivalence_functor hg
    have := hF.1
    have := hF.2.1
    exact (edge_mem_cocontinuousEdges g).2 ⟨(mem_edgeSubcomplex_cocontinuousEdges_iff.1
      (i.hom.app _ y).2), (mem_edgeSubcomplex_cocontinuousEdges_iff.1 (i.hom.app _ x).2),
        hF.preservesSmallColimits⟩
  exact isInvertibleEdge_of_edge_eq (f := (e.map i.hom).map i.inv)
    (congrArg (fun φ : PrL.{w, u} ⟶ PrL.{w, u} => φ.app _ e.edge) i.hom_inv_id) (he.map i.inv)

/-- An edge is invertible if it is so in a larger universe. -/
theorem isInvertibleEdge_of_edgeUp {X : SSet.{u}} {x y : X _⦋0⦌} {f : Edge x y}
    (h : IsInvertibleEdge (Ulift.edgeUp.{w} f)) : IsInvertibleEdge f := by
  obtain ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩ := h
  exact ⟨Edge.mk g.edge.down (congrArg ULift.down g.src_eq :) (congrArg ULift.down g.tgt_eq :),
    Edge.mk l.edge.down (congrArg ULift.down l.src_eq :) (congrArg ULift.down l.tgt_eq :),
    ⟨Edge.CompStruct.mk σ.simplex.down (congrArg ULift.down σ.d₂ :)
      (congrArg ULift.down σ.d₀ :) (congrArg ULift.down σ.d₁ :)⟩,
    ⟨Edge.CompStruct.mk τ.simplex.down (congrArg ULift.down τ.d₂ :)
      (congrArg ULift.down τ.d₀ :) (congrArg ULift.down τ.d₁ :)⟩⟩

/-- The cone point, as a vertex of the opposite of the cone, is left anodyne. -/
theorem leftAnodyne_const_coneTop (K : SSet.{u}) :
    leftAnodyne (SSet.const (opObjEquiv.symm (coneTop K)) : Δ[0] ⟶ (cone K).op) := by
  have e : conePoint K = SSet.const (coneTop K) :=
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_const _).trans
      (congrArg ((conePoint K).app _) (point_obj_eq _ _))).symm
  have i : Arrow.mk (opFunctor.map (conePoint K)) ≅
      Arrow.mk (SSet.const (opObjEquiv.symm (coneTop K)) : Δ[0] ⟶ (cone K).op) := by
    refine Arrow.isoMk (stdSimplex.opIso ⦋0⦌) (Iso.refl _) ?_
    refine (comp_const _ _).trans ?_
    rw [e]
    exact (opFunctor_map_const _).symm.trans (Category.comp_id _).symm
  exact (leftAnodyne.arrow_mk_iso_iff i).1 (leftAnodyne_op_conePoint K)

variable {K Q X : SSet.{w + 1}} [Quasicategory Q]
  {E : SSet.uliftFunctor.{w + 2, w + 1}.obj Q ⟶ PrL.{w, w + 1}} (hE : IsEquivalence E)
include hE

/-- A model of presentable infinity-categories has small limits. -/
theorem hasColimitsOfShape_op_of_prL (hK : ∀ n, Small.{w} (K.obj n)) :
    HasColimitsOfShape K Q.op := by
  have : Quasicategory PrL.{w, w + 1} := quasicategory_prL
  have hL : HasSmallLimits.{w} PrL.{w, w + 1} := fun L hL p =>
    (nonempty_diagramLimit_prL L hL p).elim fun c => ⟨_, c.2⟩
  have key : HasColimitsOfShape (SSet.uliftFunctor.{w + 2}.obj K) PrL.{w, w + 1}.op :=
    hL.hasColimitsOfShape_op fun n => (Ulift.small_obj_iff K n).2 (hK n)
  have hF : IsEquivalence ((uliftOpIso.{w + 2} Q).inv ≫ opFunctor.map E) :=
    have : Quasicategory Q.op := SSet.JoyalHorn.quasicategory_op
    have := (Ulift.quasicategory_iff.{w + 2} Q.op).2 inferInstance
    have := hE.op.1
    (isEquivalence_of_isIso _).comp hE.op
  exact hasColimitsOfShape_of_ulift.{w + 2} (C := Q.op) (key.of_isEquivalence hF)

omit [Quasicategory Q] in
/-- Limit cones in a model of presentable infinity-categories are limit cones of
infinity-categories. -/
theorem IsColimitCocone.toCatInfty (hK : ∀ n, Small.{w} (K.obj n)) {c : K ⊗ Δ[1] ⟶ Q.op}
    {x : Q.op _⦋0⦌} (h : IsColimitCocone c x) :
    IsColimitCocone (uliftCylinder.{w + 2} c ≫ (uliftOpIso.{w + 2} Q).inv ≫
        opFunctor.map (E ≫ PrL.inclusion))
      (((uliftOpIso.{w + 2} Q).inv ≫ opFunctor.map (E ≫ PrL.inclusion)).app _ (ULift.up x)) := by
  have : Quasicategory PrL.{w, w + 1} := quasicategory_prL
  have : Quasicategory CatInfty.{w + 1} := quasicategory_catInfty
  have h₁ := ComplementaryLemmas.isColimitCocone_comp_of_isIso (uliftOpIso.{w + 2} Q).inv
    ((isColimitCocone_ulift_iff.{w + 2} c x).2 h)
  have h₂ := (hE.op.isColimitCocone_comp_iff h₁.1).2 h₁
  exact preservesSmallLimits_iff_op.1 preservesSmallLimits_prL_inclusion.{w}
    (SSet.uliftFunctor.{w + 2}.obj K) (fun n => (Ulift.small_obj_iff K n).2 (hK n)) _ _ h₂

/-- **Limits of presentable infinity-categories are coCartesian sections**, for the elements. -/
theorem isColimitCocone_op_iff_descends_catElements (hK : ∀ n, Small.{w} (K.obj n))
    {c : K ⊗ Δ[1] ⟶ Q.op} {x : Q.op _⦋0⦌} (hx : ι₁ ≫ c = SSet.const x) :
    IsColimitCocone c x ↔ Descends (catElements.proj (E ≫ PrL.inclusion)) (limitDiagram c x hx)
      (opFunctor.map (coneBase K)) := by
  refine ⟨fun h => (h.toCatInfty hE hK).descends_catElements hx, fun h => ?_⟩
  have : Quasicategory Q.op := SSet.JoyalHorn.quasicategory_op
  let χ := E ≫ PrL.inclusion
  have hχ := isCoCartesianFibration_catElementsProj χ
  obtain ⟨c₀, x₀, hp, h₀⟩ := hasColimitsOfShape_op_of_prL hE hK (ι₀ ≫ c)
  obtain ⟨P, v, hP₀, hP₁, hPb, hPv, hinv⟩ := exists_comparison h₀ h₀.1 hx hp.symm
  have hd₀ := (h₀.toCatInfty hE hK).descends_catElements h₀.1
  let G : (cone K).op ⊗ Δ[1] ⟶ Q :=
    opCylinder (cone K) ≫ opFunctor.map P ≫ opFunctorCompOpFunctorIso.hom.app Q
  have hG₀ : ι₀ ≫ G = limitDiagram c x hx := by
    rw [reassoc_of% ι₀_opCylinder, ← Functor.map_comp_assoc, hP₁]
    rfl
  have hG₁ : ι₁ ≫ G = limitDiagram c₀ x₀ h₀.1 := by
    rw [reassoc_of% ι₁_opCylinder, ← Functor.map_comp_assoc, hP₀]
    rfl
  have hGb : opFunctor.map (coneBase K) ▷ Δ[1] ≫ G = fst _ _ ≫ opFunctor.map (ι₀ ≫ c₀) ≫
      opFunctorCompOpFunctorIso.hom.app Q := by
    rw [← Category.assoc, whiskerRight_opCylinder, Category.assoc, ← Functor.map_comp_assoc, hPb]
    rfl
  let t : (cone K).op _⦋0⦌ := opObjEquiv.symm (coneTop K)
  have hd (i : Fin 2) := MarkedPair.descends_component hχ hGb (hG₀.symm ▸ h) (hG₁.symm ▸ hd₀)
    (leftAnodyne_const_coneTop K) i
  let f := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ G))
  have hf : SSet.yonedaEquiv.symm f.edge = lift (SSet.const t) (𝟙 Δ[1]) ≫ G :=
    Equiv.symm_apply_apply _ _
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hχ f
  have hFe := MarkedPair.isEquivalence_of_descends_ends hχ f hF
    (by rw [hf]; exact hd 0) (by rw [hf]; exact hd 1)
  have hfi : IsInvertibleEdge f := isInvertibleEdge_of_edgeUp.{w + 2}
    (hE.isInvertibleEdge_of_map _ (PrL.isInvertibleEdge_of_isEquivalence_functor _
      (isEquivalence_functor_of_associated χ f hF hFe)))
  refine hinv ((isInvertibleEdge_iff_edge v).1 (isInvertibleEdge_of_edge_eq ?_ hfi.opEdge))
  refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv hPv).trans (Equiv.apply_symm_apply _ _))
  refine congrArg (P.app _) (Prod.ext ?_ ?_)
  · exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (cone K).map φ.op (coneTop K)) (Subsingleton.elim _ _)
  · exact asOrderHom_injective fun i => Fin.rev_rev i

/-- **Limits in `Pr^L` are coCartesian sections.** -/
theorem isColimitCocone_op_iff_descends {q : X ⟶ Q} {e : catElements (E ≫ PrL.inclusion) ⟶ X}
    (he : IsClassifyingEquivalence (E ≫ PrL.inclusion) q e) (hK : ∀ n, Small.{w} (K.obj n))
    {c : K ⊗ Δ[1] ⟶ Q.op} {x : Q.op _⦋0⦌} (hx : ι₁ ≫ c = SSet.const x) :
    IsColimitCocone c x ↔ Descends q (limitDiagram c x hx) (opFunctor.map (coneBase K)) :=
  (isColimitCocone_op_iff_descends_catElements hE hK hx).trans
    (MarkedPair.descends_iff_of_isEquivalenceOver (isCoCartesianFibration_catElementsProj _) he.1
      he.2 _)

end InfinityCat

end

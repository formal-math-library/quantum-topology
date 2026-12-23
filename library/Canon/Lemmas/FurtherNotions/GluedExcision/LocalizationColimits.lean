import Canon.Lemmas.InfinityCat.ColimitAdjunction
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.EdgeColimit
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.RestrictionWhisker
import Canon.Lemmas.InfinityCat.SolutionSet.UnderObjectsEdge
import Canon.Lemmas.InfinityCat.UniversalArrowFullyFaithful
import Canon.Lemmas.InfinityCat.UniversalArrowIso
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism
import Canon.Lemmas.LanglandsSpectral.SL.FullInclusionUniversal
import Canon.Lemmas.FurtherNotions.GluedExcision.ChainLift

/-!
# Colimits along a localization

Restriction along a localization `g : K ⟶ L` is fully faithful, so it keeps and reflects the
universal arrows from a diagram to the constant diagrams: a cocone under a diagram on `L` is a
colimit cocone if and only if its restriction to `K` is one.

## Main results

* `FurtherNotions.GluedExcision.isFullyFaithful_pre`
* `FurtherNotions.GluedExcision.isColimitCocone_whiskerRight_iff_of_isLocalizationAt`
* `FurtherNotions.GluedExcision.isColimitCocone_const_of_isContractible`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat CobordismGeneral.Localisation
open TwoCells (funSimplex)

namespace FurtherNotions.GluedExcision

variable {K L E : SSet.{u}} [Quasicategory E]

/-- Restriction along a localization is fully faithful. -/
theorem isFullyFaithful_pre [Quasicategory L] {S : K _⦋1⦌ → Prop} {g : K ⟶ L}
    (hg : IsLocalizationAt S g) : InfinityCat.IsFullyFaithful ((MonoidalClosed.pre g).app E) := by
  obtain ⟨P, hP, hP'⟩ := exists_isEquivalence_restriction (E := E) hg
  rw [← hP]
  exact isFullyFaithful_comp_of_quasicategory hP'.isFullyFaithful_mapSpace
    (isFullyFaithful_fullSubcomplex_ι _)

/-- A cocone is a colimit cocone if it is a universal arrow from its diagram to the constant
diagrams. -/
theorem isColimitCocone_of_isUniversalArrow {c : K ⊗ Δ[1] ⟶ E} {x : E _⦋0⦌}
    (hx : ι₁ ≫ c = SSet.const x)
    {e : Edge (MapEdge.mapVertex (ι₀ ≫ c)) ((constFunctor K E).app _ x)}
    (he : e.edge = funSimplex c) (hu : IsUniversalArrow (constFunctor K E) e) :
    IsColimitCocone c x :=
  isColimitCocone_of_isUniversalArrow_constFunctor hx ((SSet.yonedaEquiv.symm_apply_eq).2
    (he.trans (TwoCells.funSimplex_eq_yonedaEquiv_curry c))) hu

/-- A colimit cocone is a universal arrow from its diagram to the constant diagrams. -/
theorem isUniversalArrow_of_isColimitCocone {c : K ⊗ Δ[1] ⟶ E} {x : E _⦋0⦌}
    (hc : IsColimitCocone c x)
    {e : Edge (MapEdge.mapVertex (ι₀ ≫ c)) ((constFunctor K E).app _ x)}
    (he : e.edge = funSimplex c) : IsUniversalArrow (constFunctor K E) e := by
  obtain ⟨hx, hs⟩ := id hc
  obtain ⟨i, hi⟩ := exists_iso_altSlice_underObjects (E := ⟨E, ‹_›⟩) (ι₀ ≫ c)
  obtain ⟨d, e₀, h₀⟩ := underObjects.exists_ofEdge_eq (i.hom.app _ (altSlice.coconeVertex c x hx))
  obtain rfl : x = d := by
    rw [← underObjects.base_ofEdge e₀, h₀]
    exact (SSet.yonedaEquiv_const x).symm.trans (congrArg (fun φ : altSlice (ι₀ ≫ c) ⟶ E =>
      φ.app _ (altSlice.coconeVertex c x hx)) hi).symm
  have hu : IsUniversalArrow (constFunctor K E) e₀ :=
    underObjects.isUniversalArrow_of_isStronglyInitial
      (h₀ ▸ (isStronglyInitial_app_iff_of_isIso i.hom _).2 hs)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : K ⊗ Δ[1] ⟶ E, funSimplex c₀ = e₀.edge := TwoCells.exists_funSimplex_eq _
  have hp : ι₀ ≫ c₀ = ι₀ ≫ c := MapEdge.mapVertex_injective <|
    (MapEdge.mapEdge c₀ rfl rfl).src_eq.symm.trans ((congrArg _ hc₀).trans e₀.src_eq)
  have hx₀ : ι₁ ≫ c₀ = SSet.const x := MapEdge.mapVertex_injective <|
    (MapEdge.mapEdge c₀ rfl rfl).tgt_eq.symm.trans ((congrArg _ hc₀).trans
      (e₀.tgt_eq.trans (constFunctor_app x)))
  let e₁ : Edge (MapEdge.mapVertex (ι₀ ≫ c₀)) ((constFunctor K E).app _ x) :=
    Edge.mk e₀.edge (e₀.src_eq.trans (congrArg MapEdge.mapVertex hp.symm)) e₀.tgt_eq
  have hcol : IsColimitCocone c₀ x := isColimitCocone_of_isUniversalArrow hx₀ (e := e₁) hc₀.symm
    (hu.of_endpoints_eq (congrArg MapEdge.mapVertex hp.symm) rfl _ rfl)
  obtain ⟨u, hu'⟩ := hcol.exists_cls_comp_constCls_eq hp hx₀ (MapEdge.cls c rfl hx)
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hu'
  have s : Edge.CompStruct e₀ (u.map (constFunctor K E)) e := Edge.CompStruct.mk (funSimplex σ)
    ((TwoCells.δ_funSimplex 2 σ).trans ((congrArg _ h₂).trans hc₀))
    ((TwoCells.δ_funSimplex 0 σ).trans ((congrArg _ h₀).trans
      (constFunctor_app_edge K u.edge).symm))
    ((TwoCells.δ_funSimplex 1 σ).trans ((congrArg _ h₁).trans he.symm))
  obtain ⟨v, hv⟩ := altSlice.exists_edge_of_cls_comp_constCls_eq hp hx₀ rfl hx u hu'
  have hi := (((isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ hp hx₀).1
    hcol).isInvertibleEdge hs v).map (altSlice.forget (ι₀ ≫ c))
  have hiso : IsIso (Truncated.HomotopyCategory.homMk u.toTruncated) :=
    (isInvertibleEdge_iff_isIso_class u).1
      (isInvertibleEdge_of_edge_eq (f := v.map (altSlice.forget _)) hv hi)
  exact hu.of_homMk_eq u ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩)

/-- Universality depends only on the functor and on the edge. -/
theorem isUniversalArrow_congr {C D : SSet.{u}} {G G' : D ⟶ C} (hG : G = G') {x x' : C _⦋0⦌}
    {y : D _⦋0⦌} {e : Edge x (G.app _ y)} {e' : Edge x' (G'.app _ y)} (he : e.edge = e'.edge) :
    IsUniversalArrow G e ↔ IsUniversalArrow G' e' := by
  subst hG
  obtain rfl : x = x' := by rw [← e.src_eq, he, e'.src_eq]
  rw [Edge.ext he]

/-- **Colimits along a localization**: a cocone is a colimit cocone if and only if its restriction
along a localization of its shape is one. -/
theorem isColimitCocone_whiskerRight_iff_of_isLocalizationAt [Quasicategory L] {S : K _⦋1⦌ → Prop}
    {g : K ⟶ L} (hg : IsLocalizationAt S g) {c : L ⊗ Δ[1] ⟶ E} {x : E _⦋0⦌}
    (hx : ι₁ ≫ c = SSet.const x) : IsColimitCocone (g ▷ Δ[1] ≫ c) x ↔ IsColimitCocone c x := by
  have edge : ∀ {M : SSet.{u}} {d : M ⊗ Δ[1] ⟶ E}, ι₁ ≫ d = SSet.const x →
      ∃ e : Edge (MapEdge.mapVertex (ι₀ ≫ d)) ((constFunctor M E).app _ x),
        e.edge = funSimplex d := fun {M d} h =>
    ⟨Edge.mk (MapEdge.mapEdge d rfl h).edge (MapEdge.mapEdge d rfl h).src_eq
      ((MapEdge.mapEdge d rfl h).tgt_eq.trans (constFunctor_app x).symm), rfl⟩
  have hx' : ι₁ ≫ g ▷ Δ[1] ≫ c = SSet.const x := by rw [ι₁_comp_assoc, hx, comp_const]
  obtain ⟨e, he⟩ := edge hx
  obtain ⟨e', he'⟩ := edge hx'
  have hH := isFullyFaithful_pre (E := E) hg
  have key : IsUniversalArrow (constFunctor L E ≫ (MonoidalClosed.pre g).app E)
      (e.map ((MonoidalClosed.pre g).app E)) ↔ IsUniversalArrow (constFunctor K E) e' := by
    refine isUniversalArrow_congr ?_ ?_
    · rw [MonoidalClosed.curry_pre_app, whiskerRight_snd]
    · exact (congrArg _ he).trans ((TwoCells.pre_app_funSimplex g c).trans he'.symm)
  refine ⟨fun h => isColimitCocone_of_isUniversalArrow hx he
    (.of_map_fullyFaithful hH (key.2 (isUniversalArrow_of_isColimitCocone h he'))), fun h =>
      isColimitCocone_of_isUniversalArrow hx' he' (key.1
        (LanglandsSpectral.isUniversalArrow_map_fullyFaithful
          (isUniversalArrow_of_isColimitCocone h he) hH))⟩

/-- Constant diagrams of weakly contractible shape have constant colimits. -/
theorem isColimitCocone_const_of_isContractible [Quasicategory K] (hK : IsContractible K)
    (k : K _⦋0⦌) (x : E _⦋0⦌) : IsColimitCocone (SSet.const x : K ⊗ Δ[1] ⟶ E) x := by
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point
  have hg := isLocalizationAt_of_isContractible hK k
    (fun _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.from K)
  have h := (isColimitCocone_whiskerRight_iff_of_isLocalizationAt hg (comp_const _ _)).2
    (isColimitCocone_const_stdSimplex_zero x)
  rwa [comp_const] at h

end FurtherNotions.GluedExcision

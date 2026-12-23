import Canon.Lemmas.InfinityCat.LocalObjects.Colimits
import Canon.Lemmas.InfinityCat.LocalObjects.InvertingFunctors
import Canon.Lemmas.InfinityCat.LocalObjects.LocalSubcategory
import Canon.Lemmas.InfinityCat.LocalObjects.Restriction

/-!
# Colimit-preserving functors out of the local objects

For a small set `S` of edges with compact ends the unit of a reflection onto the `S`-local
objects consists, up to invertible edges, of local equivalences.  So a functor that preserves
small colimits and inverts `S` inverts the unit, and restriction along the reflector is an
equivalence from the colimit-preserving functors out of the local objects to those that also
invert `S`.

See more: Lurie, *Higher topos theory*, Proposition 5.5.4.20.

## Main results

* `InfinityCat.preservesSmallColimits_reflector`: reflectors preserve small colimits.
* `InfinityCat.isInvertibleEdge_app_reflectionEdge`: reflection edges into the local objects are
  inverted.
* `InfinityCat.exists_isEquivalence_restriction_localSubcategory`: the equivalence.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {C E : SSet.{u}} [Quasicategory C] {P : Set (C _⦋0⦌)} {S : Set (C _⦋1⦌)}

/-- A left adjoint of a full inclusion preserves small colimits. -/
theorem preservesSmallColimits_reflector {L : C ⟶ (fullSubcomplex C P : SSet.{u})}
    (hL : IsLeftAdjoint L (fullSubcomplex C P).ι) : PreservesSmallColimits.{w} L := by
  have := quasicategory_fullSubcomplex P
  let C' : SSet.QCat.{u} := ⟨C, inferInstance⟩
  let D' : SSet.QCat.{u} := ⟨(fullSubcomplex C P : SSet.{u}), inferInstance⟩
  let F : C' ⟶ D' := ObjectProperty.homMk L
  let G : D' ⟶ C' := ObjectProperty.homMk (fullSubcomplex C P).ι
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (F := F) (G := G) hL
  exact (preservesSmallColimits_iff L).2 fun K _ h x hh => adj.isColimitCocone_comp hh

/-- A functor that preserves small colimits and inverts `S` inverts every reflection edge into the
local objects: it differs from a local equivalence by an invertible edge. -/
theorem isInvertibleEdge_app_reflectionEdge [Quasicategory E] {κ : Cardinal.{w}}
    (hκ : κ.IsRegular) (hC : HasSmallColimits.{w} C) (hfill : HasSmallFillers.{w} C)
    [Small.{w} S] (hS : ∀ s ∈ S, ∀ j, SSet.IsCardinalCompact.{w} κ
      ((SSet.yonedaEquiv.symm s).app (op ⦋0⦌) j))
    {F : C ⟶ E} (hF : PreservesSmallColimits.{w} F)
    (hFS : ∀ s ∈ S, E.IsInvertibleEdge (F.app _ s)) {x d : C _⦋0⦌} {f : Edge x d}
    (hf : IsReflectionEdge {Z | IsLocalObject S Z} f) (hd : IsLocalObject S d) :
    E.IsInvertibleEdge (F.app _ f.edge) := by
  obtain ⟨y, e, he₀, he₁, he, hy⟩ := exists_localEquiv_isLocalObject hκ
    (fun U hU => hasColimitsOfShape_of_isCocomplete hC hU) hfill hS x
  have hend : ∀ i j : Fin 2, stdSimplex.δ j =
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) →
      C.δ j (SSet.yonedaEquiv e) = e.app _ (stdSimplex.obj₀Equiv.symm i) := fun i j hij => by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hij, const_comp, yonedaEquiv_const]
  let ε : Edge x y := Edge.mk (SSet.yonedaEquiv e)
    ((hend 0 1 KanHomotopy.const_zero_eq_δ_one.symm).trans he₀)
    ((hend 1 0 KanHomotopy.const_one_eq_δ_zero.symm).trans he₁)
  have he' : IsLocalEquiv.{w} S (SSet.yonedaEquiv.symm ε.edge) := by
    change IsLocalEquiv.{w} S (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e))
    rwa [Equiv.symm_apply_apply]
  have hε : IsReflectionEdge {Z | IsLocalObject S Z} ε := isReflectionEdge_of_isOrth ε fun z hz =>
    he' _ (isLocalFor_altSliceOver_forget z ((isLocalObject_iff_isOrth S z).1 hz))
  obtain ⟨g, hg, ⟨s⟩⟩ := hε.exists_comparison hf hy hd
  refine (isInvertibleEdge_iff_isIso_homMk (f.map F)).2 ?_
  exact Eq.subst (motive := fun m => IsIso m)
    (HomotopyCategory.homMk_comp_homMk (s.map F).toTruncated)
    (IsIso.comp_isIso'
      ((isInvertibleEdge_iff_isIso_homMk (ε.map F)).1
        (IsLocalEquiv.isInvertibleEdge_map hF hFS ε he'))
      ((isInvertibleEdge_iff_isIso_homMk (g.map F)).1
        (LocalizationExistence.isInvertibleEdge_app F hg)))

/-- **Restriction along a reflection onto the local objects.**  It is an equivalence from the
functors out of the local objects that preserve small colimits to the functors out of `C` that
also invert `S`. -/
theorem exists_isEquivalence_restriction_localSubcategory [Quasicategory E] {κ : Cardinal.{w}}
    (hκ : κ.IsRegular) (hC : HasSmallColimits.{w} C) (hfill : HasSmallFillers.{w} C)
    [Small.{w} S] (hS : ∀ s ∈ S, ∀ j, SSet.IsCardinalCompact.{w} κ
      ((SSet.yonedaEquiv.symm s).app (op ⦋0⦌) j))
    {L : C ⟶ (localSubcategory S : SSet.{u})} (hL : IsLeftAdjoint L (localSubcategory S).ι) :
    ∃ h : Subcomplex.range ((cocontinuousFunctors.{w} (localSubcategory S : SSet.{u}) E).ι ≫
        (pre L).app E) ≤ cocontinuousInvertingFunctors.{w} S E,
      IsEquivalence (Subcomplex.lift _ h) := by
  let P : Set (C _⦋0⦌) := {Z | IsLocalObject S Z}
  have : Quasicategory (localSubcategory S : SSet.{u}) := quasicategory_fullSubcomplex P
  obtain ⟨η, h₀, h₁, hη⟩ := id hL
  refine exists_isEquivalence_restriction_of_reflection h₀ h₁
    (areNaturallyEquivalent_ι_comp (P := P) hL).symm hC
    (preservesSmallColimits_reflector (P := P) hL) S
    (fun s hs => IsLeftAdjoint.isInvertibleEdge_app_of_mem hL hs) fun F hF hFS x => ?_
  obtain ⟨u, hu, hun⟩ := hη x
  rw [← hu]
  exact isInvertibleEdge_app_reflectionEdge hκ hC hfill hS hF hFS
    (IsUniversalArrow.isReflectionEdge (P := P) hun)
    ((vertex_mem_fullSubcomplex_iff (P := P) _).1 (L.app _ x).2)

end InfinityCat

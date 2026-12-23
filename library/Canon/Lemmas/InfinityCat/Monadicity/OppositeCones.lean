/-
Limit cones as colimit cocones of the opposites.
-/
import Canon.AlgebraicTopology.Quasicategory.ExactFunctor.Cone
import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram
import Canon.InfinityCat.SplitSimplicialObject
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.Monadicity.OppositeSplit
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp
import Canon.Lemmas.Quasicategory.LeftExactCone
import Canon.Lemmas.SSet.CoconeSpaceAltSlice
import Canon.Lemmas.SSet.JoyalHorn.Dual

/-!
# Preserved limit cones and preserved colimit cocones of opposites

Between quasicategories a diagram has a colimit that a functor preserves in the sense of strongly
initial cocones exactly when it has one in the sense of the space of cocones, and reversing
simplices carries the latter to limits.

## Main results

* `InfinityCat.exists_isColimitCocone_iff_cocone`
* `InfinityCat.exists_limitCone_iff_opposite`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.LeftExactCone

namespace InfinityCat

variable {K K' X Y : SSet.{u}}

/-- Between quasicategories a preserved colimit is a colimit cocone in the space of cocones that
is carried to a colimit. -/
theorem exists_isColimitCocone_iff_cocone [Quasicategory X] [Quasicategory Y] (G : X ⟶ Y)
    (W : K ⟶ X) :
    (∃ (h : K ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌),
        ι₀ ≫ h = W ∧ IsColimitCocone h x ∧ IsColimitCocone (h ≫ G) (G.app _ x)) ↔
      ∃ c : (coconeSpace W) _⦋0⦌, SSet.IsColimitCocone c ∧ SSet.MapsToColimit G c := by
  constructor
  · rintro ⟨h, x, rfl, hh, hhG⟩
    obtain ⟨hx, -⟩ := id hh
    obtain ⟨c, hcyl, hapex⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hx
    refine ⟨c, IsColimitCocone.sset (by rwa [hcyl, hapex]),
      (mapsToColimit_iff G c).2 (IsColimitCocone.sset ?_)⟩
    rwa [coconeCylinder_coconeSpaceMap, coconeApex_coconeSpaceMap, hcyl, hapex]
  · rintro ⟨c, hc, hG⟩
    have hG' := isColimitCocone_of_sset ((mapsToColimit_iff G c).1 hG)
    rw [coconeCylinder_coconeSpaceMap, coconeApex_coconeSpaceMap] at hG'
    exact ⟨coconeCylinder c, coconeApex c, ι₀_coconeCylinder c, isColimitCocone_of_sset hc, hG'⟩

/-- Every cocone under the opposite of a diagram is the opposite of a cone over it. -/
theorem exists_cone_coneOpIso (V : K ⟶ X) (c' : (coconeSpace (opFunctor.map V)) _⦋0⦌) :
    ∃ c : (coneSpace V) _⦋0⦌, (coneOpIso K V).hom.app _ (opObjEquiv.symm c) = c' :=
  ⟨opObjEquiv ((coneOpIso K V).inv.app _ c'), by
    rw [Equiv.symm_apply_apply, Iso.inv_hom_id_app_apply]⟩

/-- A cone is carried to a limit exactly when the opposite cocone is carried to a colimit. -/
theorem mapsToLimit_iff_mapsToColimit_opposite (F : X ⟶ Y) (V : K ⟶ X)
    (c : (coneSpace V) _⦋0⦌) :
    MapsToLimit F c ↔ SSet.MapsToColimit (opFunctor.map F)
      ((coneOpIso K V).hom.app _ (opObjEquiv.symm c)) := by
  rw [mapsToLimit_iff_isLimitCone_coneSpaceMap, isLimitCone_iff_isColimitCocone_coneOpIso]
  constructor
  · intro h
    obtain ⟨d', ha, hl, hd⟩ := exists_cocone_of_eq K.op (opFunctor.map_comp V F)
      ((coneOpIso K (V ≫ F)).hom.app _ (opObjEquiv.symm ((coneSpaceMap F V).app _ c)))
    exact ⟨d', ha.trans (coconeApex_coneOpIso_coneSpaceMap F K V c),
      hl.trans (coconeLegs_coneOpIso_coneSpaceMap F K V c), hd h⟩
  · rintro ⟨c', ha, hl, hc'⟩
    exact SSet.isColimitCocone_of_eq K.op (opFunctor.map_comp V F)
      ((coconeApex_coneOpIso_coneSpaceMap F K V c).trans ha.symm)
      ((coconeLegs_coneOpIso_coneSpaceMap F K V c).trans hl.symm) hc'

/-- A preserved colimit of a diagram restricts along an isomorphism of shapes. -/
theorem exists_isColimitCocone_iso_comp (e : K' ≅ K) {G : X ⟶ Y} {V : K ⟶ X}
    (hV : ∃ (h : K ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌),
      ι₀ ≫ h = V ∧ IsColimitCocone h x ∧ IsColimitCocone (h ≫ G) (G.app _ x)) :
    ∃ (h : K' ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌),
      ι₀ ≫ h = e.hom ≫ V ∧ IsColimitCocone h x ∧ IsColimitCocone (h ≫ G) (G.app _ x) := by
  obtain ⟨h, x, rfl, hh, hhG⟩ := hV
  refine ⟨(e.hom ▷ Δ[1]) ≫ h, x, ι₀_comp_assoc e.hom h, hh.iso_comp e, ?_⟩
  rw [Category.assoc]
  exact hhG.iso_comp e

/-- A cosimplicial object has a limit cone that `F` carries to a limit exactly when the simplicial
object of the opposite that it is has a colimit cocone that `Fᵒᵖ` carries to a colimit. -/
theorem exists_limitCone_iff_opposite [Quasicategory X] [Quasicategory Y] (F : X ⟶ Y)
    (V : CosimplicialObjectIn X) :
    (∃ c : ConeOver V, IsLimitOfDiagram V c ∧ MapsToLimit F c) ↔
      ∃ (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ X.op) (x : X.op _⦋0⦌), ι₀ ≫ h = opSimplicialObject V ∧
        IsColimitCocone h x ∧
          IsColimitCocone (h ≫ opFunctor.map F) ((opFunctor.map F).app _ x) := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  constructor
  · rintro ⟨c, hc, hF⟩
    exact exists_isColimitCocone_iso_comp deltaNerveOppositeIso
      ((exists_isColimitCocone_iff_cocone _ _).2
        ⟨_, (isLimitCone_iff_isColimitCocone_coneOpIso _ V c).1 hc,
          (mapsToLimit_iff_mapsToColimit_opposite F V c).1 hF⟩)
  · intro h
    have h' := exists_isColimitCocone_iso_comp deltaNerveOppositeIso.symm h
    rw [opSimplicialObject, Iso.symm_hom, Iso.inv_hom_id_assoc] at h'
    obtain ⟨c', hc', hF⟩ := (exists_isColimitCocone_iff_cocone _ _).1 h'
    obtain ⟨c, rfl⟩ := exists_cone_coneOpIso V c'
    exact ⟨c, (isLimitCone_iff_isColimitCocone_coneOpIso _ V c).2 hc',
      (mapsToLimit_iff_mapsToColimit_opposite F V c).2 hF⟩

end InfinityCat

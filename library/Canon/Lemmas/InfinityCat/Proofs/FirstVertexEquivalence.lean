import Canon.Lemmas.InfinityCat.CatTransfer.WeakEquivalence
import Canon.Models.FurtherTheory.FirstVertex.Localization

/-!
# The first vertex map is a weak equivalence

The homotopy category of the maps into a Kan complex is a groupoid, whose components are the
homotopy classes.  So a localisation at any set of edges is bijective on homotopy classes of maps
into Kan complexes, and the first vertex map of a simplicial set is such a localisation.

## Main results

* `SSet.isWeakEquivalence_of_isLocalizationAt`: localisations are weak equivalences.
* `CobordismGeneral.FirstVertex.isWeakEquivalence_firstVertex`: every simplicial set has the
  homotopy type of the nerve of its category of elements.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite InfinityCat
open HigherCat (HomotopyClass)

namespace SSet

variable {X L W : SSet.{u}}

/-- The edges of a Kan complex are invertible. -/
theorem isInvertibleEdge_of_mem_kan [KanComplex W] (e : W _⦋1⦌) : W.IsInvertibleEdge e :=
  let ⟨I⟩ := nonempty_invStruct_of_kanComplex (Edge.mk' e)
  isInvertibleEdge_of_left_right (Edge.mk' e) I.homInvId I.invHomId

/-- Homotopic maps into a Kan complex are isomorphic in the homotopy category of maps. -/
theorem nonempty_hoObj_iso [KanComplex W] {f g : X ⟶ W}
    (h : HomotopyClass.mk f = HomotopyClass.mk g) :
    Nonempty (hoObj (homVertexEquiv X W f) ≅ hoObj (homVertexEquiv X W g)) := by
  replace h := HomotopyClass.mk_eq_mk_iff.1 h
  induction h with
  | rel f g h =>
    obtain ⟨H⟩ := h
    obtain ⟨e⟩ := CatTransfer.nonempty_edge_of_homotopy H
    exact ⟨@asIso _ _ _ _ _
      ((isInvertibleEdge_iff_isIso_homMk e).1 (isInvertibleEdge_of_mem_kan _))⟩
  | refl f => exact ⟨Iso.refl _⟩
  | symm f g _ ih => exact ih.map Iso.symm
  | trans f g k _ _ h₁ h₂ => exact h₁.elim fun e₁ => h₂.map (e₁ ≪≫ ·)

/-- Maps that are isomorphic in the homotopy category of maps are homotopic. -/
theorem homotopyClass_mk_eq_of_hoObj_iso [Quasicategory W] {v w : ((ihom X).obj W) _⦋0⦌}
    (e : hoObj v ≅ hoObj w) : HomotopyClass.mk ((homVertexEquiv X W).symm v) =
      HomotopyClass.mk ((homVertexEquiv X W).symm w) :=
  let ⟨m, _⟩ := TwoCells.exists_homMk_eq e.hom
  CatTransfer.mk_eq_of_edge m

/-- **Localisations are weak equivalences**, at whatever set of edges. -/
theorem isWeakEquivalence_of_isLocalizationAt {S : X _⦋1⦌ → Prop} {i : X ⟶ L}
    (hi : IsLocalizationAt S i) : HigherCat.IsWeakEquivalence i := by
  intro W _
  obtain ⟨hfull, hfaithful, hess⟩ := hi.2 W inferInstance
  have key (g : L ⟶ W) : ((pre i).app W).app _ (homVertexEquiv L W g) =
      homVertexEquiv X W (i ≫ g) := by
    apply (homVertexEquiv X W).symm.injective
    rw [InfinityCat.homVertexEquiv_symm_pre_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine ⟨fun c c' h => ?_, fun c => ?_⟩
  · obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
    obtain ⟨g', rfl⟩ := HomotopyClass.mk_surjective c'
    obtain ⟨e⟩ := nonempty_hoObj_iso h
    rw [← key, ← key] at e
    have := homotopyClass_mk_eq_of_hoObj_iso
      ((hoFunctor.map ((pre i).app W)).toFunctor.preimageIso
        (X := hoObj (homVertexEquiv L W g)) (Y := hoObj (homVertexEquiv L W g')) e)
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
  · obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
    obtain ⟨c, ⟨e⟩⟩ := (hess (homVertexEquiv X W g)).2 fun _ _ =>
      isInvertibleEdge_of_mem_kan _
    obtain ⟨v, rfl⟩ := exists_hoFunctor_obj_eq _ c
    have := homotopyClass_mk_eq_of_hoObj_iso (v := ((pre i).app W).app _ v) e
    rw [InfinityCat.homVertexEquiv_symm_pre_app, Equiv.symm_apply_apply] at this
    exact ⟨HomotopyClass.mk _, this⟩

end SSet

/-- **The first vertex map is a weak equivalence.** -/
theorem CobordismGeneral.FirstVertex.isWeakEquivalence_firstVertex (X : SSet.{u}) :
    HigherCat.IsWeakEquivalence (firstVertex X) :=
  SSet.isWeakEquivalence_of_isLocalizationAt (isLocalizationAt_firstVertex X)

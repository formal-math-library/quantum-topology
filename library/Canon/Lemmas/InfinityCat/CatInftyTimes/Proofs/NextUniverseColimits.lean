import Canon.Lemmas.InfinityCat.CatInftyTimes.SingleMember
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.Proofs.NextUniverseColimits

/-!
# Small colimits in the fibre of the Cartesian operad in the next universe

The fibre of the Cartesian operad over the pointed set with one point besides the base point is the
infinity-category of infinity-categories, and passing to the next universe is the same on both.  So
small colimits in the fibre are colimits in the next universe as well.

## Main results

* `InfinityCat.CatInftyTimes.exists_iso_underlying`
* `InfinityCat.CatInftyTimes.isColimitCocone_raise`
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat.CatInftyTimes

/-- **The infinity-categories are the fibre** of the Cartesian operad over the pointed set with one
point besides the base point. -/
theorem exists_iso_underlying : ∃ s : CatInfty.{u} ≅ (underlying proj.{u} : SSet.{u + 1}),
    s.hom ≫ (underlying proj.{u}).ι = single := by
  have : ∀ d, Mono (single.{u}.app d) := fun d =>
    (mono_iff_injective _).2 (single_app_injective d)
  have : Mono single.{u} := NatTrans.mono_of_mono_app _
  have h : Subcomplex.range single.{u} = underlying proj := by
    refine le_antisymm range_single_le ?_
    rintro ⟨n⟩ S hS
    exact exists_single_eq hS
  exact ⟨asIso (Subcomplex.toRange single) ≪≫ Subcomplex.eqToIso h, Subcomplex.toRange_ι _⟩

/-- An infinity-category, as a family with one member, in the next universe. -/
theorem map_single_comp_raise :
    SSet.uliftFunctor.{u + 2}.map single.{u} ≫ raise = CatInfty.raise ≫ single := by
  ext d S
  exact CoherentNerve.enrichedFunctor_ext_of_sigma fun i j e s => rfl

/-- **Small colimits of infinity-categories**, in the fibre of the Cartesian operad, are colimits in
the next universe. -/
theorem isColimitCocone_raise {K : SSet.{w + 1}} (hK : ∀ d, Small.{w} (K.obj d))
    {h : K ⊗ Δ[1] ⟶ (underlying proj.{w} : SSet.{w + 1})} {x} (hh : IsColimitCocone h x)
    {h' : SSet.uliftFunctor.{w + 2}.obj K ⊗ Δ[1] ⟶ (underlying proj.{w + 1} : SSet.{w + 2})} {x'}
    (e : h' ≫ (underlying _).ι = uliftCylinder.{w + 2} (h ≫ (underlying _).ι) ≫ raise)
    (hx : x'.1 = raise.app _ ⟨x.1⟩) : IsColimitCocone h' x' := by
  obtain ⟨s, hs⟩ := exists_iso_underlying.{w}
  obtain ⟨t, ht⟩ := exists_iso_underlying.{w + 1}
  have hi : s.inv ≫ single = (underlying proj.{w}).ι := (Iso.inv_comp_eq s).2 hs.symm
  have key := (CatInfty.isColimitCocone_raise hK (hh.comp_iso s.symm)).comp_iso t
  have hc : (uliftCylinder.{w + 2} (h ≫ s.inv) ≫ CatInfty.raise) ≫ t.hom = h' := by
    rw [← cancel_mono (underlying proj.{w + 1}).ι, e, Category.assoc, Category.assoc, ht,
      ← map_single_comp_raise, ← Category.assoc, ← uliftCylinder_comp, Category.assoc, hi]
  have hv : t.hom.app _ (CatInfty.raise.app _ ⟨s.inv.app _ x⟩) = x' := by
    refine Subtype.ext (Eq.trans ?_ hx.symm)
    refine (congrArg (fun f => f.app _ (CatInfty.raise.app _ ⟨s.inv.app _ x⟩)) ht).trans ?_
    refine (congrArg (fun f => f.app _ ⟨s.inv.app _ x⟩) map_single_comp_raise).symm.trans ?_
    exact congrArg (fun f => raise.app _ ⟨f.app _ x⟩) hi
  rwa [Iso.symm_hom, hc, hv] at key

end InfinityCat.CatInftyTimes

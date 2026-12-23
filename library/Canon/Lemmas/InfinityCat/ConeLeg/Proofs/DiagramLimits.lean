import Canon.InfinityCat.ConeLeg
import Canon.Lemmas.InfinityCat.ConeLeg.Proofs.JoinSlice

/-!
# The limits and colimits of a diagram are those of the join slices

In an ∞-category `X` the limits of a diagram `p : K ⟶ X` are the final objects of the slice
`X_{/p}`, whose `n`-simplices are the maps `Δ[n] ⋆ K ⟶ X` that are `p` on `K`, and its colimits are
the initial objects of the slice `X_{p/}`.  Up to equivalence of cones, these are the limits
`InfinityCat.DiagramLimit p` and the colimits `InfinityCat.DiagramColimit p`.

## Main results

* `InfinityCat.DiagramLimit.iff_joinSlice`: limits are the final objects of the slice.
* `InfinityCat.DiagramColimit.iff_joinSlice`: colimits are the initial objects of the slice.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
open ComparisonTheorems.ColimitSlice FurtherNotions SSet

namespace InfinityCat

variable {K X : SSet.{u}} [Quasicategory X] (p : K ⟶ X)

/-- **Limits of a diagram are the final objects of the join slice.**  An object `v` of the slice
`X_{/p}` is final, which means that the projection `(X_{/p})_{/v} ⟶ X_{/p}` is a trivial fibration,
if and only if its cone is a limit `L : DiagramLimit p`; the apex of `L` is then that of `v`.  Every
limit of `p` is equivalent to the cone of a final object. -/
theorem DiagramLimit.iff_joinSlice :
    (∀ v : (SSet.sliceOver p) _⦋0⦌,
      trivialFibrations (Published3.SliceOver.forget (const v : Δ[0] ⟶ SSet.sliceOver p)) ↔
        ∃ L : DiagramLimit p, L.1 = (joinCone p).app _ v ∧ L.apex = JoinCones.overApex v) ∧
    ∀ L : DiagramLimit p, ∃ (v : (SSet.sliceOver p) _⦋0⦌) (e : Edge ((joinCone p).app _ v) L.1),
      Nonempty e.InvStruct ∧
        trivialFibrations (Published3.SliceOver.forget (const v : Δ[0] ⟶ SSet.sliceOver p)) := by
  refine ⟨fun v => ⟨fun hv => ?_, fun ⟨L, hL, _⟩ => ?_⟩, fun L => ?_⟩
  · refine ⟨⟨(joinCone p).app _ v, ?_⟩, rfl, (coneCylinder_joinCone_and_coneApex_joinCone p v).2⟩
    exact ((isLimitOfDiagram_iff_trivialFibrations _).2 v (Edge.id _) ⟨.invStructId _⟩).2 hv
  · exact ((isLimitOfDiagram_iff_trivialFibrations _).2 v (Edge.id _) ⟨.invStructId _⟩).1 (hL ▸ L.2)
  · obtain ⟨⟨v, e, he⟩, h⟩ := isLimitOfDiagram_iff_trivialFibrations L.1
    exact ⟨v, e, he, (h v e he).1 L.2⟩

/-- **Colimits of a diagram are the initial objects of the join slice.**  An object `s` of the
slice `X_{p/}`, which is a map `K ⋆ Δ[0] ⟶ X` that is `p` on `K`, is initial if and only if there is
a colimit `L : DiagramColimit p` with the same legs and the same apex.  Every colimit of `p` is
equivalent to such a cocone of an initial object. -/
theorem DiagramColimit.iff_joinSlice :
    (∀ s : (SSet.sliceUnder p) _⦋0⦌, IsColimitVertex s ↔
      ∃ L : DiagramColimit p, fst K Δ[0] ▷ Δ[1] ≫ coconeCylinder L.1 = cylinder s ∧
        L.apex = (projection p).app _ s) ∧
    ∀ L : DiagramColimit p, ∃ (s : (SSet.sliceUnder p) _⦋0⦌) (d : (coconeSpace p) _⦋0⦌)
      (e : Edge d L.1), IsColimitVertex s ∧ (fst K Δ[0] ▷ Δ[1] ≫ coconeCylinder d = cylinder s ∧
        coconeApex d = (projection p).app _ s) ∧ Nonempty e.InvStruct := by
  refine ⟨fun s => ⟨fun hs => ?_, fun ⟨L, h, hx⟩ => ?_⟩, fun L => ?_⟩
  · obtain ⟨d, ⟨h, hx⟩, -⟩ := existsUnique_cocone_of_sliceUnder s
    exact ⟨⟨d, (isColimitCocone_iff_isColimitVertex d s h hx).2 hs⟩, h, hx⟩
  · exact (isColimitCocone_iff_isColimitVertex L.1 s h hx).1 L.2
  · obtain ⟨s, d, e, hs, hd, he, -⟩ := (isColimitCocone_iff_exists_isColimitVertex L.1).1 L.2
    exact ⟨s, d, e, hs, hd, he⟩

end InfinityCat

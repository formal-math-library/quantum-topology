/-
Any two drawings of one link are joined.
-/
import Canon.Lemmas.FloerLinks.MovieExist.Proofs.Assembly
import Canon.Lemmas.FloerLinks.SameLink.Merge
import Canon.Lemmas.FloerLinks.SameLink.Proofs.Relink
import Canon.Lemmas.FloerLinks.SameLink.Proofs.Straightenings
import Canon.Lemmas.FloerLinks.SameLink.Retime
import Canon.Lemmas.FloerLinks.SameLink.Shrink
import Canon.Lemmas.FloerLinks.SameLink.Track

/-!
# Two drawings of one link

The segments of crossings of both drawings are made short, the straightened motion carries a cut
of the one diagram to a cut of the other, and the marks are moved to those of the short crossings.
So any two drawings of one link are joined by chains of isotopy maps, and what holds of planar
isotopies and passes along stacks holds of the product between two drawn links on one oriented link;
such is having a map of a movie.

## Main results

* `FloerLinks.SameLink.isJoined`: **any two drawings of a link are joined**.
* `FloerLinks.SameLink.holdsOnProducts`: properties of products.
* `FloerLinks.SameLink.hasSameLinkMaps`: **maps along products**.
-/

open Set GlFoam FoamCat Knot
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.SameLink

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} (N : ℕ)

/-- **Any two drawings of a link are joined.** -/
theorem isJoined (a b : Drawing L) : Drawing.IsJoined N a b := by
  obtain ⟨S, hS, k₀, hd₀, hj⟩ := exists_isJoined_short (N := N) a.uncoloured a.apart a.draws
  obtain ⟨S', hS', k₀', hd₀', hj'⟩ := exists_isJoined_short (N := N) b.uncoloured b.apart b.draws
  have hd := draws_of_cut hS.toIsCuts hd₀
  have hd' := draws_of_cut hS'.toIsCuts hd₀'
  obtain ⟨T, hT, T', hT', hcuts⟩ := exists_isJoined_cuts (N := N) hasStraightenings a.uncoloured
    a.apart b.uncoloured b.apart hd hd'
  exact (hj.trans (isJoined_of_isShort hS hT a.uncoloured a.apart hd)).trans
    (hcuts.trans ((isJoined_of_isShort hT' hS' b.uncoloured b.apart hd').trans hj'.symm))

/-- **What holds of planar events holds of products**, if it passes along isotopies and stacks. -/
theorem holdsOnProducts {P : ∀ ⦃X Y : DrawnLink⦄, LinkCobordism X.link Y.link → Prop}
    (hP : MovieExist.IsStackClosed P) (hpl : MovieExist.HoldsOnPlanarEvents P N) :
    MovieExist.HoldsOnProducts P := by
  -- the diagram of the second link, drawn on the first
  have key : ∀ (X X' : DrawnLink) (T : LinkCobordism X.link X'.link)
      (hT : (LinkCobordism.cylinder X.link).SameFrames T), P (X := Drawing.toDrawnLink (L := X.link)
        ⟨X'.diagram, X'.chart, X'.uncoloured, X'.apart, draws_of_sameFrames (X' := X') hT⟩)
        (Y := X') T := by
    intro X X' T hT
    obtain ⟨F, hF, -⟩ := exists_isotopyMap_refl (N := N) X'.uncoloured
    exact hpl _ _ ⟨PlaneIsotopy.refl, Equiv.refl _, F, fun _ => X.link, fun _ => X'.chart,
      hF.isIsotopyMap, rfl,
      ⟨fun i => (contMDiff_iff_contDiff.1 (X.link.contMDiff i)).comp contDiff_snd,
        fun t _ x => by rw [← hT.carrier_eq]; exact Iff.rfl⟩,
      X'.chart.continuous.comp continuous_snd, fun _ _ => draws_of_sameFrames (X' := X') hT,
      fun _ _ => rfl, fun _ _ => rfl⟩
  intro X X' T hT
  let a : Drawing X.link := ⟨X.diagram, X.chart, X.uncoloured, X.apart, X.draws⟩
  suffices hab : ∀ b : Drawing X.link, Relation.ReflTransGen (Drawing.Step N) a b →
      P (X := X) (Y := b.toDrawnLink) (LinkCobordism.cylinder X.link) from
    hP.isotopic (LinkCobordism.isotopic_cylinder_stack T)
      (hP.stack (Y := Drawing.toDrawnLink _) (hab _ (isJoined N a _).1) (key X X' T hT))
  intro b hb
  induction hb with
  | refl => exact key X X _ (LinkCobordism.SameFrames.refl _)
  | @tail b c _ hs ih =>
    obtain ⟨ψ, σ, F, H, hF, hH, hdraw, h₀, h₁⟩ := hs
    exact hP.isotopic (X := X) (Y := c.toDrawnLink) (LinkCobordism.isotopic_cylinder_stack _)
      (hP.stack (Y := b.toDrawnLink) (Z := c.toDrawnLink) ih (hpl _ _
        ⟨ψ, σ, F, fun _ => X.link, H, hF.isIsotopyMap, rfl,
          ⟨fun i => (contMDiff_iff_contDiff.1 (X.link.contMDiff i)).comp contDiff_snd,
            fun _ _ _ => Iff.rfl⟩, hH, hdraw, h₀, h₁⟩))

/-- **Maps along products.**  Two drawn links on one oriented link have a map of a movie along
their product. -/
theorem hasSameLinkMaps (k : Type) [CommRing k] : MovieExist.HasSameLinkMaps N k :=
  holdsOnProducts N MovieExist.isStackClosed_hasMovieMap MovieExist.holdsOnPlanarEvents_hasMovieMap

end FloerLinks.SameLink

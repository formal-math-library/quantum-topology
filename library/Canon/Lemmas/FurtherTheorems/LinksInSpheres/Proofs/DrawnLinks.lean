/-
Links of space in the 3-sphere: their homology and the maps of their cobordisms.
-/
import Canon.Lemmas.FloerLinks.MovieDegree.Movie
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.EuclideanReading
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SphereHomology
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.Proofs.Product.Turn

/-!
# Links of space in the 3-sphere

Inverse stereographic projection puts a link of space in the unit sphere, where it is marked by
itself.  The map of a link cobordism of space is then the map of the cobordism that it becomes, and
the homology of a drawn link is that of its diagram.

## Main definitions and results

* `FurtherTheorems.LinksInSpheres.euclideanMarking`: this marking.
* `FurtherTheorems.LinksInSpheres.cobordismMap_of_isEuclidean`: the maps of cobordisms of space.
* `FurtherTheorems.LinksInSpheres.drawnEquiv`: the homology of a drawn link is that of its diagram.
* `FurtherTheorems.LinksInSpheres.isMovieMap_iff`: the maps of movies are those of the cobordisms.
-/

open BordismB FoamCat Set Manifold Function Metric FloerLinks CategoryTheory
open FloerLinks.Ball hiding linkMap isKhRMap_linkMap
open KhovanovStudies.RingMachine (linkMap isKhRMap_linkMap)
open Lasagna.GlTwo (R3)
open FurtherProofs.LasagnaAlgebra (stillPicture)
open scoped ContDiff Topology DirectSum

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {N : ℕ} {k : Type} [CommRing k]

/-- A link of space, put in the unit sphere with some framing, is marked by itself. -/
def euclideanMarking {n : ℕ} {L : Knot.Link (𝓡 3) R3 n} {K : Lasagna.SphereLink}
    (hK : Lasagna.IsVerticalLink K L) : Marking (ofSphereLink K) where
  numComponents := n
  link := L
  toDiffeo := Diffeomorph.refl (𝓡 3) S₃ ∞
  preserves' := Orientation.preserves_diffeomorph_refl _
  isLinkSeen' := hK.1

/-- A cobordism read between the standard charts has the map of the cobordism read. -/
theorem cobordismMap_eq_linkMap (H : HasSphereInputs N k) {X Y : LinkInSphere} {P : Marking X}
    {Q : Marking Y} {C : OrientedCobordism X Y} {Θ : S₃ × ℝ → C.space.carrier}
    (hΘ : IsSlabChart C.space P.toDiffeo Q.toDiffeo Θ)
    (hoff : ∀ t ∈ Icc (0 : ℝ) 1, Θ (Knot.spherePole, t) ∉ C.surface.carrier)
    {S : Knot.LinkCobordism P.chart.link Q.chart.link}
    (hS : IsReadIn C.surface Θ Knot.stereoInv S) :
    cobordismMap H P Q C = linkMap H.maps S := by
  have hh := isKhRMap_linkMap H.maps S
  have e := isCobordismMap_cobordismMap H C P.toDiffeo Q.toDiffeo Θ _ _ P.chart Q.chart S _ _ _
    P.preserves' hΘ ⟨isSphereChart_stereoInv, hoff, P.chart_point, P.chart_toFun,
      Q.chart_point, Q.chart_toFun, hS⟩ (isComparison_refl H.maps P.chart)
      (isComparison_refl H.maps Q.chart) hh
  rwa [LinearMap.comp_id, LinearMap.id_comp] at e

/-- **The map of a cobordism of space put in the product of the 3-sphere and the segment is the map
of the cobordism.** -/
theorem cobordismMap_of_isEuclidean (H : HasSphereInputs N k) {n n' : ℕ} {L : Knot.Link (𝓡 3) R3 n}
    {L' : Knot.Link (𝓡 3) R3 n'} {K K' : Lasagna.SphereLink} (hK : Lasagna.IsVerticalLink K L)
    (hK' : Lasagna.IsVerticalLink K' L') {S : Knot.LinkCobordism L L'}
    {C : OrientedCobordism (ofSphereLink K) (ofSphereLink K')} (hC : C.IsEuclidean S) :
    cobordismMap H (euclideanMarking hK) (euclideanMarking hK') C = linkMap H.maps S := by
  obtain ⟨Θ, hΘ, hS, hoff⟩ := hC.exists_isReadIn
  exact cobordismMap_eq_linkMap (P := euclideanMarking hK) (Q := euclideanMarking hK') H hΘ hoff hS

section Drawn

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable (hO : HasOneMovieMap N k)

/-- The homology of a drawn link is that of its diagram. -/
def drawnEquiv (X : DrawnLink) : LinkKhR N k X.link ≃ₗ[k] KhR N k X.diagram :=
  LinearEquiv.ofBijective (LinkKhR.eval (stillPicture X))
    (eval_bijective hO (hasMovieDegree N k) (stillPicture X))

/-- The bidegree is kept. -/
theorem drawnEquiv_mem_part {X : DrawnLink} {p : ℤ × ℤ} {x : LinkKhR N k X.link}
    (hx : x ∈ LinkKhR.part X.link p) : drawnEquiv hO X x ∈ KhR.part N k X.diagram p :=
  eval_mem_part hx (stillPicture X)

/-- A map of a movie gives the map of the cobordism that the movie presents. -/
theorem apply_drawnEquiv (hM : HasLinkMaps N k) {X Y : DrawnLink}
    {S : Knot.LinkCobordism X.link Y.link} {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram}
    (hf : IsMovieMap N k X Y S f) (x : LinkKhR N k X.link) :
    f (drawnEquiv hO X x) = drawnEquiv hO Y (linkMap hM S x) :=
  isKhRMap_linkMap hM S x (stillPicture X) (stillPicture Y) S f hf
    (isotopicB_trans (Knot.LinkCobordism.isotopic_cylinder_stack S).symm
      (Knot.LinkCobordism.isotopic_stack_cylinder S))

/-- The movie maps of a cobordism between drawn links are those that give the map of the
cobordism. -/
theorem isMovieMap_iff (hM : HasLinkMaps N k) {X Y : DrawnLink}
    {S : Knot.LinkCobordism X.link Y.link} {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram} :
    IsMovieMap N k X Y S f ↔
      ∀ x, f (drawnEquiv hO X x) = drawnEquiv hO Y (linkMap hM S x) := by
  refine ⟨fun h x => apply_drawnEquiv hO hM h x, fun hf => ?_⟩
  obtain ⟨g, hg, -⟩ := hO X Y S
  have e : f = g := LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := (drawnEquiv hO X).surjective y
    exact (hf x).trans (apply_drawnEquiv hO hM hg x).symm
  exact e ▸ hg

end Drawn

end FurtherTheorems.LinksInSpheres

end

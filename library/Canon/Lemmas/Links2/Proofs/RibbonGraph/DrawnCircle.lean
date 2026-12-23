/-
Framed knots as ribbon graphs of space, and the framed unknots among them.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.ColouredLink
import Canon.Lemmas.Links2.Proofs.RibbonGraph.PlanarUnknot
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Examples

/-!
# Framed knots as ribbon graphs

`Canon.RibbonGraphExamples.oneLoop` makes a ribbon graph of one closed band.  Its colour says
nothing, so it is replaced here by any object of a category.  The official ribbon graph of a
coloured framed knot is the union of the empty graph with this knot, `Export.IsUnionWithLink`.  Both
are the same graph.

Three bands along a drawn circle give unknots: the band in the plane of the drawing has framing `0`,
in both directions, and the band with one full twist has framing `-1`.

## Main definitions and results

* `Published2.Links.RibbonGraph.colouredPicture`: the picture of a graph with all colours replaced.
* `Published2.Links.RibbonGraph.hasPicture_oneLoop_iff`: one closed band is a coloured framed knot.
* `Published2.Links.RibbonGraph.hasPicture_circle_iff`,
  `Published2.Links.RibbonGraph.hasPicture_reversedCircle_iff`,
  `Published2.Links.RibbonGraph.hasPicture_twistedCircle_iff`: the three unknots.
-/

universe v u

open CategoryTheory MonoidalCategory Set Real
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (EmbeddedRibbonGraph CouponColour IsPositiveFrame IsFramedLinkBand planeFraming)
open Canon.RibbonGraphExamples
open Canon.SlicedTangle (swell)
open Canon.Skein (RibbonPicture)
open Knot (coords3)
open Published3 (framedUnknot)
open RibbonGraphB (InManifold det3)
open RibbonSkein.OtherBridge
open _root_.Skein (ofCoords3)

/-- Euclidean space of dimension three. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The standard orientation of space. -/
private abbrev o₃ : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  Manifold.Orientation.euclidean 3

/-- All of space as a chart of space. -/
private def wholeSpace : SpaceChart o₃ where
  nhd := univ
  chart := ofCoords3
  isOpen_nhd := isOpen_univ
  contMDiffOn := (contMDiff_iff_contDiff.2 ofCoords3.contDiff).contMDiffOn
  injOn := RibbonGraphB.injective_ofCoords3.injOn
  preservesAt p _ := RibbonGraphB.preserves_ofCoords3 p

/-- A frame of space is positive when its determinant is. -/
private theorem isPositiveFrame_iff_det3 (x u v n : Space) :
    IsPositiveFrame (o₃.toFun x) (frame3 (x := x) u v n) ↔
      0 < det3 (coords3 u) (coords3 v) (coords3 n) := by
  have hx : x ∈ wholeSpace.image := ⟨coords3 x, mem_univ _, by simp [wholeSpace]⟩
  have hp : ∀ v, wholeSpace.pull x v = coords3 v := fun v => by
    refine RibbonGraphB.injective_ofCoords3 ?_
    have h : ∀ a, wholeSpace.push (wholeSpace.inv x) a = ofCoords3 a := fun a => by
      show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ofCoords3 _ a = _
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      rfl
    rw [← h, wholeSpace.push_pull hx]
    simp
  rw [wholeSpace.isPositiveFrame_iff hx, hp, hp, hp]

/-- The framed link with one band. -/
abbrev knotOfBand (b : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hb : IsFramedLinkBand fun _ : Fin 1 => b) :
    Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := ⟨1, fun _ => b, hb⟩

variable {b : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
  {hb : IsFramedLinkBand fun _ : Fin 1 => b} {N : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}

/-- A framed knot whose field is normal to a band with `m` turns along a drawn circle. -/
private theorem isotopicB_framedUnknot_of_band (h : IsNormalTo (knotOfBand b hb) N) {ε : ℝ}
    (hε : ε ^ 2 = 1) (m : ℤ) {c : ℝ → Space} (hc : ∀ t, (b t).proj = c t)
    (hc' : ∀ t, c t = !₂[1 + smoothTransition ((1 - cos (2 * π * t)) / 2), 0,
      1 + ε * sin (2 * π * t) / 4])
    (hf : ∀ t, (b t).2 = (cos (m * (2 * π * t)) • planeFraming (deriv c t) +
      sin (m * (2 * π * t)) • !₂[(0 : ℝ), 1, 0] : Space)) :
    N.IsotopicB (framedUnknot (-m)) := by
  have hπ : 0 < 2 * π := by positivity
  have hN : ∀ t, N.toFun 0 (2 * π * t) = c t := fun t => (h.apply_eq 0 t).trans (hc t)
  have hd : ∀ t, deriv c t = (2 * π) • deriv (N.toFun 0) (2 * π * t) := fun t => by
    rw [← Knot.Link.deriv_curve_comp_const_mul, funext hN]
  refine isotopicB_framedUnknot_of_drawn hε m hπ (fun t => ?_) fun t => ?_
  · obtain ⟨s, rfl⟩ : ∃ s, 2 * π * s = t := ⟨t / (2 * π), mul_div_cancel₀ t hπ.ne'⟩
    rw [hN, hc']
  · obtain ⟨s, rfl⟩ : ∃ s, 2 * π * s = t := ⟨t / (2 * π), mul_div_cancel₀ t hπ.ne'⟩
    have h1 := (isPositiveFrame_iff_det3 _ _ _ _).1 (h.isPositiveFrame 0 s)
    have h2 : ((b s).2 : Space) = (2 * π * cos (m * (2 * π * s))) •
        planeFraming (deriv (N.toFun 0) (2 * π * s)) +
          sin (m * (2 * π * s)) • !₂[(0 : ℝ), 1, 0] := by
      rw [hf, hd]
      congr 1
      ext i
      fin_cases i <;> simp [planeFraming] <;> ring
    rw [← h2]
    exact h1

/-- A framed knot whose field is normal to the band of the drawn circle in the plane of the drawing
is an unknot with framing `0`. -/
theorem isotopicB_framedUnknot_circle
    (h : IsNormalTo (knotOfBand circleBand isFramedLinkBand_circle) N) :
    N.IsotopicB (framedUnknot 0) := by
  refine isotopicB_framedUnknot_of_band (ε := 1) h (one_pow 2) 0 (c := circleCurve) (fun _ => rfl)
    (fun t => ?_) fun t => ?_
  · rw [circleCurve, swell, show π * (2 * t) = 2 * π * t by ring, one_mul]
  · show planeFraming (deriv circleCurve t) = _
    simp

/-- A framed knot whose field is normal to the twisted band of the drawn circle is an unknot with
framing `-1`. -/
theorem isotopicB_framedUnknot_twistedBand
    (h : IsNormalTo (knotOfBand twistedBand isFramedLinkBand_twisted) N) :
    N.IsotopicB (framedUnknot (-1)) := by
  refine isotopicB_framedUnknot_of_band (ε := 1) h (one_pow 2) 1 (c := circleCurve) (fun _ => rfl)
    (fun t => ?_) fun t => ?_
  · rw [circleCurve, swell, show π * (2 * t) = 2 * π * t by ring, one_mul]
  · show twistedFraming t = _
    simp [twistedFraming]

/-- A framed knot whose field is normal to the band of the drawn circle run backwards is an unknot
with framing `0`. -/
theorem isotopicB_framedUnknot_reversedBand
    (h : IsNormalTo (knotOfBand reversedBand isFramedLinkBand_reversed) N) :
    N.IsotopicB (framedUnknot 0) := by
  refine isotopicB_framedUnknot_of_band (ε := -1) h (by norm_num) 0 (c := fun t => circleCurve (-t))
    (fun _ => rfl) (fun t => ?_) fun t => ?_
  · have h1 : sin (2 * π * -t) = -1 * sin (2 * π * t) := by simp
    have h2 : cos (π * (2 * -t)) = cos (2 * π * t) := by
      rw [← cos_neg]
      ring_nf
    rw [circleCurve, swell, h1, h2]
  · show planeFraming (-deriv circleCurve (-t)) = _
    rw [deriv_comp_neg]
    simp

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The picture of a ribbon graph without coupons, all of whose strands get the colour `x`. -/
def colouredPicture (x : V) (G : EmbeddedRibbonGraph Unit NoBox (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    RibbonPicture V (CouponColour V) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ((fun d => (d.1, d.2.1, x)) '' (RibbonPicture.ofGraph G).1, ∅)

/-- The picture of one closed band is that of the framed link with this band. -/
private theorem colouredPicture_oneLoop (x : V) (hb : IsFramedLinkBand fun _ : Fin 1 => b) :
    colouredPicture x (oneLoop b hb) =
      RibbonPicture.ofGraph ((knotOfBand b hb).toRibbonGraph fun _ => x).1 := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (Set.ext fun w => ⟨fun h => h.elim, ?_⟩)
  · rintro ⟨_, ⟨i | i, t, ht, r, hr, rfl⟩, rfl⟩
    · exact ⟨.inl i, t, ht, r, hr, rfl⟩
    · exact i.elim0
  · rintro ⟨i | i, t, ht, r, hr, rfl⟩
    · exact ⟨_, ⟨.inl i, t, ht, r, hr, rfl⟩, rfl⟩
    · exact i.elim0
  · rintro ⟨k, -⟩
    exact k.elim0

variable {x : V} {U : InManifold V o₃}

/-- **One closed band.**  A ribbon graph of space with the colour `x` has the picture of the graph
of one closed band exactly when it is the union of the empty graph with a framed knot coloured `x`
whose field is normal to the band, for every framed closed band. -/
theorem hasPicture_oneLoop_iff (hb : IsFramedLinkBand fun _ : Fin 1 => b) :
    HasPicture U (colouredPicture x (oneLoop b hb)) ↔ ∃ N, IsNormalTo (knotOfBand b hb) N ∧
      Export.IsUnionWithLink (InManifold.void o₃) N (fun _ => x) U := by
  rw [colouredPicture_oneLoop]
  exact hasPicture_toRibbonGraph_iff

/-- **The circle.**  A ribbon graph of space has the picture of the drawn circle with the colour `x`
exactly when it is the union of the empty graph with a framed knot coloured `x` whose field is
normal to the band of the circle.  All these framed knots are unknots with framing `0`. -/
theorem hasPicture_circle_iff : HasPicture U (colouredPicture x circle) ↔
    ∃ N, IsNormalTo (knotOfBand circleBand isFramedLinkBand_circle) N ∧
      N.IsotopicB (framedUnknot 0) ∧ Export.IsUnionWithLink (InManifold.void o₃) N (fun _ => x) U :=
  (hasPicture_oneLoop_iff _).trans (exists_congr fun _ =>
    and_congr_right fun h => (and_iff_right (isotopicB_framedUnknot_circle h)).symm)

/-- **The circle run backwards** is drawn with framing `0` too: its pictures are the unions of the
empty graph with the framed knots that are normal to its band, which are unknots with framing `0`.
-/
theorem hasPicture_reversedCircle_iff : HasPicture U (colouredPicture x reversedCircle) ↔
    ∃ N, IsNormalTo (knotOfBand reversedBand isFramedLinkBand_reversed) N ∧
      N.IsotopicB (framedUnknot 0) ∧ Export.IsUnionWithLink (InManifold.void o₃) N (fun _ => x) U :=
  (hasPicture_oneLoop_iff _).trans (exists_congr fun _ =>
    and_congr_right fun h => (and_iff_right (isotopicB_framedUnknot_reversedBand h)).symm)

/-- **The twisted circle.**  Its pictures are the unions of the empty graph with the framed knots
that are normal to its band, and these are unknots with framing `-1`. -/
theorem hasPicture_twistedCircle_iff : HasPicture U (colouredPicture x twistedCircle) ↔
    ∃ N, IsNormalTo (knotOfBand twistedBand isFramedLinkBand_twisted) N ∧
      N.IsotopicB (framedUnknot (-1)) ∧
        Export.IsUnionWithLink (InManifold.void o₃) N (fun _ => x) U :=
  (hasPicture_oneLoop_iff _).trans (exists_congr fun _ =>
    and_congr_right fun h => (and_iff_right (isotopicB_framedUnknot_twistedBand h)).symm)

end Published2.Links.RibbonGraph

end

/-
Fenn–Rourke equivalence of framed links in space and of integer-framed links in the 3-sphere.
-/
import Canon.Bridge.Proofs.Kirby.Equivalence
import Canon.Bridge.Proofs.Kirby.FennRourke

/-!
# Fenn–Rourke equivalence

`Canon.SpatialFramedLink.IsFennRourkeEquivalent` relates framed links of period one in three-space,
framed by vector fields, and twists in the cylinder over a disc; `Kirby.FennRourkeEquivalent`
relates integer-framed links of the 3-sphere and twists about a great circle. Each framed link in
space has an image in the sphere, every framed link of the sphere is isotopic to such an image, and
two framed links in space are equivalent exactly when their images are.

## Main results

* `Published3.Links.FennRourke.fennRourkeEquivalent_toSphere_iff`
* `Published3.Links.FennRourke.fennRourkeEquivalent_iff`
* `Published3.Links.FennRourke.exists_fennRourkeEquivalent_toSphere`
-/

open scoped Manifold ContDiff
open Kirby
open Knot.IntFramedLink (ofPeriodOne)
open Metric (sphere)

namespace Published3.Links.FennRourke

variable {m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F G : Canon.SpatialFramedLink}

/-- Two framed links of the sphere that are isotopic to the images of framed links in space are
Fenn–Rourke equivalent exactly when these framed links in space are. -/
theorem fennRourkeEquivalent_iff (a : Fin m ≃ Fin F.numComponents)
    (b : Fin n ≃ Fin G.numComponents) (hF : L.IsotopicB (ofPeriodOne F a).toSphere)
    (hG : L'.IsotopicB (ofPeriodOne G b).toSphere) :
    FennRourkeEquivalent L L' ↔ F.IsFennRourkeEquivalent G := by
  rw [fennRourkeEquivalent_iff_eqvGen]
  exact eqvGen_iff_of_bridge (Q := @IsFennRourkeMove)
    (fun a b h hF hG => h.isFennRourkeEquivalent_ofPeriodOne a b hF hG)
    (fun a b h => eqvGen_of_spatial_isFennRourkeMove a b h) (x := ⟨m, L⟩) (y := ⟨n, L'⟩)
    (isotopicB_numbering hF (Equiv.refl _)) (isotopicB_numbering hG (Equiv.refl _))

/-- Two framed links in space are Fenn–Rourke equivalent exactly when their images in the 3-sphere
are. -/
theorem fennRourkeEquivalent_toSphere_iff :
    FennRourkeEquivalent (ofPeriodOne F (Equiv.refl _)).toSphere
      (ofPeriodOne G (Equiv.refl _)).toSphere ↔ F.IsFennRourkeEquivalent G :=
  fennRourkeEquivalent_iff (Equiv.refl _) (Equiv.refl _) (.refl _) (.refl _)

/-- Every framed link of the 3-sphere is Fenn–Rourke equivalent, by an isotopy, to the image of a
framed link in space. -/
theorem exists_fennRourkeEquivalent_toSphere
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃ (F : Canon.SpatialFramedLink) (a : Fin m ≃ Fin F.numComponents),
      L.IsotopicB (ofPeriodOne F a).toSphere ∧
        FennRourkeEquivalent L (ofPeriodOne F a).toSphere := by
  obtain ⟨F, a, h⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne L
  exact ⟨F, a, h, .single (.inl h)⟩

end Published3.Links.FennRourke

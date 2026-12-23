/-
Link homology in the 3-sphere: what a link homology in space gives there.
-/
import Canon.Lemmas.Lasagna.DiffeoIsotopy.SpaceMotion
import Canon.Lemmas.Lasagna.GlTwo.SpaceTheory
import Canon.Lemmas.Lasagna.Pole.Rotation
import Canon.Manifold.Orientation.Sphere
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Link homology in the 3-sphere

A link homology in space that is blind to the point at infinity gives one in the 3-sphere: groups
of parametrised links of the sphere, isomorphisms of isotopies that see them up to isotopy, and an
isomorphism for every orientation-preserving diffeomorphism.

## Main definitions

* `Lasagna.GlTwo.SphereTheory`: the structure made from a link homology in space.
* `Lasagna.GlTwo.SphereTheory.IsNatural`: it is natural in cobordisms of the sphere.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The unit 3-sphere. -/
abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- An oriented link of the 3-sphere, with its number of components. -/
abbrev RoundLink : Type := Σ n : ℕ, Knot.Link (𝓡 3) S3 n

/-- The link `K'` is the image of `K` under `g`, with the components numbered and parametrised
again in their directions. -/
def RoundLink.IsImage (g : S3 → S3) (K K' : RoundLink) : Prop :=
  ∃ (e : Fin K.1 ≃ Fin K'.1) (θ : Fin K.1 → ℝ → ℝ),
    ∀ i, ContDiff ℝ ∞ (θ i) ∧ (∀ t, 0 < deriv (θ i) t) ∧
      (∀ t, θ i (t + 2 * Real.pi) = θ i t + 2 * Real.pi) ∧
      ∀ t, g (K.2 i t) = K'.2 (e i) (θ i t)

/-- A link homology of oriented links of the 3-sphere that extends `A`. -/
structure SphereTheory {k : Type} [Field k] (A : SpaceTheory k) where
  /-- The homology of a link in a homological degree. -/
  space : RoundLink → ℤ → ModuleCat.{0} k
  /-- The part of a quantum degree. -/
  part : ∀ K h, ℤ → Submodule k (space K h)
  /-- A link of space has its homology. -/
  chart : ∀ (L : SpaceLink) h, space ⟨L.1, L.2.associatedSphereLink⟩ h ≃ₗ[k] A.space L h
  /-- The charts keep the quantum degrees. -/
  chart_part' : ∀ L h j,
    (part ⟨L.1, L.2.associatedSphereLink⟩ h j).map (chart L h).toLinearMap = A.part L h j
  /-- The parts give the whole. -/
  part_isInternal' : ∀ K h, DirectSum.IsInternal (part K h)
  /-- The isomorphism of an orientation-preserving diffeomorphism. -/
  transport : ∀ (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3),
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g →
    ∀ (K K' : RoundLink), RoundLink.IsImage g K K' → ∀ h, space K h ≃ₗ[k] space K' h
  /-- The identity gives the identity. -/
  transport_refl' : ∀ hg K hK h x,
    transport (Diffeomorph.refl (𝓡 3) S3 ∞) hg K K hK h x = x
  /-- A composite gives the composite. -/
  transport_trans' : ∀ g g' hg hg' hgg' K K' K'' hK hK' hK'' h x,
    transport (g.trans g') hgg' K K'' hK'' h x =
      transport g' hg' K' K'' hK' h (transport g hg K K' hK h x)
  /-- The isomorphisms keep the quantum degrees. -/
  transport_part' : ∀ g hg K K' hK h j,
    (part K h j).map (transport g hg K K' hK h).toLinearMap = part K' h j
  /-- On links of space a smooth family of diffeomorphisms from the identity that moves a link
  through space acts by the map of the track. -/
  transport_track' : ∀ (G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3),
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × S3 => G q.1 q.2) → (∀ x, G 0 x = x) →
    ∀ hg (L M : SpaceLink)
      (hK : RoundLink.IsImage (G 1) ⟨L.1, L.2.associatedSphereLink⟩
        ⟨M.1, M.2.associatedSphereLink⟩)
      (S : Knot.LinkCobordism L.2 M.2),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔
        Knot.stereoInv x ∈ G t '' (Knot.stereoInv '' L.2.carrier)) →
      ∀ h x, chart M h (transport (G 1) hg _ _ hK h x) = A.map S h (chart L h x)
  /-- A diffeomorphism that fixes the pole and is the last stage of a motion of space acts on
  links of space by the map of the track. -/
  transport_motion' : ∀ (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) hg, g Pole.pole = Pole.pole →
    ∀ (G : SpaceMotion ℝ), (∀ u, G.toFun 0 u = u) →
      (∀ u, g (Knot.stereoInv u) = Knot.stereoInv (G.toFun 1 u)) →
    ∀ (L M : SpaceLink)
      (hK : RoundLink.IsImage g ⟨L.1, L.2.associatedSphereLink⟩ ⟨M.1, M.2.associatedSphereLink⟩)
      (S : Knot.LinkCobordism L.2 M.2),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ G.toFun t '' L.2.carrier) →
      ∀ h x, chart M h (transport g hg _ _ hK h x) = A.map S h (chart L h x)

/-- The cobordism `S'` is the image of `S` under `g` at every height, orientation included. -/
def IsImageCobordism (g : S3 → S3) {L M L' M' : SpaceLink} (S : Knot.LinkCobordism L.2 M.2)
    (S' : Knot.LinkCobordism L'.2 M'.2) : Prop :=
  (∀ p ∈ S.carrier, ∃ x, Knot.stereoInv x = g (Knot.stereoInv p.1)) ∧
    (∀ x t, (x, t) ∈ S'.carrier ↔
      ∃ y, (y, t) ∈ S.carrier ∧ Knot.stereoInv x = g (Knot.stereoInv y)) ∧
    ∀ V φ ψ, Knot.IsPositiveChart S.carrier S.coframe V φ →
      (∀ q ∈ V, (ψ q).2 = (φ q).2 ∧ Knot.stereoInv (ψ q).1 = g (Knot.stereoInv (φ q).1)) →
      Knot.IsPositiveChart S'.carrier S'.coframe V ψ

/-- The isomorphisms of diffeomorphisms commute with the maps of cobordisms. -/
def SphereTheory.IsNatural {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) : Prop :=
  ∀ (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) hg (L M L' M' : SpaceLink)
    (hL : RoundLink.IsImage g ⟨L.1, L.2.associatedSphereLink⟩ ⟨L'.1, L'.2.associatedSphereLink⟩)
    (hM : RoundLink.IsImage g ⟨M.1, M.2.associatedSphereLink⟩ ⟨M'.1, M'.2.associatedSphereLink⟩)
    (S : Knot.LinkCobordism L.2 M.2) (S' : Knot.LinkCobordism L'.2 M'.2),
    IsImageCobordism g S S' → ∀ h x,
      A.map S' h (B.chart L' h (B.transport g hg _ _ hL h x)) =
        B.chart M' h (B.transport g hg _ _ hM h ((B.chart M h).symm (A.map S h (B.chart L h x))))

end Lasagna.GlTwo

end

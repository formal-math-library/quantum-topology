/-
The lasagna machine over a commutative ring: sphere theory (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.SphereTheory
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.SpaceTheory

/-!
# Over a commutative ring: sphere theory

The statements of
`Canon.Lemmas.Lasagna.GlTwo.SphereTheory`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SphereTheory`: a link homology of oriented links of the 3-sphere that extends `A`.
* `SphereTheory.IsNatural`: the isomorphisms of diffeomorphisms commute with the maps of
  cobordisms.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

/-- A link homology of oriented links of the 3-sphere that extends `A`. -/
structure SphereTheory {k : Type} [CommRing k] (A : SpaceTheory k) where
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

/-- The isomorphisms of diffeomorphisms commute with the maps of cobordisms. -/
def SphereTheory.IsNatural {k : Type} [CommRing k] {A : SpaceTheory k} (B : SphereTheory A) : Prop
    :=
  ∀ (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) hg (L M L' M' : SpaceLink)
    (hL : RoundLink.IsImage g ⟨L.1, L.2.associatedSphereLink⟩ ⟨L'.1, L'.2.associatedSphereLink⟩)
    (hM : RoundLink.IsImage g ⟨M.1, M.2.associatedSphereLink⟩ ⟨M'.1, M'.2.associatedSphereLink⟩)
    (S : Knot.LinkCobordism L.2 M.2) (S' : Knot.LinkCobordism L'.2 M'.2),
    IsImageCobordism g S S' → ∀ h x,
      A.map S' h (B.chart L' h (B.transport g hg _ _ hL h x)) =
        B.chart M' h (B.transport g hg _ _ hM h ((B.chart M h).symm (A.map S h (B.chart L h x))))

end KhovanovStudies.RingMachine

end

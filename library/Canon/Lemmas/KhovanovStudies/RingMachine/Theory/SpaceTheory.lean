/-
The lasagna machine over a commutative ring: space theory (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.SpaceTheory

/-!
# Over a commutative ring: space theory

The statements of
`Canon.Lemmas.Lasagna.GlTwo.SpaceTheory`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SpaceTheory`: a link homology of oriented links of space over `k`, functorial in cobordisms
  and, on isotopies, blind to the point at infinity and to full turns of space.
-/

open scoped Manifold ContDiff TensorProduct DirectSum

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

/-- A link homology of oriented links of space over `k`, functorial in cobordisms and, on
isotopies, blind to the point at infinity and to full turns of space. -/
structure SpaceTheory (k : Type) [CommRing k] where
  /-- The homology of a link in a homological degree, all quantum degrees together. -/
  space : SpaceLink → ℤ → ModuleCat.{0} k
  /-- The part of a quantum degree. -/
  part : ∀ L h, ℤ → Submodule k (space L h)
  /-- The parts give the whole. -/
  part_isInternal' : ∀ L h, DirectSum.IsInternal (part L h)
  /-- The map of a cobordism. -/
  map : ∀ {L M : SpaceLink}, Knot.LinkCobordism L.2 M.2 → ∀ h, space L h →ₗ[k] space M h
  /-- Isotopic cobordisms have one map. -/
  map_isotopic' : ∀ {L M : SpaceLink} (S S' : Knot.LinkCobordism L.2 M.2),
    S.IsotopicB S' → map S = map S'
  /-- A cylinder gives the identity. -/
  map_cylinder' : ∀ (L : SpaceLink) h,
    map (L := L) (M := L) (Knot.LinkCobordism.cylinder L.2) h = LinearMap.id
  /-- A stack gives the composite. -/
  map_stack' : ∀ {L M N : SpaceLink} (S : Knot.LinkCobordism L.2 M.2)
    (S' : Knot.LinkCobordism M.2 N.2) h, map (S.stack S') h = map S' h ∘ₗ map S h
  /-- A cobordism raises the quantum degree by its Euler characteristic. -/
  map_part' : ∀ {L M : SpaceLink} (S : Knot.LinkCobordism L.2 M.2) h j,
    (part L h j).map (map S h) ≤
      part M h (j + AlgebraicTopology.eulerCharacteristic S.surface)
  /-- Tracks of isotopies that are isotopic in the 3-sphere have one map. -/
  map_toSphere' : ∀ {n : ℕ} {A B : Knot.Link 𝓘(ℝ, R3) R3 n} (f g : Knot.Link.Isotopy A B)
    {L M : SpaceLink} (S T : Knot.LinkCobordism L.2 M.2),
    S.IsTrackOf f → T.IsTrackOf g → f.toSphere.IsIsotopic g.toSphere → map S = map T
  /-- A full turn about the axis of projection gives the identity. -/
  map_turn' : ∀ {L : SpaceLink} (θ : ℝ → ℝ) (S : Knot.LinkCobordism L.2 L.2),
    IsTurnTrack (2 * Real.pi) θ S → ∀ h, map (L := L) (M := L) S h = LinearMap.id

end KhovanovStudies.RingMachine

end

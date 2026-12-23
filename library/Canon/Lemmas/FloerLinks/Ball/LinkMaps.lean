/-
The maps of link cobordisms that a functor on linked balls is made of.
-/
import Canon.Knot.CobordismCylinder
import Canon.Knot.CobordismStack
import Canon.Lemmas.FloerLinks.Ball.MovieCore
import Canon.Lemmas.Lasagna.GlTwo.TrackFacts

/-!
# Maps of link cobordisms

A bundle of what functoriality in `ℝ³` says of the maps of link cobordisms, and its consequences
for tracks of isotopies.

## Main definitions and results

* `FloerLinks.Ball.HasLinkMaps N k`: one map for each cobordism, invariant, composed by
  stacking, the identity on cylinders, of bidegree `(0, (1 - N) χ)`.
* `FloerLinks.Ball.HasLinkMaps.map_track_mem_part`: the map of a track keeps both degrees.
-/

open FoamCat Knot
open scoped Manifold ContDiff

namespace FloerLinks.Ball

variable (N : ℕ) (k : Type) [CommRing k]

/-- Each link cobordism has exactly one map; isotopic cobordisms have the same, a stack the
composite, a cylinder the identity, and the map has bidegree `(0, (1 - N) χ)`. -/
structure HasLinkMaps : Prop where
  /-- One map for each cobordism. -/
  existsUnique : ∀ {a b : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a}
    {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b} (S : LinkCobordism L M),
    ∃! g, IsKhRMap N k S g
  /-- It does not change under isotopy relative to the boundary. -/
  isotopic : ∀ {a b : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a}
    {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b} {S S' : LinkCobordism L M}
    {g : LinkKhR N k L →ₗ[k] LinkKhR N k M},
    S.IsotopicB S' → IsKhRMap N k S g → IsKhRMap N k S' g
  /-- A stack has the composite. -/
  stack : ∀ {a b c : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a}
    {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b} {P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c}
    {S : LinkCobordism L M} {T : LinkCobordism M P}
    {g : LinkKhR N k L →ₗ[k] LinkKhR N k M} {h : LinkKhR N k M →ₗ[k] LinkKhR N k P},
    IsKhRMap N k S g → IsKhRMap N k T h → IsKhRMap N k (S.stack T) (h.comp g)
  /-- A cylinder has the identity. -/
  cylinder : ∀ {a : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a),
    IsKhRMap N k (LinkCobordism.cylinder L) LinearMap.id
  /-- The bidegree. -/
  mem_part : ∀ {a b : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a}
    {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b} {S : LinkCobordism L M}
    {g : LinkKhR N k L →ₗ[k] LinkKhR N k M}, IsKhRMap N k S g →
    ∀ p, ∀ x ∈ LinkKhR.part L p, g x ∈ LinkKhR.part M
      (p + (0, (1 - (N : ℤ)) * AlgebraicTopology.eulerCharacteristic S.surface))

variable {N k}

/-- The map of the track of an isotopy keeps both degrees. -/
theorem HasLinkMaps.map_track_mem_part (hM : HasLinkMaps N k) {a b n : ℕ}
    {A : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a} {B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b}
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {φ : Link.Isotopy L L'}
    {S : LinkCobordism A B} (hS : S.IsTrackOf φ) {g : LinkKhR N k A →ₗ[k] LinkKhR N k B}
    (hg : IsKhRMap N k S g) (p : ℤ × ℤ) (x : LinkKhR N k A) (hx : x ∈ LinkKhR.part A p) :
    g x ∈ LinkKhR.part B p := by
  have h := hM.mem_part hg p x hx
  rwa [Lasagna.GlTwo.eulerCharacteristic_track hS, mul_zero,
    show ((0, 0) : ℤ × ℤ) = 0 from rfl, add_zero] at h

end FloerLinks.Ball

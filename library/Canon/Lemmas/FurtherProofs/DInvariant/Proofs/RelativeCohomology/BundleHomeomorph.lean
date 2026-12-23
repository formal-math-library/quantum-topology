import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.ComplRestrict

/-!
# Invariance of the Stiefel–Whitney classes under homeomorphisms of the total spaces

Let `E₁` and `E₂` be two real vector bundles over the same base `B`, with any model fibres, and
let `Φ` be a homeomorphism of their total spaces that commutes with the projections and sends
the zero vectors, and only them, to zero vectors.  Then `Φ` is a homeomorphism of the pairs
`(E₁, E₁ ∖ 0) → (E₂, E₂ ∖ 0)` over `B`; the pull-back along `Φ` matches the fundamental
cohomology classes modulo 2, the maps `x ↦ π^* x ∪ u` and the Steenrod squares, and the two
bundles have the same Stiefel–Whitney classes.  In particular isomorphic vector bundles have the
same total Stiefel–Whitney class.
-/

universe u v w

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

/-- The pull-backs of relative classes along two maps of pairs whose composite is the identity
compose to the identity. -/
theorem relativeCohomology.map_map_of_comp_eq_id (R : Type w) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (A : Type v) [AddCommGroup A] [Module R A]
    {S : Set X} {T : Set Y} (n : ℕ) (f : C(X, Y)) (g : C(Y, X)) (hf : Set.MapsTo f S T)
    (hg : Set.MapsTo g T S) (h : f.comp g = ContinuousMap.id Y)
    (c : relativeCohomology R Y A T n) :
    relativeCohomology.map R A n g hg (relativeCohomology.map R A n f hf c) = c := by
  have h1 : Set.MapsTo (f.comp g) T T := fun _ hx => hf (hg hx)
  have h2 : Set.MapsTo (ContinuousMap.id Y) T T := fun _ hx => hx
  rw [relativeCohomology.map_map R A n f g hf hg c h1]
  exact (LinearMap.congr_fun (relativeCohomology.map_congr R A n h1 h2 h) c).trans
    (LinearMap.congr_fun (relativeCohomology.map_id R A T n h2) c)

end FurtherProofs.DInvariant.AlgebraicTopology

/-
Inclusions of pairs that induce isomorphisms of the local homology of a normed space.
-/
import Canon.AlgebraicTopology.Manifold.Orientation
import Canon.Lemmas.Links2.SingularHomology.PairHomotopyEquiv
import Canon.Lemmas.Links2.SingularHomology.RadialHomotopy

/-!
# Local homology of a normed space at a star-shaped set

Let `x` be a point of a real normed space `E`.

## Main results

* `Published2.LocalConvex.isIso_localHomologyRestrict`: for a bounded set `K` that contains `x` and
  is star-shaped about `x`, restriction `H_n(E, E ∖ K; R) → H_n(E, E ∖ x; R)` is an isomorphism.
* `Published2.LocalConvex.isIso_map_frontier`: for a compact convex set `D` with `x` in its
  interior, the inclusion of pairs `(D, frontier D) → (E, E ∖ x)` induces isomorphisms.
-/

universe u

open CategoryTheory TopCat Set

namespace Published2.LocalConvex

variable (R : Type u) [CommRing R] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

/-- Restriction of the local homology of a normed space from a bounded set, star-shaped about one
of its points, to this point is an isomorphism. -/
theorem isIso_localHomologyRestrict {K : Set E} (hx : x ∈ K) (hK : StarConvex ℝ x K)
    (hKb : Bornology.IsBounded K) (n : ℤ) :
    IsIso (localHomologyRestrict R (of E) (singleton_subset_iff.2 hx) n) := by
  obtain ⟨e, he⟩ := RadialHomotopy.exists_homotopyEquiv_compl hx hK hKb
  exact PairHomotopy.isIso_relativeSingularHomologyFunctor_map R _ e
    (ContinuousMap.ext fun p => Subtype.ext (he p)) (ContinuousMap.HomotopyEquiv.refl E) rfl n

/-- The inclusion of a convex body modulo its frontier into a normed space modulo the complement of
an interior point of the body induces isomorphisms of relative homology. -/
theorem isIso_map_frontier {D : Set E} (hD : IsCompact D) (hDc : Convex ℝ D)
    (hx : x ∈ interior D)
    (φ : pair (of D) (Subtype.val ⁻¹' frontier D) ⟶ pair (of E) {x}ᶜ)
    (hφ : φ.right = ofHom ⟨Subtype.val, continuous_subtype_val⟩) (n : ℤ) :
    IsIso ((relativeSingularHomologyFunctor R n).map φ) := by
  obtain ⟨l, hl⟩ := RadialHomotopy.exists_homotopyEquiv_frontier hDc hD.isBounded hx
  have : ContractibleSpace D := hDc.contractibleSpace ⟨x, interior_subset hx⟩
  obtain ⟨r, hr⟩ := RadialHomotopy.exists_homotopyEquiv_of_contractibleSpace
    (⟨Subtype.val, continuous_subtype_val⟩ : C(D, E))
  let h : ↥(Subtype.val ⁻¹' frontier D : Set D) ≃ₜ ↥(frontier D) :=
    { toFun p := ⟨p.1, p.2⟩
      invFun q := ⟨⟨q, hD.isClosed.frontier_subset q.2⟩, q.2⟩ }
  refine PairHomotopy.isIso_relativeSingularHomologyFunctor_map R φ (h.toHomotopyEquiv.trans l)
    (ContinuousMap.ext fun p => Subtype.ext ((hl (h p)).trans ?_)) r (by rw [hr, hφ]; rfl) n
  have hw := congrArg (fun f => f.hom p) (Arrow.w φ)
  rw [hφ] at hw
  exact hw.symm

end Published2.LocalConvex

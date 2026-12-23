import Canon.Other.Proofs.Lemmas.Manifold.Planar.Domain
import Canon.Published2.CollaredDomain

/-!
# Planar domains with collared boundary

A planar domain of the proofs is a compact set `D` of the plane with an injective local
diffeomorphism `C : T × ℝ → ℂ` which carries exactly the non-negative levels into `D`, such that `D`
without the level `0` is open.  The published notion asks instead that the level `0` be the frontier
of `D`.  Both conditions are equivalent, so the two notions have the same domains and collars.

## Main definitions

* `Published2.Links.PlanarDomain.equiv`: planar domains are the same as compact domains with
  collared boundary in the plane.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Published2.Links.PlanarDomain

variable {T : Type} [TopologicalSpace T] {M : Type*} [TopologicalSpace M]

/-- For a closed set `D` and a continuous collar `C` with exactly the non-negative levels in `D`,
the level `0` is the frontier of `D` exactly when `D` without this level is open. -/
theorem frontier_compl_eq_iff {D : Set M} {C : T × ℝ → M} (hD : IsClosed D) (hC : Continuous C)
    (hmem : ∀ p, C p ∈ D ↔ 0 ≤ p.2) :
    frontier Dᶜ = C '' (univ ×ˢ {0}) ↔ IsOpen (D \ C '' {p | p.2 = 0}) := by
  have hlevel : (univ ×ˢ {0} : Set (T × ℝ)) = {p | p.2 = 0} := by
    ext p
    simp
  rw [frontier_compl, hlevel]
  refine ⟨fun h ↦ ?_, fun h ↦ Subset.antisymm ?_ ?_⟩
  · rw [← h, self_sdiff_frontier]
    exact isOpen_interior
  · intro x hx
    by_contra hxC
    exact hx.2 (interior_maximal sdiff_subset h ⟨hD.frontier_subset hx, hxC⟩)
  · rintro _ ⟨⟨p, t⟩, rfl : t = 0, rfl⟩
    refine ⟨subset_closure ((hmem _).2 le_rfl), fun hint ↦ ?_⟩
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), C (p, t) ∈ interior D :=
      (hC.comp (Continuous.prodMk_right p)).continuousAt.eventually
        (isOpen_interior.mem_nhds hint)
    obtain ⟨t, ht, htneg⟩ :=
      ((hnear.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    exact (not_le.2 htneg) ((hmem _).1 (interior_subset ht))

variable [ChartedSpace (EuclideanSpace ℝ (Fin 1)) T] [IsManifold (𝓡 1) ∞ T]

/-- **Planar domains are the same as compact domains with collared boundary in the plane**, for
every smooth one-dimensional manifold `T`: the domain and its collar are kept. -/
def equiv : Canon.Manifold.PlanarDomain T ≃ CollaredDomain (𝓡 1) T 𝓘(ℝ, ℂ) ℂ where
  toFun D :=
    { carrier := D.carrier
      collar := D.collarMap
      isCompact_carrier := D.isCompact_carrier
      isBicollarBounding_compl :=
        ⟨D.isLocalDiffeomorph_collarMap, D.injective_collarMap,
          D.isCompact_carrier.isClosed.isOpen_compl,
          (frontier_compl_eq_iff D.isCompact_carrier.isClosed
            D.isLocalDiffeomorph_collarMap.contMDiff.continuous D.mem_carrier_iff).2 D.isOpen_diff,
          fun p t ↦ by rw [mem_compl_iff, D.mem_carrier_iff, not_le]⟩ }
  invFun E :=
    have hmem : ∀ p, E.collar p ∈ E.carrier ↔ 0 ≤ p.2 := fun p ↦ by
      rw [← not_lt, ← E.isBicollarBounding_compl.2.2.2.2 p.1 p.2, mem_compl_iff, not_not]
    ⟨(E.carrier, E.collar), E.isCompact_carrier, E.isBicollarBounding_compl.2.1,
      E.isBicollarBounding_compl.1, hmem,
      (frontier_compl_eq_iff E.isCompact_carrier.isClosed
        E.isBicollarBounding_compl.1.contMDiff.continuous hmem).1
          E.isBicollarBounding_compl.2.2.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The correspondence keeps the domain. -/
theorem carrier_equiv (D : Canon.Manifold.PlanarDomain T) : (equiv D).carrier = D.carrier :=
  rfl

/-- The correspondence keeps the collar. -/
theorem collar_equiv (D : Canon.Manifold.PlanarDomain T) : (equiv D).collar = D.collarMap :=
  rfl

end Published2.Links.PlanarDomain

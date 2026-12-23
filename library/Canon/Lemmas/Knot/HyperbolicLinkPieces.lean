/-
Links of the 3-sphere with a hyperbolic complement: split components and volume.
-/
import Canon.Lemmas.Hyperbolic.RegularVolume
import Canon.Lemmas.Knot.HyperbolicNonSplit
import Canon.Lemmas.Knot.TorusKnotComplement
import Canon.Lemmas.Manifold3.HyperbolicPieces
import Canon.Lemmas.Manifold3.SeifertFibred.Sphere

/-!
# Links with a hyperbolic complement

A link of the 3-sphere whose complement carries a complete hyperbolic structure is non-split, so
its only split component is the link itself.  This file records what that gives for sums over
the split components and for the complement of the sublink of all the components, which is the
complement of the link.

## Main results

* `Knot.Link.finsum_isSplitComponent_eq_of_not_isSplitOn_univ`: a sum over the split components
  of a non-split link has one term, that of the set of all the components.
* `Knot.Link.compl_biUnion_univ_eq`, `Knot.Link.exists_completeStructure_compl_biUnion_univ`,
  `Knot.Link.volume_compl_biUnion_univ`: the complement of the sublink of all the components.
* `Knot.volume_complement_borromeanRings`: the hyperbolic volume of the complement of the
  Borromean rings is `16 Λ(π/4)`.
* `Manifold3.iInf_minimal_tsum_eq_zero_of_homeomorph_sphere`: a space homeomorphic to the
  3-sphere has no hyperbolic piece.
-/

open Metric Set

open scoped Manifold Real ENNReal

/-- A space homeomorphic to the 3-sphere has no hyperbolic piece: the sphere is Seifert fibred
and, being compact and simply connected, carries no complete hyperbolic structure.  So an
infimum over its minimal geometric decompositions of sums over the pieces whose interior carries
a complete hyperbolic structure of finite volume is zero. -/
theorem Manifold3.iInf_minimal_tsum_eq_zero_of_homeomorph_sphere {X : Type*} [TopologicalSpace X]
    (e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ X) (f : Set X → ℝ≥0∞) :
    (⨅ (𝒯 : Set (Set X)) (_ : Minimal IsGeometricDecomposition 𝒯),
      ∑' P : {P : Set X // (∃ x ∉ ⋃₀ 𝒯, P = connectedComponentIn (⋃₀ 𝒯)ᶜ x) ∧
        ∃ S : Hyperbolic.CompleteStructure ↥(P \ TopManifold.boundary 3 X), S.volume < ⊤},
        f P.1) = 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have := Knot.locallyConnectedSpace_sphere
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : ConnectedSpace X := e.surjective.connectedSpace e.continuous
  have : LocallyConnectedSpace X := e.symm.isOpenEmbedding.locallyConnectedSpace
  have hb : TopManifold.boundary 3 X = ∅ := by
    rw [← TopManifold.image_boundary e, TopManifold.boundary_eq_empty_of_chartedSpace,
      image_empty]
  exact iInf_minimal_tsum_eq_zero_of_seifertFibration
    ((nonempty_seifertFibration_congr e).1 nonempty_seifertFibration_sphere)
    (fun P => ∃ S : Hyperbolic.CompleteStructure ↥(P \ TopManifold.boundary 3 X), S.volume < ⊤)
    f (not_exists_completeStructure_univ_diff_of_boundary_eq_empty hb fun S =>
      ((Hyperbolic.CompleteStructure.isEmpty_of_compact_of_simplyConnected _).false
        (S.transport e)).elim)

namespace Knot

namespace Link

variable {n : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)

/-- A non-split link has exactly one split component, the set of all its components: a sum over
the split components is the term of that set. -/
theorem finsum_isSplitComponent_eq_of_not_isSplitOn_univ (h : ¬ L.IsSplitOn univ)
    (F : Set (Fin n) → ℝ) :
    (∑ᶠ (s : Set (Fin n)) (_ : L.IsSplitComponent s), F s) = F univ := by
  have hiff : ∀ s : Set (Fin n), L.IsSplitComponent s ↔ s = univ := fun s =>
    ⟨fun hs => eq_univ_of_univ_subset (hs.2 h (subset_univ s)),
      fun hs => hs ▸ ⟨h, fun t _ _ => subset_univ t⟩⟩
  simp only [hiff]
  exact finsum_mem_singleton (a := (univ : Set (Fin n))) (f := F)

/-- The complement of the sublink of all the components is the complement of the link. -/
theorem compl_biUnion_univ_eq :
    ((⋃ i ∈ (univ : Set (Fin n)), range (L i))ᶜ :
      Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = (L.complement : Set _) := by
  change _ = L.carrierᶜ
  rw [biUnion_univ]
  rfl

/-- A complete hyperbolic structure on the complement of a link is one, of the same volume, on
the complement of the sublink of all the components. -/
theorem exists_completeStructure_compl_biUnion_univ
    (S : Hyperbolic.CompleteStructure ↥L.complement) :
    ∃ S' : Hyperbolic.CompleteStructure ↥(⋃ i ∈ (univ : Set (Fin n)), range (L i))ᶜ,
      S'.volume = S.volume :=
  ⟨S.transport (Homeomorph.setCongr L.compl_biUnion_univ_eq), S.transport_volume _⟩

/-- The hyperbolic volume of the complement of the sublink of all the components is the
hyperbolic volume of the complement of the link. -/
theorem volume_compl_biUnion_univ :
    Hyperbolic.volume ↥(⋃ i ∈ (univ : Set (Fin n)), range (L i))ᶜ =
      Hyperbolic.volume ↥L.complement :=
  Hyperbolic.CompleteStructure.iInf_volume_congr (Homeomorph.setCongr L.compl_biUnion_univ_eq)

end Link

/-- The hyperbolic volume of the complement of the Borromean rings is `16 Λ(π/4)`: the
complement carries a complete hyperbolic structure, and all of them have this volume. -/
theorem volume_complement_borromeanRings :
    Hyperbolic.volume ↥borromeanRings.complement =
      ENNReal.ofReal (16 * Hyperbolic.lobachevsky (π / 4)) := by
  obtain ⟨S, -⟩ := exists_completeStructure_complement_borromeanRings_volume_eq
  have : Nonempty (Hyperbolic.CompleteStructure ↥borromeanRings.complement) := ⟨S⟩
  unfold Hyperbolic.volume
  simp only [volume_eq_of_completeStructure_complement_borromeanRings]
  exact iInf_const

end Knot

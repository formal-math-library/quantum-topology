import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.ChainsRigidity
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.TwistTransport
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Twists
import Canon.Surface.Wajnryb.Proofs.ChainsCarry

/-!
# Transport along homeomorphisms of closed oriented surfaces

An orientation-preserving homeomorphism `h : S → S'` of closed oriented surfaces carries the
left-handed Dehn twist about a curve to that about the image curve, under the conjugation
`Surface.homeoModEquiv`.  For genus at least two two configurations of a chain with a chain
neighbourhood are carried onto one another, so the twists of the one go to those of the other.

## Main results

* `FurtherProofs.DInvariant.Surface.IsWajnrybNeighbourhood.image`: configurations are carried by
  homeomorphisms.
* `FurtherProofs.DInvariant.Surface.ClosedOriented.exists_homeomorph_configuration`,
  `FurtherProofs.DInvariant.Surface.ClosedOriented.exists_homeoModEquiv_configuration`:
  configurations of two surfaces. -/

open Set Function Topology

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [TopologicalSpace S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] [T2Space S'] {g : ℕ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] [T2Space S'] in
/-- A homeomorphism carries regular neighbourhoods to regular neighbourhoods. -/
theorem IsRegularNeighbourhood.image_homeomorph {N K : Set S} (hN : IsRegularNeighbourhood N K)
    (h : S ≃ₜ S') : IsRegularNeighbourhood (h '' N) (h '' K) := by
  obtain ⟨hc, hK, hcl, ⟨n, b, hb, hd, hf⟩, ⟨r, hr, ⟨H⟩⟩, hp⟩ := hN
  refine ⟨hc.image h.continuous, (image_mono hK).trans (h.image_interior N).subset, ?_,
    ⟨n, fun i => h '' b i, fun i => (hb i).image h.isEmbedding,
      fun i j hij => (disjoint_image_iff h.injective).2 (hd hij), ?_⟩, ?_,
    forall_mem_image.2 fun x hx => (isPlanarAt_homeomorph_iff h).2 (hp x hx)⟩
  · rw [← h.image_interior, ← h.image_closure, hcl]
  · rw [← h.image_frontier, hf, image_iUnion]
  · let e : N ≃ₜ h '' N := h.image N
    refine ⟨⟨fun y => e (r (e.symm y)), by fun_prop⟩,
      fun y => ⟨_, hr (e.symm y), rfl⟩, ⟨{
        toFun := fun p => e (H (p.1, e.symm p.2))
        continuous_toFun := by fun_prop
        map_zero_left := fun y => by simp
        map_one_left := fun y => by simp
        prop' := fun t y hy => ?_ }⟩⟩
    obtain ⟨z, hz, hzy⟩ := hy
    have hz' : e.symm y ∈ (Subtype.val ⁻¹' K : Set N) := by
      show ((e.symm y : N) : S) ∈ K
      rwa [show ((e.symm y : N) : S) = h.symm (y : S') from rfl, ← hzy, h.symm_apply_apply]
    show e (H (t, e.symm y)) = y
    rw [H.eq_fst t hz']
    simp

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] [T2Space S'] in
/-- A homeomorphism carries chain neighbourhoods to chain neighbourhoods. -/
theorem IsWajnrybNeighbourhood.image {c : ℕ → Set S} {d N : Set S}
    (hN : IsWajnrybNeighbourhood g c d N) (h : S ≃ₜ S') :
    IsWajnrybNeighbourhood g (fun i => h '' c i) (h '' d) (h '' N) where
  isCurveChain := by
    have key : ∀ k, ![h '' c 1, h '' c 2, h '' c 3] k = h '' ![c 1, c 2, c 3] k := fun k => by
      fin_cases k <;> rfl
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
    · rw [key]; exact (hN.isCurveChain.isSimpleClosedCurve i).image h.isEmbedding
    · rw [key, key]; exact (crossOnce_image_homeomorph h).2 (hN.isCurveChain.crossOnce i j hij)
    · rw [key, key]; exact (disjoint_image_iff h.injective).2 (hN.isCurveChain.disjoint i j hij)
  isRegularNeighbourhood := by
    simpa only [image_union] using hN.isRegularNeighbourhood.image_homeomorph h
  isOfType := hN.isOfType.of_homeomorph (h.image N)
  isSimpleClosedCurve_fst := hN.isSimpleClosedCurve_fst.image h.isEmbedding
  isSimpleClosedCurve_snd := hN.isSimpleClosedCurve_snd.image h.isEmbedding
  disjoint_boundary := (disjoint_image_iff h.injective).2 hN.disjoint_boundary
  frontier_eq := by rw [← h.image_frontier, hN.frontier_eq, image_union]
  disjoint_later i h5 hi := (disjoint_image_iff h.injective).2 (hN.disjoint_later i h5 hi)
  arc := by
    obtain ⟨e⟩ := hN.arc
    rw [← image_inter h.injective]
    exact ⟨(h.image (N ∩ c 4)).symm.trans e⟩
  crossOnce_arc := by
    rw [← image_inter h.injective]
    exact (crossOnce_image_homeomorph h).2 hN.crossOnce_arc
  crossOnce_zero := (crossOnce_image_homeomorph h).2 hN.crossOnce_zero
  crossOnce_other := (crossOnce_image_homeomorph h).2 hN.crossOnce_other

/-- Configurations of a chain with a chain neighbourhood on two surfaces are carried onto one
another: the chain exactly, the two circles up to isotopy. -/
theorem ClosedOriented.exists_homeomorph_configuration (Sg : ClosedOriented S g)
    (Sg' : ClosedOriented S' g) (hg : 2 ≤ g) {c : ℕ → Set S} {d N : Set S} {c' : ℕ → Set S'}
    {d' N' : Set S'} (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1))
    (hN : IsWajnrybNeighbourhood g c d N) (hc' : IsCurveChain fun i : Fin (2 * g) => c' (i + 1))
    (hN' : IsWajnrybNeighbourhood g c' d' N') :
    ∃ h : S ≃ₜ S', Sg.orientation.HomeomorphPreserves Sg'.orientation h ∧
      (∀ i, 1 ≤ i → i ≤ 2 * g → h '' c i = c' i) ∧
      IsotopicWithCompactSupport (h '' c 0) (c' 0) ∧ IsotopicWithCompactSupport (h '' d) d' := by
  obtain ⟨h, hh, him⟩ := Sg.exists_homeomorph_chain Sg' (by omega) hc hc'
  have hc'' : IsCurveChain fun i : Fin (2 * g) => h '' c (i + 1) := by
    rwa [show (fun i : Fin (2 * g) => h '' c (i + 1)) = fun i : Fin (2 * g) => c' (i + 1) from
      funext fun i => him _ (by omega) (by omega)]
  obtain ⟨k, hk, h0, hd⟩ :=
    Sg'.exists_homeoGroup_chainNeighbourhood hg hc'' hc' (hN.image h) hN'
  refine ⟨h.trans k, hh.trans_of_isInteriorPoint k.2.1 fun _ _ =>
    BoundarylessManifold.isInteriorPoint, fun i h1 hi => ?_, ?_, ?_⟩
  · rw [show ⇑(h.trans (k : S' ≃ₜ S')) = (k : S' ≃ₜ S') ∘ h from rfl, image_comp]
    exact hk i h1 hi
  · rwa [show ⇑(h.trans (k : S' ≃ₜ S')) = (k : S' ≃ₜ S') ∘ h from rfl, image_comp]
  · rwa [show ⇑(h.trans (k : S' ≃ₜ S')) = (k : S' ≃ₜ S') ∘ h from rfl, image_comp]

/-- An isomorphism of mapping class groups carrying the twists of one configuration to those of
the other. -/
theorem ClosedOriented.exists_homeoModEquiv_configuration (Sg : ClosedOriented S g)
    (Sg' : ClosedOriented S' g) (hg : 2 ≤ g) {c : ℕ → Set S} {d N : Set S} {c' : ℕ → Set S'}
    {d' N' : Set S'} (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1))
    (hN : IsWajnrybNeighbourhood g c d N) (hc' : IsCurveChain fun i : Fin (2 * g) => c' (i + 1))
    (hN' : IsWajnrybNeighbourhood g c' d' N') :
    ∃ E : HomeoMod Sg.orientation (∅ : Set S) ≃* HomeoMod Sg'.orientation (∅ : Set S'),
      (∀ i, i ≤ 2 * g → ∀ T T', IsLeftDehnTwist Sg.orientation (c i) T →
        IsLeftDehnTwist Sg'.orientation (c' i) T' → E T = T') ∧
      ∀ T T', IsLeftDehnTwist Sg.orientation d T → IsLeftDehnTwist Sg'.orientation d' T' →
        E T = T' := by
  have := Sg'.isOfType.compactSpace
  obtain ⟨h, hh, him, h0, hd⟩ := Sg.exists_homeomorph_configuration Sg' hg hc hN hc' hN'
  refine ⟨homeoModEquiv hh, fun i hi T T' hT hT' => ?_,
    fun T T' hT hT' => (hT.transport hh).eq_of_isotopic hT' hd⟩
  refine (hT.transport hh).eq_of_isotopic hT' ?_
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact h0
  · rw [him i hpos hi]
    exact .refl _

end FurtherProofs.DInvariant.Surface

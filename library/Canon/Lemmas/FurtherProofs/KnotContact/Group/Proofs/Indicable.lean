/-
Fundamental groups of immersed irreducible 3-manifolds with boundary are locally indicable.
-/
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FundamentalGroup.NullhomotopicMap
import Canon.Lemmas.GroupTheory.TreeSpelling.LocallyIndicable
import Canon.Lemmas.FurtherProofs.KnotContact.Group.Proofs.Tower
import Canon.Lemmas.FurtherProofs.KnotContact.Group.LoopComplex

/-!
# Irreducible 3-manifolds with locally indicable fundamental group

A finitely generated subgroup of the fundamental group without homomorphisms to the integers comes
from a compact complex on which maps to the circle have arguments, so it is trivial.

## Main results

* `Manifold3.isLocallyIndicable_fundamentalGroup`
-/

open Set Topology Metric TopManifold Filter

namespace Manifold3

/-- Over small balls of one size around the points of a compact space the immersion has
sections. -/
theorem exists_radius_section {M K : Type*} [TopologicalSpace M] [TopologicalSpace K]
    [CompactSpace K] {δ : M → EuclideanSpace ℝ (Fin 3)} (hδ : IsLocalHomeomorph δ) (f : C(K, M)) :
    ∃ r > 0, ∀ k, ∃ σ : EuclideanSpace ℝ (Fin 3) → M, ContinuousOn σ (closedBall (δ (f k)) r) ∧
      σ (δ (f k)) = f k ∧ ∀ y ∈ closedBall (δ (f k)) r, δ (σ y) = y := by
  suffices h : ∃ r > 0, ∀ k ∈ (univ : Set K), ∃ σ : EuclideanSpace ℝ (Fin 3) → M,
      ContinuousOn σ (closedBall (δ (f k)) r) ∧ σ (δ (f k)) = f k ∧
        ∀ y ∈ closedBall (δ (f k)) r, δ (σ y) = y from
    h.imp fun r h => ⟨h.1, fun k => h.2 k (mem_univ k)⟩
  refine isCompact_univ.induction_on ⟨1, one_pos, fun k hk => hk.elim⟩
    (fun s t hst ⟨r, hr, h⟩ => ⟨r, hr, fun k hk => h k (hst hk)⟩) ?_ fun k _ => ?_
  · rintro s t ⟨r, hr, h⟩ ⟨r', hr', h'⟩
    refine ⟨min r r', lt_min hr hr', fun k hk => ?_⟩
    obtain ⟨σ, h1, h2, h3⟩ | ⟨σ, h1, h2, h3⟩ := hk.imp (h k) (h' k)
    · exact ⟨σ, h1.mono (closedBall_subset_closedBall (min_le_left _ _)), h2, fun y hy =>
        h3 y (closedBall_subset_closedBall (min_le_left _ _) hy)⟩
    · exact ⟨σ, h1.mono (closedBall_subset_closedBall (min_le_right _ _)), h2, fun y hy =>
        h3 y (closedBall_subset_closedBall (min_le_right _ _) hy)⟩
  · obtain ⟨e, he, hδe⟩ := hδ (f k)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source he)
    have hU : (f ⁻¹' e.source) ∩ (fun x => δ (f x)) ⁻¹' ball (δ (f k)) (ε / 2) ∈ 𝓝 k :=
      inter_mem (f.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he))
        ((hδ.continuous.comp f.continuous).continuousAt.preimage_mem_nhds
          (ball_mem_nhds _ (half_pos hε)))
    refine ⟨_, mem_nhdsWithin_of_mem_nhds hU, ε / 3, by positivity, fun x hx => ?_⟩
    have hsub : closedBall (δ (f x)) (ε / 3) ⊆ e.target := fun y hy => hb <| by
      have h1 : dist (δ (f x)) (δ (f k)) < ε / 2 := hx.2
      have h2 : dist y (δ (f x)) ≤ ε / 3 := hy
      rw [mem_ball, ← congrFun hδe]
      linarith [dist_triangle y (δ (f x)) (δ (f k))]
    refine ⟨e.symm, e.continuousOn_symm.mono hsub, ?_, fun y hy => ?_⟩
    · rw [congrFun hδe, e.left_inv hx.1]
    · rw [congrFun hδe, e.right_inv (hsub hy)]

/-- **Local indicability.**  The fundamental group of a compact irreducible 3-manifold with boundary
that is immersed in `ℝ³` is locally indicable. -/
theorem isLocallyIndicable_fundamentalGroup {N : Type} [TopologicalSpace N] [CompactSpace N]
    [ConnectedSpace N] (hor : Canon.IsOrientableManifold 3 N) (hirr : IsIrreducible N)
    (hbd : (boundary 3 N).Nonempty) {δ : N → EuclideanSpace ℝ (Fin 3)}
    (hδ : IsLocalHomeomorphOn δ (boundary 3 N)ᶜ) (x : N) :
    TreeSpelling.IsLocallyIndicable (FundamentalGroup N x) := by
  intro H hfg hne
  by_contra! h
  obtain ⟨K, _, k, f, rfl, _, _, _, hK, hH⟩ := exists_map_hasArguments x H hfg h
  refine hne (eq_bot_iff.2 (hH.trans ?_))
  rintro _ ⟨g, rfl⟩
  refine Subgroup.mem_bot.2 ((FundamentalGroup.mapOfEq_rfl_apply f g).trans
    (FundamentalGroup.map_eq_one_of_nullhomotopic f ?_ k g))
  -- push the map off the boundary
  have hN : IsTopologicalManifold 3 N := .ofOther hor.1
  obtain ⟨G, hG0, hG1, -⟩ := exists_push_fixing hN isCompact_empty (empty_disjoint _)
  let f₁ : C(K, N) := ⟨fun k => G (f k, 1), by fun_prop⟩
  have hf₁ : f.Homotopic f₁ := ⟨⟨⟨fun p => G (f p.2, p.1), by fun_prop⟩, fun k => hG0 _,
    fun k => rfl⟩⟩
  suffices f₁.Nullhomotopic from this.imp fun y hy => hf₁.trans hy
  obtain ⟨M, _, π, f', _, _, hπ, hπb, hπf, hirr', hM, -⟩ :=
    exists_cover_of_map hK hor hirr hbd f₁ fun k => hG1 _
  have hδ' : IsLocalHomeomorph fun m => δ (π m) := isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2
    (hδ.comp hπ.isLocalHomeomorphOn fun m _ => hπb m)
  -- balls around finitely many points
  obtain ⟨r, hr, hsec⟩ := exists_radius_section hδ' f'
  choose σ hσc hσf hσδ using hsec
  set ρ : K → EuclideanSpace ℝ (Fin 3) := fun k => δ (π (f' k)) with hρ
  have hρc : Continuous ρ := hδ'.continuous.comp f'.continuous
  have hO : ∀ k, ∃ O : Set K, IsOpen O ∧ IsPreconnected O ∧ k ∈ O ∧
      ∀ x ∈ O, ρ x ∈ closedBall (ρ k) (r / 2) := fun k => by
    obtain ⟨O, hOρ, hO, hk, hOc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
      inferInstance k _ (hρc.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ (half_pos hr)))
    exact ⟨O, hO, hOc.isPreconnected, hk, fun x hx => hOρ hx⟩
  choose O hOo hOc hkO hOr using hO
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hOo fun k _ => mem_iUnion.2 ⟨k, hkO k⟩
  have hf' := nullhomotopic_of_isBallLift hK (fun a : t => a.1) ρ (half_pos hr).le
    (fun k => by
      obtain ⟨a, ha, hk⟩ := mem_iUnion₂.1 (ht (mem_univ k))
      exact ⟨⟨a, ha⟩, O a, hOc a, hkO a, hk, hOr a⟩) _ M _ hδ' hirr' hM f' (fun k => rfl) r
    (half_lt_self hr) (fun a => σ a) ⟨fun a => hσc a, fun a y hy => hσδ a y hy⟩
    (fun a => hσf a) rfl
  rw [show f₁ = π.comp f' from ContinuousMap.ext fun k => (hπf k).symm]
  exact hf'.comp_right π

end Manifold3

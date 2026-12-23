/-
Fragmentation of the motion of a simple diagram on a space that need not be compact.
-/
import Canon.Lemmas.MarkedSurface.Moves.Fragmentation
import Canon.Lemmas.FurtherNotions.OpenSurface.CrosscutMoves
import Canon.Lemmas.FurtherNotions.OpenSurface.Isotopy

/-!
# Fragmentation on a space that need not be compact

On a compact space an isotopy moves a simple diagram by one homeomorphism supported near the marked
points followed by finitely many crosscut moves (`MarkedSurface.exists_chain_isCrosscutMove`).  This
file deduces the same for a locally compact, locally connected Hausdorff space.  The isotopy extends
to the one-point compactification, in which the point at infinity is one more marked point.  There
the homeomorphism keeps a union of connected neighbourhoods of the other marked points, and what it
does near infinity does not move the diagram.

* `FurtherNotions.OpenSurface.exists_chain_isCrosscutMove`: the fragmentation.
-/

open Set Topology MarkedSurface OnePoint

namespace FurtherNotions.OpenSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- The points of a finite subset of an open set of a locally compact, locally connected space have
connected open neighbourhoods that lie in one compact subset of the open set. -/
theorem exists_isOpen_union_connected [LocallyCompactSpace S] [LocallyConnectedSpace S]
    (hM : M.Finite) {W : Set S} (hW : IsOpen W) (hMW : M ⊆ W) :
    ∃ (V : S → Set S) (K : Set S), IsCompact K ∧ K ⊆ W ∧
      ∀ p ∈ M, IsOpen (V p) ∧ p ∈ V p ∧ IsPreconnected (V p) ∧ V p ⊆ K := by
  have h : ∀ p, ∃ V K : Set S, p ∈ M → IsCompact K ∧ K ⊆ W ∧
      IsOpen V ∧ p ∈ V ∧ IsPreconnected V ∧ V ⊆ K := fun p => by
    by_cases hp : p ∈ M
    · obtain ⟨K, hK, hKW, hKc⟩ := LocallyCompactSpace.local_compact_nhds p W (hW.mem_nhds (hMW hp))
      obtain ⟨V, ⟨hVo, hpV, hVc⟩, hVK⟩ :=
        (LocallyConnectedSpace.open_connected_basis p).mem_iff.1 hK
      exact ⟨V, K, fun _ => ⟨hKc, hKW, hVo, hpV, hVc.isPreconnected, hVK⟩⟩
    · exact ⟨∅, ∅, fun h => absurd h hp⟩
  choose V K h using h
  exact ⟨V, ⋃ p ∈ M, K p, hM.isCompact_biUnion fun p hp => (h p hp).1,
    iUnion₂_subset fun p hp => (h p hp).2.1, fun p hp => ⟨(h p hp).2.2.1, (h p hp).2.2.2.1,
      (h p hp).2.2.2.2.1, (h p hp).2.2.2.2.2.trans (subset_biUnion_of_mem (u := K) hp)⟩⟩

/-- **Fragmentation of the motion of a simple diagram** on a space that need not be compact.  Let
`L` be a simple diagram of a locally compact, locally connected Hausdorff space `S` with the finite
set `M` of marked points, `h` an isotopy of `S` which starts at the identity and fixes the marked
points, and `W` an open set containing `M`.  Then `h 1 '' L` is reached from `L` by one
homeomorphism `G` which fixes the marked points and is supported in a compact subset of `W`,
followed by finitely many crosscut moves. -/
theorem exists_chain_isCrosscutMove [T2Space S] [LocallyCompactSpace S] [LocallyConnectedSpace S]
    (hM : M.Finite) {L : Set S} (hL : IsSimpleDiagram M L) (h : unitInterval → S ≃ₜ S)
    (hc : Continuous fun x : unitInterval × S => h x.1 x.2) (h0 : h 0 = Homeomorph.refl S)
    (hfix : ∀ t, ∀ x ∈ M, h t x = x) {W : Set S} (hW : IsOpen W) (hMW : M ⊆ W) :
    ∃ (G : S ≃ₜ S) (n : ℕ) (Λ : ℕ → Set S), (∀ x ∈ M, G x = x) ∧
      (∃ A : Set S, IsCompact A ∧ A ⊆ W ∧ ∀ x, x ∉ A → G x = x) ∧
      Λ 0 = G '' L ∧ Λ n = h 1 '' L ∧ ∀ i < n, ∃ B C, IsCrosscutMove M B C (Λ i) (Λ (i + 1)) := by
  have hj : IsOpenEmbedding ((↑) : S → OnePoint S) := isOpenEmbedding_coe
  obtain ⟨V, K, hK, hKW, hV⟩ := exists_isOpen_union_connected hM hW hMW
  let U : Set S := ⋃ p ∈ M, V p
  have hU : IsOpen U := isOpen_biUnion fun p hp => (hV p hp).1
  have hMU : M ⊆ U := fun p hp => mem_biUnion hp (hV p hp).2.1
  have hUK : U ⊆ K := iUnion₂_subset fun p hp => (hV p hp).2.2.2
  -- the marked points of the compactification
  let M' : Set (OnePoint S) := insert ∞ ((↑) '' M)
  have hM' : ((↑) : S → OnePoint S) ⁻¹' M' = M := by
    ext x
    simp [M']
  -- a neighbourhood of the point at infinity off the diagram
  let N : Set (OnePoint S) := ((↑) '' (K ∪ L))ᶜ
  have hN : IsOpen N := ((hK.union hL.1.1).image continuous_coe).isClosed.isOpen_compl
  have hUN : Disjoint ((↑) '' U : Set (OnePoint S)) N :=
    disjoint_compl_right.mono_left (image_mono (hUK.trans subset_union_left))
  obtain ⟨g, n, Λ, hgM, ⟨A, hA, hAW, hgA⟩, hΛ0, hΛn, hΛ⟩ :=
    MarkedSurface.exists_chain_isCrosscutMove (M := M') ((hM.image _).insert ∞)
      ((isSimpleDiagram_image_iff hj).2 (hM'.symm ▸ hL)) (fun t => (h t).onePointCongr)
      (continuous_onePointCongr h hc) (by
        ext x
        induction x using OnePoint.rec with
        | coe x => simp [h0]
        | infty => rfl)
      (by
        rintro t _ (rfl | ⟨x, hx, rfl⟩)
        · rfl
        · simp [hfix t x hx])
      (W := (↑) '' U ∪ N) ((hj.isOpenMap U hU).union hN) (by
        rintro _ (rfl | ⟨x, hx, rfl⟩)
        · exact Or.inr infty_notMem_image_coe
        · exact Or.inl ⟨x, hMU hx, rfl⟩)
  -- the homeomorphism keeps the part around the marked points
  have hmaps : ∀ g : OnePoint S ≃ₜ OnePoint S, (∀ x ∈ M', g x = x) → (∀ x, x ∉ A → g x = x) →
      ∀ x ∈ U, g x ∈ ((↑) '' U : Set (OnePoint S)) := by
    intro g hgM hgA x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
    have hsub : g '' ((↑) '' V p) ⊆ (↑) '' U ∪ N := by
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      by_contra hgy
      have h1 : g (g y) = g y := hgA _ fun h => hgy (hAW h)
      exact hgy (Or.inl ⟨y, mem_biUnion hp hy, (g.injective h1).symm⟩)
    refine (((hV p hp).2.2.1.image _ continuous_coe.continuousOn).image g
      g.continuous.continuousOn).subset_left_of_subset_union (hj.isOpenMap U hU) hN hUN hsub
      ⟨p, ⟨p, ⟨p, (hV p hp).2.1, rfl⟩, hgM p (Or.inr ⟨p, hp, rfl⟩)⟩, p, hMU hp, rfl⟩
      (mem_image_of_mem g (mem_image_of_mem _ hxp))
  have hgM' : ∀ x ∈ M', g.symm x = x := fun x hx => by rw [g.symm_apply_eq, hgM x hx]
  have hgA' : ∀ x, x ∉ A → g.symm x = x := fun x hx => by rw [g.symm_apply_eq, hgA x hx]
  have hAN : A \ N ⊆ (↑) '' U := fun x hx => (hAW hx.1).resolve_right hx.2
  have hCU : ((↑) ⁻¹' (A \ N) : Set S) ⊆ U := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := hAN hx
    exact hj.injective hyx ▸ hy
  have hC : IsCompact ((↑) ⁻¹' (A \ N) : Set S) :=
    hj.isInducing.isCompact_preimage' (hA.diff hN) (hAN.trans (image_subset_range _ _))
  obtain ⟨G, hGU, hGC⟩ := exists_homeomorph_of_mapsTo hj g hU hC hCU (hmaps g hgM hgA)
    (hmaps g.symm hgM' hgA') fun x hx hxC => hgA x fun hxA =>
      hxC ⟨hxA, disjoint_left.1 hUN ⟨x, hx, rfl⟩⟩
  refine ⟨G, n, fun i => (↑) ⁻¹' Λ i, fun x hx => hj.injective ?_,
    ⟨_, hC, hCU.trans (hUK.trans hKW), hGC⟩, ?_, ?_, fun i hi => ?_⟩
  · rw [hGU x (hMU hx), hgM x (Or.inr ⟨x, hx, rfl⟩)]
  · have h1 : ∀ x ∈ L, g x = G x := fun x hx => by
      by_cases hxU : x ∈ U
      · exact (hGU x hxU).symm
      · rw [hGC x fun h => hxU (hCU h)]
        refine hgA x fun hxA => ?_
        rcases hAW hxA with ⟨y, hy, hyx⟩ | hxN
        · exact hxU (hj.injective hyx ▸ hy)
        · exact hxN ⟨x, Or.inr hx, rfl⟩
    beta_reduce
    rw [hΛ0, image_image, image_congr h1, ← image_image, preimage_image_eq _ hj.injective]
  · beta_reduce
    rw [hΛn, image_image]
    simp only [Homeomorph.onePointCongr_apply, OnePoint.map_some]
    rw [← image_image, preimage_image_eq _ hj.injective]
  · obtain ⟨B, C, hBC⟩ := hΛ i hi
    refine ⟨_, _, hM' ▸ isCrosscutMove_preimage hj hBC fun x hx => ?_⟩
    rw [← compl_infty]
    rintro rfl
    exact disjoint_left.1 hBC.disjoint hx (mem_insert _ _)

end FurtherNotions.OpenSurface

import Canon.Lemmas.BordismPresentation.Generation.Handle.DiscSquash
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn

/-!
# Closed tubes and open tubes

An embedding of the product of a compact manifold and the closed unit ball of a Euclidean space,
with a smooth extension, is the restriction of an embedding of the product with the whole space:
a neighbourhood of the closed ball is the image of the space under an embedding that fixes the
closed ball.

## Main results

* `Published2.Links.HandleCalculus.exists_openTube`: a closed tube is the unit part of an open one.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.HandleCalculus

/-- **A closed tube is the unit part of an open one.**  A map on the product of a compact manifold
and a Euclidean space which is a local diffeomorphism at the points over the closed unit ball, and
injective on them, agrees there with an injective local diffeomorphism of the whole product. -/
theorem exists_openTube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {K : Type*}
    [TopologicalSpace K] [ChartedSpace H' K] [CompactSpace K] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : K × V → M}
    (hloc : ∀ p ∈ (univ : Set K) ×ˢ closedBall (0 : V) 1,
      IsLocalDiffeomorphAt (J.prod 𝓘(ℝ, V)) I ∞ F p)
    (hinj : InjOn F ((univ : Set K) ×ˢ closedBall (0 : V) 1)) :
    ∃ G : K × V → M, IsLocalDiffeomorph (J.prod 𝓘(ℝ, V)) I ∞ G ∧ Injective G ∧
      EqOn G F ((univ : Set K) ×ˢ closedBall (0 : V) 1) := by
  have hO : IsOpen {p | IsLocalDiffeomorphAt (J.prod 𝓘(ℝ, V)) I ∞ F p} :=
    isOpen_iff_mem_nhds.2 fun p ⟨Φ, hp, hΦ⟩ =>
      mem_of_superset (Φ.open_source.mem_nhds hp) fun _ hq => ⟨Φ, hq, hΦ⟩
  have hc : IsCompact ((univ : Set K) ×ˢ closedBall (0 : V) 1) :=
    isCompact_univ.prod (isCompact_closedBall 0 1)
  obtain ⟨t, ht, htinj⟩ := hinj.exists_mem_nhdsSet hc
    (fun p hp => (hloc p hp).contMDiffAt.continuousAt) fun p hp => (hloc p hp).exists_injOn
  obtain ⟨O, hOo, hsO, hOt⟩ :=
    mem_nhdsSet_iff_exists.1 (inter_mem ht (hO.mem_nhdsSet.2 hloc))
  obtain ⟨u, v, -, hv, hu, hbv, huv⟩ :=
    generalized_tube_lemma isCompact_univ (isCompact_closedBall (0 : V) 1) hOo hsO
  obtain ⟨δ, hδ, hδv⟩ := (isCompact_closedBall (0 : V) 1).exists_thickening_subset_open hv hbv
  rw [thickening_closedBall hδ zero_le_one] at hδv
  obtain ⟨r, hr, hri, hrδ, hr1⟩ := BordismPresentation.Handle.exists_squash V
    (show 1 < (δ + 1) ^ 2 by nlinarith)
  have hmem : ∀ p : K × V,
      (p.1, r p.2) ∈ t ∩ {p | IsLocalDiffeomorphAt (J.prod 𝓘(ℝ, V)) I ∞ F p} :=
    fun p => hOt (huv ⟨hu (mem_univ _), hδv (mem_ball_zero_iff.2
      (lt_of_pow_lt_pow_left₀ 2 (by positivity) (hrδ _)))⟩)
  refine ⟨fun p => F (p.1, r p.2), fun p => ?_, fun p q h => ?_, fun p hp => ?_⟩
  · exact IsLocalDiffeomorphAt.comp I M
      (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl J K ∞).isLocalDiffeomorph p.1) (hr p.2))
      (hmem p).2
  · have h' := Prod.ext_iff.1 (htinj (hmem p).1 (hmem q).1 h)
    exact Prod.ext h'.1 (hri h'.2)
  · show F (p.1, r p.2) = F p
    rw [hr1 _ (mem_closedBall_zero_iff.1 hp.2)]

end Published2.Links.HandleCalculus

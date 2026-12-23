/-
Lemmas on embeddings of a neighbourhood of a set of an oriented manifold.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Published2.GraphsIn.Embedding

/-!
# Embeddings near a set

## Main results

* `Published2.GraphsIn.EmbedsNear.mono`, `Published2.GraphsIn.EmbedsNear.comp`: subsets and
  composites.
* `Published2.GraphsIn.EmbedsNear.piecewise`: two embeddings with disjoint domains and disjoint
  images form one.
-/

namespace Published2.GraphsIn

open Set
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
  [IsManifold I'' ∞ M'']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {o'' : Manifold.Orientation I'' M''} {f f' : M → M'} {g : M' → M''} {K L : Set M}

/-- A map that embeds a neighbourhood of a set embeds one of each of its subsets. -/
theorem EmbedsNear.mono (h : EmbedsNear o o' f K) (hL : L ⊆ K) : EmbedsNear o o' f L := by
  obtain ⟨U, hU, hK, hf⟩ := h
  exact ⟨U, hU, hL.trans hK, hf⟩

/-- A map that embeds a neighbourhood of a set is differentiable at its points. -/
theorem EmbedsNear.mdifferentiableAt (h : EmbedsNear o o' f K) {p : M} (hp : p ∈ K) :
    MDifferentiableAt I I' f p := by
  obtain ⟨U, hU, hK, hf, -⟩ := h
  exact (hf.contMDiffAt (hU.mem_nhds (hK hp))).mdifferentiableAt (by simp)

/-- Embeddings of neighbourhoods are composed. -/
theorem EmbedsNear.comp (hg : EmbedsNear o' o'' g (f '' K)) (hf : EmbedsNear o o' f K) :
    EmbedsNear o o'' (g ∘ f) K := by
  obtain ⟨V, hV, hKV, hg, hgi, hgo⟩ := hg
  obtain ⟨U, hU, hK, hf, hfi, hfo⟩ := hf
  refine ⟨U ∩ f ⁻¹' V, hf.continuousOn.isOpen_inter_preimage hU hV,
    fun p hp => ⟨hK hp, hKV (mem_image_of_mem f hp)⟩, hg.comp (hf.mono inter_subset_left)
      inter_subset_right, hgi.comp (hfi.mono inter_subset_left) inter_subset_right,
    fun p hp => (hgo _ hp.2).comp (hfo p hp.1) ?_ ?_⟩
  · exact (hg.contMDiffAt (hV.mem_nhds hp.2)).mdifferentiableAt (by simp)
  · exact (hf.contMDiffAt (hU.mem_nhds hp.1)).mdifferentiableAt (by simp)

/-- The map that agrees with `f` on an open set `W` and with `f'` off it embeds a neighbourhood of
the union of a part `K` of `W` and a part `L` of the interior of the complement, when `f` embeds one
of `K` and `f'` one of `L` and the images of `K` and `L` have disjoint neighbourhoods. -/
theorem EmbedsNear.piecewise (hf : EmbedsNear o o' f K) (hf' : EmbedsNear o o' f' L) {W W' : Set M}
    [DecidablePred (· ∈ W)] (hW : IsOpen W) (hW' : IsOpen W') (hd : Disjoint W W') (hK : K ⊆ W)
    (hL : L ⊆ W') (hn : SeparatedNhds (f '' K) (f' '' L)) :
    EmbedsNear o o' (W.piecewise f f') (K ∪ L) := by
  obtain ⟨V, V', hV, hV', hKV, hLV, hVd⟩ := hn
  obtain ⟨U, hU, hKU, hfs, hfi, hfo⟩ := hf
  obtain ⟨U', hU', hLU, hfs', hfi', hfo'⟩ := hf'
  have h1 : IsOpen (W ∩ (U ∩ f ⁻¹' V)) :=
    hW.inter (hfs.continuousOn.isOpen_inter_preimage hU hV)
  have h2 : IsOpen (W' ∩ (U' ∩ f' ⁻¹' V')) :=
    hW'.inter (hfs'.continuousOn.isOpen_inter_preimage hU' hV')
  have e1 : ∀ p ∈ W, W.piecewise f f' =ᶠ[𝓝 p] f := fun p hp =>
    Filter.eventually_of_mem (hW.mem_nhds hp) fun q hq => piecewise_eq_of_mem _ _ _ hq
  have e2 : ∀ p ∈ W', W.piecewise f f' =ᶠ[𝓝 p] f' := fun p hp =>
    Filter.eventually_of_mem (hW'.mem_nhds hp) fun q hq =>
      piecewise_eq_of_notMem _ _ _ (disjoint_right.1 hd hq)
  refine ⟨W ∩ (U ∩ f ⁻¹' V) ∪ W' ∩ (U' ∩ f' ⁻¹' V'), h1.union h2, ?_, ?_, ?_, ?_⟩
  · exact union_subset_union (fun p hp => ⟨hK hp, hKU hp, hKV (mem_image_of_mem f hp)⟩)
      fun p hp => ⟨hL hp, hLU hp, hLV (mem_image_of_mem f' hp)⟩
  · rintro p (hp | hp)
    · exact ((hfs.contMDiffAt (hU.mem_nhds hp.2.1)).congr_of_eventuallyEq
        (e1 p hp.1)).contMDiffWithinAt
    · exact ((hfs'.contMDiffAt (hU'.mem_nhds hp.2.1)).congr_of_eventuallyEq
        (e2 p hp.1)).contMDiffWithinAt
  · rintro p (hp | hp) q (hq | hq) h
    · rw [(e1 p hp.1).self_of_nhds, (e1 q hq.1).self_of_nhds] at h
      exact hfi hp.2.1 hq.2.1 h
    · rw [(e1 p hp.1).self_of_nhds, (e2 q hq.1).self_of_nhds] at h
      exact absurd (h ▸ hp.2.2) (disjoint_right.1 hVd hq.2.2)
    · rw [(e2 p hp.1).self_of_nhds, (e1 q hq.1).self_of_nhds] at h
      exact absurd (h ▸ hp.2.2) (disjoint_left.1 hVd hq.2.2)
    · rw [(e2 p hp.1).self_of_nhds, (e2 q hq.1).self_of_nhds] at h
      exact hfi' hp.2.1 hq.2.1 h
  · rintro p (hp | hp)
    · exact (hfo p hp.2.1).congr_of_eventuallyEq (e1 p hp.1).symm
    · exact (hfo' p hp.2.1).congr_of_eventuallyEq (e2 p hp.1).symm

end Published2.GraphsIn

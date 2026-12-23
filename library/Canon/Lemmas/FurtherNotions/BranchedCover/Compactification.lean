/-
Finite coverings of the complement of a link have a compactification over the 3-sphere.
-/
import Canon.Lemmas.FurtherNotions.BranchedCover.CoveringEnds
import Canon.Lemmas.FurtherNotions.BranchedCover.OpenTube

/-!
# The compactification of a finite covering

Let `B` be a closed subset of a compact manifold `S` that is flat of codimension two: each point of
`B` lies in an open copy of `ℂ × F` in which `B` is the axis.  Every covering of the complement of
`B` with finite fibres is the part off `B` of a compact space over `S`, the completion by its ends.
For a link in the 3-sphere this is a branched covering over the link.

## Main results

* `FurtherNotions.exists_completion_of_flat`: the completion over a flat subset.
* `FurtherNotions.exists_isBranchedCoveringOverLink`: the branched covering over a link.
-/

open Set Topology Filter

namespace FurtherNotions

/-- A point of a manifold has arbitrarily small neighbourhoods that are copies of the model. -/
theorem exists_isOpenEmbedding_subset {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace S] [ChartedSpace E S] {x : S} {U : Set S} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ c : E → S, IsOpenEmbedding c ∧ c 0 = x ∧ range c ⊆ U := by
  let φ := chartAt E x
  have hxs : x ∈ φ.source := mem_chart_source _ x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (φ.symm.isOpen_inter_preimage hU) (φ x)
    ⟨φ.map_source hxs, by rwa [mem_preimage, φ.left_inv hxs]⟩
  let b : OpenPartialHomeomorph E E := OpenPartialHomeomorph.univBall (φ x) r
  have hb : ∀ v, b v ∈ Metric.ball (φ x) r := fun v => by
    have := b.map_source (x := v) (by simp [b])
    rwa [OpenPartialHomeomorph.univBall_target (φ x) hr] at this
  let e := b.trans φ.symm
  have he : e.source = univ := eq_univ_of_forall fun z => by
    have h1 : b z ∈ φ.target := (hball (hb z)).1
    simpa [e, b] using h1
  refine ⟨e, e.isOpenEmbedding he, by simp [e, b, hxs], ?_⟩
  rintro _ ⟨z, rfl⟩
  exact (hball (hb z)).2

universe u

/-- **The completion of a finite covering over a flat subset of codimension two.**  Let `B` be a
closed subset of a compact manifold `S`, flat of codimension two, and `q` a covering with finite
fibres of its complement.  The covering space is the part off `B` of a compact, locally connected
Hausdorff space with finite fibres over `S`, in which each point has arbitrarily small
neighbourhoods that are connected off `B`. -/
theorem exists_completion_of_flat {E F S : Type*} {X : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace S] [CompactSpace S]
    [T2Space S] [ChartedSpace E S] [TopologicalSpace X] {B : Set S} (hB : IsClosed B)
    (hflat : ∀ y ∈ B, ∃ c : ℂ × F → S, IsOpenEmbedding c ∧ (∀ a, c a ∈ B ↔ a.1 = 0) ∧ y ∈ range c)
    {q : X → ↥Bᶜ} (hq : IsCoveringMap q) (hfin : ∀ y, (q ⁻¹' {y}).Finite) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (p : M → S) (e : X → M), CompactSpace M ∧ T2Space M ∧
      LocallyConnectedSpace M ∧ Continuous p ∧ (∀ y, (p ⁻¹' {y}).Finite) ∧ IsCoveringMapOn p Bᶜ ∧
      (∀ x, (𝓝 x).HasBasis (fun V => IsOpen V ∧ x ∈ V ∧ IsConnected (V ∩ p ⁻¹' Bᶜ)) id) ∧
      IsOpenEmbedding e ∧ range e = p ⁻¹' Bᶜ ∧ ∀ x, p (e x) = q x := by
  set q' : X → S := fun x => q x with hq'
  have hqc : Continuous q' := continuous_subtype_val.comp hq.continuous
  have hqB : ∀ x, q' x ∉ B := fun x => (q x).2
  have hcov : IsCoveringMapOn q' Bᶜ :=
    IsCoveringMapOn.of_isCoveringMap_subtype hB.isOpen_compl (fun x => (q x).2) hq
  have hfin' : ∀ y, (q' ⁻¹' {y}).Finite := fun y => by
    by_cases hy : y ∈ B
    · exact finite_empty.subset fun x hx => hqB x (hx ▸ hy)
    · exact (hfin ⟨y, hy⟩).subset fun x hx => Subtype.ext hx
  -- the charts off the subset
  have hchart : ∀ y ∉ B, ∃ f : C(E, S), IsEmbedding f ∧ f 0 = y ∧ IsUnwinding B y f := by
    intro y hy
    obtain ⟨c, hc, rfl, hcB⟩ := exists_isOpenEmbedding_subset (E := E) hB.isOpen_compl hy
    exact ⟨⟨c, hc.continuous⟩, hc.isEmbedding, rfl,
      isUnwinding_of_isOpenEmbedding (f := ⟨c, hc.continuous⟩) hc (fun a => hcB ⟨a, rfl⟩) 0⟩
  have hpt : ∀ x, ∃ C, IsEnd q' (q' x) C ∧ 𝓝 x = endFilter q' (q' x) C := fun x => by
    obtain ⟨f, hf, hfx, h⟩ := hchart _ (hqB x)
    obtain ⟨s, hs, rfl⟩ := h.exists_lift hcov hfx.symm
    exact ⟨_, h.isEnd_range hcov hqc hqB hs, by rw [hs, h.nhds_eq_endFilter hcov hf hs]⟩
  have hends : ∀ y, ∃ 𝒞 : Set (Set X), 𝒞.Finite ∧ (∀ C ∈ 𝒞, IsEnd q' y C) ∧
      ∃ U ∈ 𝓝 y, q' ⁻¹' U ⊆ ⋃₀ 𝒞 := fun y => by
    by_cases hy : y ∈ B
    · obtain ⟨c, hc, hcB, ⟨z, t⟩, rfl⟩ := hflat y hy
      obtain rfl : z = 0 := (hcB _).1 hy
      have h := isUnwinding_expCover hc hcB t
      obtain ⟨𝒞, h𝒞, hl, hU⟩ := h.exists_finite_cover hcov hqB hfin'
      refine ⟨𝒞, h𝒞, fun C hC => ?_, hU⟩
      obtain ⟨s, hs, rfl⟩ := hl C hC
      exact h.isEnd_range hcov hqc hqB hs
    · obtain ⟨f, -, -, h⟩ := hchart y hy
      obtain ⟨𝒞, h𝒞, hl, hU⟩ := h.exists_finite_cover hcov hqB hfin'
      refine ⟨𝒞, h𝒞, fun C hC => ?_, hU⟩
      obtain ⟨s, hs, rfl⟩ := hl C hC
      exact h.isEnd_range hcov hqc hqB hs
  have hM := FoxCompletion.compactSpace hends
  have hT : T2Space (FoxCompletion q') := FoxCompletion.t2Space
  let p : FoxCompletion q' → S := FoxCompletion.proj
  have hp : Continuous p := FoxCompletion.continuous_proj
  let e : X → FoxCompletion q' := FoxCompletion.ofPoint hpt
  have hpe : ∀ x, p (e x) = q' x := FoxCompletion.proj_ofPoint hpt hqc
  -- the covering space is the part off the subset
  have her : range e = p ⁻¹' Bᶜ := by
    refine Subset.antisymm ?_ fun F hF => ?_
    · rintro _ ⟨x, rfl⟩
      show p (e x) ∉ B
      exact hpe x ▸ hqB x
    · obtain ⟨f, hf, hfy, h⟩ := hchart _ hF
      obtain ⟨𝒞, h𝒞, hl, U, hU, hcU⟩ := h.exists_finite_cover hcov hqB hfin'
      have hend : ∀ C ∈ 𝒞, IsEnd q' (p F) C := fun C hC => by
        obtain ⟨s, hs, rfl⟩ := hl C hC
        exact h.isEnd_range hcov hqc hqB hs
      obtain ⟨W, -, hyW, hW⟩ := FoxCompletion.exists_mem_of_cover h𝒞 hend hU hcU
      obtain ⟨C, hC, hCF⟩ := hW F hyW
      have h1 := F.eq_endFilter_of_mem (hend C hC) hCF
      obtain ⟨s, hs, rfl⟩ := hl C hC
      refine ⟨s 0, FoxCompletion.ext ?_⟩
      rw [h1]
      exact (h.nhds_eq_endFilter hcov hf hs 0).trans (by rw [hfy])
  have heo : IsOpenEmbedding e := by
    refine ⟨⟨FoxCompletion.isInducing_ofPoint hpt, fun x x' h => ?_⟩,
      her ▸ hB.isOpen_compl.preimage hp⟩
    obtain ⟨φ, hx, hφ⟩ := hcov.isLocalHomeomorphOn x (hqB x)
    have h1 : 𝓝 x = 𝓝 x' := congrArg FoxCompletion.toFilter h
    refine φ.injOn hx (mem_of_mem_nhds (h1 ▸ φ.open_source.mem_nhds hx)) ?_
    rw [← hφ, ← hpe, ← hpe, h]
  refine ⟨FoxCompletion q', inferInstance, p, e, hM, hT, FoxCompletion.locallyConnectedSpace hpt hqc,
    hp, FoxCompletion.finite_preimage_proj hends, ?_, fun F => ?_, heo, her, hpe⟩
  · refine IsCoveringMapOn.of_isLocalHomeomorphOn hp ?_
    rw [← her, ← image_univ]
    refine IsLocalHomeomorphOn.of_comp_right (f := e) ?_ heo.isLocalHomeomorph.isLocalHomeomorphOn
    rw [show p ∘ e = q' from funext hpe]
    exact hcov.isLocalHomeomorphOn.mono fun x _ => hqB x
  · have hb := FoxCompletion.hasBasis_nhds hpt hqc F
    refine hb.to_hasBasis (fun V hV => ⟨V, ⟨hV.1, hV.2.1, ?_⟩, Subset.rfl⟩)
      fun V hV => hb.mem_iff.1 (hV.1.mem_nhds hV.2.1)
    rw [← her, ← image_preimage_eq_inter_range]
    exact hV.2.2.image _ heo.continuous.continuousOn

/-- **Finite coverings of the complement of a link have a compactification.**  Every covering of the
complement of a link in the 3-sphere, with finite fibres that are not empty, is the part off the
link of a branched covering over the link. -/
theorem exists_isBranchedCoveringOverLink {n : ℕ}
    {K : Fin n → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hd : Pairwise fun i j => Disjoint (K i) (K j)) (ht : ∀ i, Knot.IsTame (K i))
    (hL : IsClassicalLink (⋃ i, K i)) {X : Type u} [TopologicalSpace X] {q : X → ↥(⋃ i, K i)ᶜ}
    (hq : IsCoveringMap q)
    (hs : Function.Surjective q) (hfin : ∀ y, (q ⁻¹' {y}).Finite) :
    ∃ (M : Type u) (_ : TopologicalSpace M)
      (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsBranchedCoveringOverLink (⋃ i, K i) p ∧
        ∃ e : X ≃ₜ p ⁻¹' (⋃ i, K i)ᶜ, ∀ x, p (e x) = q x := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨M, _, p, e, _, _, _, hp, hpf, hcov, hb, he, her, hpe⟩ :=
    exists_completion_of_flat (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ) (TameLink.isClosed_iUnion ht)
      (fun y hy => exists_tameChart hd ht hy) hq hfin
  have hps : Function.Surjective p := by
    refine range_eq_univ.1 (univ_subset_iff.1 ((TameLink.dense_compl hd ht).closure_eq.symm.subset.trans
      (closure_minimal (fun y hy => ?_) hp.isClosedMap.isClosed_range)))
    obtain ⟨x, hx⟩ := hs ⟨y, hy⟩
    exact ⟨e x, by rw [hpe, hx]⟩
  exact ⟨M, inferInstance, p, BranchedCover.isBranchedCoveringOverLink_of_finite hL hp hps hpf hcov
    fun x _ => hb x, he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr her), hpe⟩

end FurtherNotions

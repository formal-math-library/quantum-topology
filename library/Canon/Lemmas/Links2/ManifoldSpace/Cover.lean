import Canon.Lemmas.Links2.ManifoldSpace.Family

/-!
# Continuous families of submanifolds are local in the parameter

A family of subsets that is a continuous family of submanifolds over the members of an open cover of
the parameters is one over all parameters.

## Main results

* `Published2.ManifoldSpace.isContinuousFamily_of_cover`: for families of submanifolds.
* `Published2.ManifoldSpace.isStructuredFamily_of_cover`: for families with structure.
-/

open Set Filter
open scoped ContDiff Topology

namespace Published2.ManifoldSpace

variable {P V Y : Type*} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace Y] {n : ℕ∞} {d : ℕ} {U : Set V}

omit [NormedSpace ℝ V] in
private theorem isOpenEmbedding_prodMap {O : Set P} (hO : IsOpen O) :
    Topology.IsOpenEmbedding (Prod.map (Subtype.val : O → P) (id : V → V)) :=
  hO.isOpenEmbedding_subtypeVal.prodMap .id

private theorem IsFamilyEquation.extend {M : P → Set V} {O : Set P} (hO : IsOpen O) {p : O} {x : V}
    {c : ℕ} {f : O → V → Fin c → ℝ} (h : IsFamilyEquation n (fun q : O => M q) p x f) :
    ∃ g : P → V → Fin c → ℝ, IsFamilyEquation n M p x g := by
  classical
  have hg : ∀ q : O, (if h : (q : P) ∈ O then f ⟨q, h⟩ else f p) = f q := fun q => dif_pos q.2
  refine ⟨fun q => if h : q ∈ O then f ⟨q, h⟩ else f p, fun q => ?_, ?_, ?_⟩
  · split
    exacts [h.contDiff _, h.contDiff _]
  · rw [hg p]
    exact h.surjective
  · obtain ⟨N, hN, hM, hk⟩ := h.exists_nhds
    have he := isOpenEmbedding_prodMap (V := V) hO
    refine ⟨_, he.isOpenMap.image_mem_nhds hN, ?_, fun k hkn => ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      simpa using hM z hz
    · refine he.isInducing.continuousOn_image_iff.2 ((hk k hkn).congr fun z _ => ?_)
      simp

/-- A family of submanifolds that is continuous near each parameter is continuous. -/
theorem isContinuousFamily_of_cover {M : P → Set V} (h : ∀ p : P, ∃ O : Set P, IsOpen O ∧ p ∈ O ∧
    IsContinuousFamily n d U fun q : O => M q) : IsContinuousFamily n d U M := by
  refine isContinuousFamily_of_isFamilyEquation (fun p => ?_) (fun z hz hzU => ?_) fun p x hx => ?_
  · obtain ⟨O, -, hp, hM⟩ := h p
    exact hM.subset ⟨p, hp⟩
  · obtain ⟨O, hO, hp, hM⟩ := h z.1
    refine hM.mem_of_mem_closure (⟨z.1, hp⟩, z.2) ?_ hzU
    exact (isOpenEmbedding_prodMap (V := V) hO).isOpenMap.preimage_closure_subset_closure_preimage
      (s := {z : P × V | z.2 ∈ M z.1}) hz
  · obtain ⟨O, hO, hp, hM⟩ := h p
    obtain ⟨c, f, hc, hf⟩ := hM.exists_isFamilyEquation ⟨p, hp⟩ x hx
    obtain ⟨g, hg⟩ := hf.extend hO
    exact ⟨c, g, hc, hg⟩

/-- A family of submanifolds with structure that is continuous near each parameter is
continuous. -/
theorem isStructuredFamily_of_cover {ξ : Y → Submodule ℝ V} {W : P → Set (V × Y)}
    (h : ∀ p : P, ∃ O : Set P, IsOpen O ∧ p ∈ O ∧ IsStructuredFamily n d U ξ fun q : O => W q) :
    IsStructuredFamily n d U ξ W where
  eq_of_mem {p _ _ _} h₁ h₂ :=
    have ⟨_, _, hp, hW⟩ := h p
    hW.eq_of_mem (p := ⟨p, hp⟩) h₁ h₂
  isContinuousFamily := isContinuousFamily_of_cover fun p =>
    have ⟨O, hO, hp, hW⟩ := h p
    ⟨O, hO, hp, hW.isContinuousFamily⟩
  eventually_mem {p x y} hy G hG := by
    obtain ⟨O, hO, hp, hW⟩ := h p
    have h1 := hW.eventually_mem (p := ⟨p, hp⟩) hy G hG
    have he := isOpenEmbedding_prodMap (V := V) hO
    have h2 := he.isOpenMap.image_mem_nhds h1
    refine mem_of_superset h2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hz
  tangentSpace_eq {p _ _} hy :=
    have ⟨_, _, hp, hW⟩ := h p
    hW.tangentSpace_eq (p := ⟨p, hp⟩) hy

end Published2.ManifoldSpace

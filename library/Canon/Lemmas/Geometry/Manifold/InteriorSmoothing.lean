/-
Smoothing chains in the interior of a compact manifold with boundary.
-/
import Canon.Lemmas.Geometry.Manifold.SingularChainMaps
import Canon.Lemmas.Geometry.Manifold.SmoothHomologyBoundary
import Canon.Lemmas.Geometry.Manifold.SmoothingOperator
import Canon.Lemmas.SingularHomology.ExcisionPoint
import Canon.Lemmas.SingularHomology.HomotopyBoundary

/-!
# Smoothing in the interior

The interior of a compact manifold with boundary is a smooth retract of an open set of a
Euclidean space.  So, relative to the complement of a closed subset of the interior, every
singular chain whose boundary avoids a neighbourhood of it is homologous to a smooth chain in
the interior, and a smooth chain in the interior that is null homologous is so smoothly.

## Main results

* `Manifold.exists_smooth_homologousRel_interior`: smooth representatives of relative classes.
* `Manifold.exists_eq_chainBoundary_add_interior`: smooth relative boundaries.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology TopologicalSpace SingularSubdivision Finsupp

universe u

noncomputable section

namespace SingularSubdivision

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The image of a chain avoids a set as soon as the chain avoids its preimage. -/
theorem SmallSupp.map_push (f : C(X, Y)) {S : Set Y} {c : SChain X n}
    (hc : SmallSupp {f ⁻¹' S} c) : SmallSupp {S} (push f n c) := by
  classical
  intro τ hτ
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
  obtain ⟨_, rfl, h⟩ := hc σ hσ
  exact ⟨S, rfl, by rintro _ ⟨t, rfl⟩; exact h ⟨t, rfl⟩⟩

/-- The preimage of a chain that avoids a set avoids the preimage of the set. -/
theorem SmallSupp.of_push {f : C(X, Y)} (hf : Function.Injective f) {S : Set Y} {c : SChain X n}
    (hc : SmallSupp {S} (push f n c)) : SmallSupp {f ⁻¹' S} c := by
  classical
  intro σ hσ
  have hσ' : f.comp σ ∈ (push f n c).support := by
    show f.comp σ ∈ (mapDomain (fun σ : C(Splx n, X) => f.comp σ) c).support
    rw [mapDomain_support_of_injective fun a b h =>
      ContinuousMap.ext fun t => hf (congrArg (fun g : C(Splx n, Y) => g t) h)]
    exact Finset.mem_image_of_mem _ hσ
  obtain ⟨_, rfl, h⟩ := hc _ hσ'
  exact ⟨_, rfl, by rintro _ ⟨t, rfl⟩; exact h ⟨t, rfl⟩⟩

end SingularSubdivision

namespace Manifold

section Opens

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {O : Opens M} {k : ℕ}

/-- The inclusion of an open set as a continuous map. -/
def opensIncl (O : Opens M) : C(O, M) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- A smooth simplex with values in an open set is a smooth simplex of that open set. -/
theorem SmoothSimplex.exists_map_opens_eq {σ : SmoothSimplex I M k} (hσ : ∀ t, σ.1 t ∈ O) :
    ∃ τ : SmoothSimplex I O k, τ.map (J := I) (contMDiff_subtype_val (n := ∞)) = σ := by
  classical
  obtain ⟨W, g, hW, hsub, hg, hgσ⟩ := σ.2
  let p₀ : O := ⟨_, hσ (stdSimplex.vertex 0)⟩
  refine ⟨⟨fun t => ⟨σ.1 t, hσ t⟩, W ∩ g ⁻¹' O, fun x => if h : g x ∈ O then ⟨g x, h⟩ else p₀,
    hg.continuousOn.isOpen_inter_preimage hW O.isOpen, fun x hx => ⟨hsub hx, ?_⟩,
    fun x hx => ?_, fun t => ?_⟩, Subtype.ext rfl⟩
  · show g x ∈ O
    rw [show g x = σ.1 ⟨x, hx⟩ from hgσ ⟨x, hx⟩]
    exact hσ _
  · refine (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1
      (((hg x hx.1).mono Set.inter_subset_left).congr (fun z hz => ?_) ?_)
    · simp only [Function.comp_apply, dif_pos (show g z ∈ O from hz.2)]
    · simp only [Function.comp_apply, dif_pos (show g x ∈ O from hx.2)]
  · have h : g (t : Fin (k + 1) → ℝ) ∈ O := (hgσ t).symm ▸ hσ t
    show (if h' : g (t : Fin (k + 1) → ℝ) ∈ O then (⟨g t, h'⟩ : O) else p₀) = _
    exact (dif_pos h).trans (Subtype.ext (hgσ t))

/-- A smooth chain with values in an open set comes from that open set. -/
theorem exists_pushChain_opens_eq {c : SmoothSimplex I M k →₀ ℤ}
    (hc : ∀ σ ∈ c.support, ∀ t, σ.1 t ∈ O) :
    ∃ d : SmoothSimplex I O k →₀ ℤ, pushChain (J := I) contMDiff_subtype_val k d = c := by
  classical
  choose τ hτ using fun σ : {σ // σ ∈ c.support} =>
    SmoothSimplex.exists_map_opens_eq (hc σ.1 σ.2)
  refine ⟨∑ σ ∈ c.support.attach, single (τ σ) (c σ.1), ?_⟩
  simp only [map_sum, pushChain_single, hτ]
  rw [Finset.sum_attach c.support fun σ => single σ (c σ)]
  exact c.sum_single

/-- The chain of continuous maps of an image in the ambient manifold. -/
theorem toSChain_pushChain_opens (d : SmoothSimplex I O k →₀ ℤ) :
    toSChain k (pushChain (J := I) (f := ((↑) : O → M)) contMDiff_subtype_val k d) =
      push (opensIncl O) k (toSChain k d) := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    rw [pushChain_single]
    simp only [toSChain, push, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl

end Opens

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M]
  {L L' : Set M} {k : ℕ}

omit [T2Space M] [CompactSpace M] in
/-- A chain is, modulo boundaries, the sum of a chain in the interior and a chain avoiding a
closed subset `L'` of the interior, when its boundary is such a sum. -/
private theorem exists_interior_split (hL' : IsClosed L') (hLi : L' ⊆ (𝓡∂ n).interior M)
    {z : SChain M (k + 1)} {a b : SChain M k} (ha : SmallSupp {(𝓡∂ n).interior M} a)
    (hb : SmallSupp {L'ᶜ} b) (hz : sbdry M k z = a + b) :
    ∃ (y : SChain (interiorOpens n M) (k + 1)) (v : SChain M (k + 1)) (e : SChain M (k + 2)),
      SmallSupp {L'ᶜ} v ∧
        z = push (opensIncl (interiorOpens n M)) (k + 1) y + v + sbdry M (k + 1) e := by
  classical
  set 𝒰 : Set (Set M) := {(𝓡∂ n).interior M, L'ᶜ}
  have h𝒰 : ⋃ S ∈ 𝒰, interior S = Set.univ := by
    simp only [𝒰, Set.biUnion_insert, Set.biUnion_singleton,
      ((𝓡∂ n).isOpen_interior (M := M) (n := ∞) (by simp)).interior_eq,
      hL'.isOpen_compl.interior_eq]
    exact Set.eq_univ_of_forall fun x => (em (x ∈ L')).elim (fun h => Or.inl (hLi h)) Or.inr
  have hT := smallSupp_sub_hop h𝒰 z
  set T := z - sbdry M (k + 1) (hop 𝒰 (k + 1) z) - hop 𝒰 k (sbdry M k z) with hTdef
  set f₁ := T.filter fun τ : C(Splx (k + 1), M) => Set.range τ ⊆ (𝓡∂ n).interior M
  set f₂ := T.filter fun τ : C(Splx (k + 1), M) => ¬ Set.range τ ⊆ (𝓡∂ n).interior M
  have h₁ : SmallSupp {(𝓡∂ n).interior M} (f₁ + hop 𝒰 k a) := SmallSupp.add (fun τ hτ => by
    rw [Finsupp.support_filter, Finset.mem_filter] at hτ
    exact ⟨_, rfl, hτ.2⟩) ha.map_hop
  have h₂ : SmallSupp {L'ᶜ} (f₂ + hop 𝒰 k b) := SmallSupp.add (fun τ hτ => by
    rw [Finsupp.support_filter, Finset.mem_filter] at hτ
    obtain ⟨S, hS | hS, hτS⟩ := hT τ hτ.1
    · exact absurd (hS ▸ hτS) hτ.2
    · exact ⟨S, hS, hτS⟩) hb.map_hop
  obtain ⟨y, hy⟩ := exists_push_eq (j := opensIncl (interiorOpens n M))
    (interiorOpens n M).isOpen.isOpenEmbedding_subtypeVal (f₁ + hop 𝒰 k a) fun τ hτ => by
      obtain ⟨_, rfl, h⟩ := h₁ τ hτ
      exact h.trans fun x hx => ⟨⟨x, hx⟩, rfl⟩
  refine ⟨y, f₂ + hop 𝒰 k b, hop 𝒰 (k + 1) z, h₂, ?_⟩
  have hf : f₁ + f₂ = T := Finsupp.filter_add_filter_not _ _
  rw [hy]
  rw [hTdef, hz, map_add] at hf
  linear_combination (norm := abel) -hf

variable (hL : IsClosed L) (hLL : L ⊆ interior L') (hL' : IsClosed L')
  (hLi : L' ⊆ (𝓡∂ n).interior M)

include hL hLL hL' hLi

/-- A chain whose boundary avoids `L'` is homologous relative to the complement of `L` to a
smooth chain in the interior. -/
theorem exists_smooth_homologousRel_interior {z : singularChain M (k + 1)}
    (hz : singularChainBoundary M (k + 1) z ∈ singularChainsIn M L'ᶜ k) :
    ∃ d : SmoothSimplex (𝓡∂ n) M (k + 1) →₀ ℤ,
      (∀ σ ∈ d.support, ∀ t, σ.1 t ∈ (𝓡∂ n).interior M) ∧
      HomologousRel Lᶜ z (toSingularChain (k + 1) d) := by
  classical
  have hLsub : L'ᶜ ⊆ Lᶜ := Set.compl_subset_compl.2 (hLL.trans interior_subset)
  obtain hempty | hne := isEmpty_or_nonempty (interiorOpens n M)
  · refine ⟨0, by simp, 0, -z, Submodule.neg_mem _ ((mem_singularChainsIn_iff z).2
      fun σ _ t h => hempty.elim ⟨_, hLi (interior_subset (hLL h))⟩), ?_⟩
    rw [map_zero, map_zero]
    abel
  have hz' : SmallSupp {L'ᶜ} (sbdry M k (schainEquiv M (k + 1) z)) := by
    rw [← schainEquiv_boundary]
    exact smallSupp_schainEquiv_iff.2 hz
  obtain ⟨y, v, e, hv, he⟩ :=
    exists_interior_split (n := n) hL' hLi (a := 0) smallSupp_zero hz' (zero_add _).symm
  have hb : SmallSupp {(opensIncl (interiorOpens n M)) ⁻¹' L'ᶜ}
      (sbdry (interiorOpens n M) k y) := by
    refine SmallSupp.of_push Subtype.val_injective ?_
    rw [push_sbdry, show push (opensIncl (interiorOpens n M)) (k + 1) y =
      schainEquiv M (k + 1) z - v - sbdry M (k + 1) e by rw [he]; abel, map_sub, map_sub,
      sbdry_sbdry, sub_zero]
    exact hz'.sub hv.map_sbdry
  obtain ⟨N, ι, V, r, hι, hV, hr, hmem, hrι⟩ := exists_interior_retraction (n := n) (X := M)
  obtain ⟨d, w, u, hu, hd⟩ := exists_toSChain_eq_add_of_retraction hι hV hr hmem hrι
    (L := Subtype.val ⁻¹' L) (L' := Subtype.val ⁻¹' L') (hL.preimage continuous_subtype_val)
    ((Set.preimage_mono hLL).trans (preimage_interior_subset_interior_preimage
      continuous_subtype_val)) hb
  refine ⟨pushChain (J := 𝓡∂ n) contMDiff_subtype_val (k + 1) d, fun σ hσ t => ?_, ?_⟩
  · obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
    exact (τ.1 t).2
  obtain ⟨W, hW⟩ := (schainEquiv M (k + 2)).surjective
    (push (opensIncl (interiorOpens n M)) (k + 2) w - e)
  obtain ⟨u', hu'⟩ := (schainEquiv M (k + 1)).surjective
    (push (opensIncl (interiorOpens n M)) (k + 1) u - v)
  refine ⟨W, u', smallSupp_schainEquiv_iff.1 ?_, ?_⟩
  · rw [hu']
    refine (SmallSupp.map_push (S := Lᶜ) (opensIncl (interiorOpens n M)) hu).sub fun τ hτ => ?_
    obtain ⟨_, rfl, h⟩ := hv τ hτ
    exact ⟨_, rfl, h.trans hLsub⟩
  · refine (schainEquiv M (k + 1)).injective ?_
    rw [schainEquiv_boundary, hW, map_sub, map_sub, map_sub, schainEquiv_toSingularChain,
      toSChain_pushChain_opens, hd, hu', map_add, map_add, push_sbdry, he]
    abel

/-- A smooth chain in the interior that is null homologous relative to the complement of `L'` is
a smooth boundary plus a smooth chain avoiding `L`. -/
theorem exists_eq_chainBoundary_add_interior {c : SmoothSimplex (𝓡∂ n) M (k + 1) →₀ ℤ}
    (hc : ∀ σ ∈ c.support, ∀ t, σ.1 t ∈ (𝓡∂ n).interior M)
    (h : HomologousRel L'ᶜ (toSingularChain (k + 1) c) 0) :
    ∃ (v : SmoothSimplex (𝓡∂ n) M (k + 2) →₀ ℤ) (u : SmoothSimplex (𝓡∂ n) M (k + 1) →₀ ℤ),
      c = chainBoundary (k + 1) v + u ∧ ∀ σ ∈ u.support, ∀ t, σ.1 t ∉ L := by
  classical
  obtain hempty | hne := isEmpty_or_nonempty (interiorOpens n M)
  · exact ⟨0, c, by rw [map_zero, zero_add], fun σ _ t ht =>
      hempty.elim ⟨_, hLi (interior_subset (hLL ht))⟩⟩
  obtain ⟨cY, rfl⟩ := exists_pushChain_opens_eq (O := interiorOpens n M) hc
  set C := push (opensIncl (interiorOpens n M)) (k + 1) (toSChain (I := 𝓡∂ n) (k + 1) cY) with hC
  obtain ⟨w, e, he, hw⟩ := h
  have hw' := congrArg (schainEquiv M (k + 1)) hw
  rw [schainEquiv_boundary, zero_sub, map_sub, map_neg, schainEquiv_toSingularChain,
    toSChain_pushChain_opens, ← hC] at hw'
  have he' : SmallSupp {L'ᶜ} (-schainEquiv M (k + 1) e) :=
    (smallSupp_schainEquiv_iff.2 he).neg
  obtain ⟨y, v, e₂, hv, hy⟩ := exists_interior_split (n := n) hL' hLi
    (z := schainEquiv M (k + 2) w) (a := -C)
    (SmallSupp.neg <| SmallSupp.map_push _ fun σ _ =>
      ⟨_, rfl, by rintro _ ⟨t, rfl⟩; exact (σ t).2⟩) he' (hw'.trans (sub_eq_add_neg _ _))
  set yc := toSChain (I := 𝓡∂ n) (k + 1) cY + sbdry (interiorOpens n M) (k + 1) y with hyc
  have hyL : SmallSupp {(opensIncl (interiorOpens n M)) ⁻¹' L'ᶜ} yc := by
    refine SmallSupp.of_push Subtype.val_injective ?_
    rw [hyc, map_add, push_sbdry, ← hC, show push (opensIncl (interiorOpens n M)) (k + 1 + 1) y =
      schainEquiv M (k + 2) w - v - sbdry M (k + 2) e₂ by rw [hy]; abel, map_sub, map_sub,
      sbdry_sbdry, sub_zero, hw', show C + (-C - schainEquiv M (k + 1) e - sbdry M (k + 1) v) =
        -schainEquiv M (k + 1) e - sbdry M (k + 1) v by abel]
    exact he'.sub hv.map_sbdry
  obtain ⟨N, ι, V, r, hι, hV, hr, hmem, hrι⟩ := exists_interior_retraction (n := n) (X := M)
  obtain ⟨v', u, hvu, hu⟩ := exists_eq_chainBoundary_add_of_retraction hι hV hr hmem hrι
    (L := Subtype.val ⁻¹' L) (L' := Subtype.val ⁻¹' L') (hL.preimage continuous_subtype_val)
    ((Set.preimage_mono hLL).trans (preimage_interior_subset_interior_preimage
      continuous_subtype_val)) (c := cY) (w := -y) (e := yc) hyL (by rw [hyc, map_neg]; abel)
  refine ⟨pushChain (J := 𝓡∂ n) contMDiff_subtype_val (k + 2) v',
    pushChain (J := 𝓡∂ n) contMDiff_subtype_val (k + 1) u, ?_, fun σ hσ t => ?_⟩
  · rw [hvu, map_add, chainBoundary_pushChain]
  · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
    obtain ⟨_, rfl, h'⟩ := hu _ (mem_support_toSChain hτ)
    exact h' ⟨t, rfl⟩

end Manifold

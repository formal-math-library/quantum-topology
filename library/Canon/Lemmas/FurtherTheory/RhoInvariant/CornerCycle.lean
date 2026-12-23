/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Cycle
import Canon.Lemmas.FurtherTheory.RhoInvariant.InfectionCobordism

/-!
# The cycle of two 4-manifolds glued along solid tori

Two compact 4-manifolds are glued along solid tori in their boundaries.  The sum of relative
fundamental cycles of the two is a relative fundamental cycle when its boundary lies in the
boundary: it generates the local homology off the seam, hence also at the points of the seam.

## Main results

* `FurtherTheory.RhoInvariant.isRelativeFundamentalCycle_glued`: the cycle.
-/

open Set Metric Topology AlgebraicTopology FarTopology FarTopology.Rho
open TopManifold TopManifold.IsRhoInvariant TopManifold.SolidTorusGluing

noncomputable section

namespace FurtherTheory.RhoInvariant

variable {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

/-- The sum of a relative fundamental cycle and a chain in another closed piece generates at the
interior points off this piece. -/
theorem generatesAt_add {X : Type} [TopologicalSpace X] [T2Space X] [T2Space V]
    (hV : IsTopologicalManifold 4 V) {e : C(V, X)} (he : IsEmbedding e)
    (hopen : IsOpen (e '' (boundary 4 V)ᶜ)) {z : singularChain V 4}
    (hz : IsRelativeFundamentalCycle z) {v : V} (hv : v ∉ boundary 4 V) {c : singularChain X 4}
    (hc : c ∈ singularChainsIn X {e v}ᶜ 4) : GeneratesAt (singularChainPush 4 e z + c) (e v) := by
  have h := generatesAt_push_sub hV he hopen hz (zero_mem _) hv
  rw [sub_zero] at h
  refine h.of_homologousRel (HomologousRel.of_sub (HomologousRel.of_mem ?_)) ?_
  · rwa [add_sub_cancel_left]
  · rw [map_add]
    exact add_mem h.1 (singularChainBoundary_mem_singularChainsIn (n := 4) hc)

/-- Two pieces of a 4-manifold that meet in a seam: the sum of their relative fundamental cycles
is one when its boundary lies in the boundary. -/
theorem isRelativeFundamentalCycle_of_seam {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    [T2Space X] [T2Space V] [T2Space W] (hX : IsTopologicalManifold 4 X) (S : Seam X T)
    (hV : IsTopologicalManifold 4 V) {eV : C(V, X)} (heV : IsEmbedding eV) (hSV : range eV = S.B)
    (hoV : IsOpen (eV '' (boundary 4 V)ᶜ)) (hbV : eV '' boundary 4 V ⊆ boundary 4 X ∪ S.A)
    (hW : IsTopologicalManifold 4 W) {eW : C(W, X)} (heW : IsEmbedding eW) (hSW : range eW = S.A)
    (hoW : IsOpen (eW '' (boundary 4 W)ᶜ)) (hbW : eW '' boundary 4 W ⊆ boundary 4 X ∪ S.B)
    {zV : singularChain V 4} {zW : singularChain W 4}
    (hzV : IsRelativeFundamentalCycle zV) (hzW : IsRelativeFundamentalCycle zW)
    (hb : singularChainBoundary X 4 (singularChainPush 4 eV zV + singularChainPush 4 eW zW) ∈
      singularChainsIn X (boundary 4 X) 3) :
    IsRelativeFundamentalCycle (singularChainPush 4 eV zV + singularChainPush 4 eW zW) := by
  have hZx : ∀ x ∉ boundary 4 X, singularChainBoundary X 4 (singularChainPush 4 eV zV +
      singularChainPush 4 eW zW) ∈ singularChainsIn X {x}ᶜ 3 :=
    fun x hx => singularChainsIn_mono (subset_compl_singleton_iff.2 hx) 3 hb
  have hoff : ∀ x ∉ boundary 4 X, x ∉ S.A →
      GeneratesAt (singularChainPush 4 eV zV + singularChainPush 4 eW zW) x := by
    intro x hx hxA
    obtain ⟨v, rfl⟩ : x ∈ range eV := hSV ▸ (S.union.symm.subset (mem_univ x)).resolve_left hxA
    have hv : v ∉ boundary 4 V := fun hv => (hbV (mem_image_of_mem eV hv)).elim hx hxA
    have hc : singularChainPush 4 eW zW ∈ singularChainsIn X {eV v}ᶜ 4 :=
      singularChainPush_mem_singularChainsIn_of_forall 4 eW (T := {eV v}ᶜ)
        (fun w hw => hxA (hSW ▸ ⟨w, hw⟩)) zW
    exact generatesAt_add hV heV hoV hzV hv hc
  have hoff' : ∀ x ∉ boundary 4 X, x ∉ S.B →
      GeneratesAt (singularChainPush 4 eV zV + singularChainPush 4 eW zW) x := by
    intro x hx hxB
    obtain ⟨w, rfl⟩ : x ∈ range eW := hSW ▸ (S.union.symm.subset (mem_univ x)).resolve_right hxB
    have hw : w ∉ boundary 4 W := fun hw => (hbW (mem_image_of_mem eW hw)).elim hx hxB
    have hc : singularChainPush 4 eV zV ∈ singularChainsIn X {eW w}ᶜ 4 :=
      singularChainPush_mem_singularChainsIn_of_forall 4 eV (T := {eW w}ᶜ)
        (fun v hv => hxB (hSV ▸ ⟨v, hv⟩)) zV
    rw [add_comm]
    exact generatesAt_add hW heW hoW hzW hw hc
  refine isRelativeFundamentalCycle_iff.2 ⟨hb, fun x hx => ?_⟩
  by_cases hxA : x ∉ S.A
  · exact hoff x hx hxA
  by_cases hxB : x ∉ S.B
  · exact hoff' x hx hxB
  obtain ⟨y, rfl⟩ := S.inter ⟨not_not.1 hxA, not_not.1 hxB⟩
  obtain ⟨N, hN, z₀, m, h⟩ :=
    exists_nhds_generator (Rank.exists_chart_of_notMem_boundary hX hx) _ (hZx _ hx)
  have hlim : Filter.Tendsto (fun s : ℝ => S.collar (s, y)) (𝓝[>] 0) (𝓝 (S.collar (0, y))) :=
    ((S.collar.continuous.comp
      (continuous_id.prodMk continuous_const)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hbo : IsOpen (boundary 4 X)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x).isOpen_compl
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), S.collar (s, y) ∈ N ∩ (boundary 4 X)ᶜ :=
    hlim (Filter.inter_mem hN (hbo.mem_nhds hx))
  obtain ⟨s, ⟨hsN, hsX⟩, hs⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨h₀, hfree, hb', hm⟩ := h _ (mem_of_mem_nhds hN)
  obtain ⟨h₀s, hfrees, hbs, hms⟩ := h _ hsN
  exact (generatesAt_iff_isUnit h₀ hfree hb' hm).2
    ((generatesAt_iff_isUnit h₀s hfrees hbs hms).1
      (hoff' _ hsX fun hsB => (not_lt.2 ((S.mem_B s y).1 hsB)) hs))

/-- **The cycle of a gluing along solid tori.**  The sum of two relative fundamental cycles is one
when its boundary lies in the boundary. -/
theorem isRelativeFundamentalCycle_glued [CompactSpace V] [CompactSpace W] {j₁ : Circle × ℂ → V}
    {j₂ : Circle × ℂ → W} (hV : IsTopologicalManifold 4 V) (hj₁ : IsEmbedding j₁)
    (hs₁ : range j₁ ⊆ boundary 4 V) (hW : IsTopologicalManifold 4 W) (hj₂ : IsEmbedding j₂)
    (hs₂ : range j₂ ⊆ boundary 4 W) {zV : singularChain V 4} {zW : singularChain W 4}
    (hzV : IsRelativeFundamentalCycle zV) (hzW : IsRelativeFundamentalCycle zW)
    (hb : singularChainBoundary (Glued j₁ j₂) 4 (singularChainPush 4 (inlMap j₁ j₂) zV +
      singularChainPush 4 (inrMap j₁ j₂) zW) ∈
        singularChainsIn (Glued j₁ j₂) (boundary 4 (Glued j₁ j₂)) 3) :
    IsRelativeFundamentalCycle
      (singularChainPush 4 (inlMap j₁ j₂) zV + singularChainPush 4 (inrMap j₁ j₂) zW) := by
  have := hV.t2Space
  have := hW.t2Space
  have := t2Space_glued hV hj₁ hW hj₂
  have hbX := boundary_glued hV hj₁ hs₁ hW hj₂ hs₂
  have hoV := (isOpenEmbedding_inlMap_interior hV hj₁ hs₁ hW hj₂).isOpen_range
  have hoW := (isOpenEmbedding_inrMap_interior hV hj₁ hW hj₂ hs₂).isOpen_range
  rw [Set.range_domRestrict] at hoV hoW
  obtain ⟨S, hSl, hSr, -⟩ := exists_solidTorusSeam hV hj₁ hs₁ hW hj₂ hs₂
  have hmeet : ∀ u : Circle × ℂ, ‖u.2‖ < 1 → inlMap j₁ j₂ (j₁ u) = inrMap j₁ j₂ (j₂ u) :=
    fun u hu => (inlMap_eq_inrMap_iff hj₁.injective hj₂.injective).2 ⟨u, hu.le, rfl, rfl⟩
  refine isRelativeFundamentalCycle_of_seam (isTopologicalManifold_glued hV hj₁ hs₁ hW hj₂ hs₂) S hV
    (isClosedEmbedding_inlMap hV hj₁ hW hj₂).isEmbedding hSl hoV ?_ hW
    (isClosedEmbedding_inrMap hV hj₁ hW hj₂).isEmbedding hSr hoW ?_ hzV hzW hb
  · rintro _ ⟨v, hv, rfl⟩
    by_cases h : v ∈ j₁ '' {u | ‖u.2‖ < 1}
    · obtain ⟨u, hu, rfl⟩ := h
      exact Or.inr (hSr ▸ ⟨_, (hmeet u hu).symm⟩)
    · exact Or.inl (hbX ▸ Or.inl ⟨v, ⟨hv, h⟩, rfl⟩)
  · rintro _ ⟨w, hw, rfl⟩
    by_cases h : w ∈ j₂ '' {u | ‖u.2‖ < 1}
    · obtain ⟨u, hu, rfl⟩ := h
      exact Or.inr (hSl ▸ ⟨_, hmeet u hu⟩)
    · exact Or.inl (hbX ▸ Or.inr ⟨w, ⟨hw, h⟩, rfl⟩)

end FurtherTheory.RhoInvariant

end

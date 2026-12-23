/-
Smooth extension of functions along embeddings of manifolds with boundary.
-/
import Canon.Lemmas.Manifold.HalfSpaceImmersion

/-!
# Extension along an embedding

A compact manifold with boundary is embedded in a manifold without boundary.  Its smooth functions
are the restrictions of smooth functions of that manifold: in charts where the embedding is linear
they extend across the boundary by Seeley's theorem, and local extensions are glued.

## Main results

* `FurtherProofs.PropertyP.exists_contMDiff_apply_eq`
-/

noncomputable section

open Set Function Filter Manifold Topology
open scoped ContDiff

namespace FurtherProofs.PropertyP

variable {n : ℕ} [NeZero n] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  [SigmaCompactSpace N]

/-- **Extension along an embedding.**  A smooth function on an embedded compact manifold with
boundary is the restriction of a smooth function. -/
theorem exists_contMDiff_apply_eq (hn : n ≤ Module.finrank ℝ E) {e : M → N}
    (he : ContMDiff (𝓡∂ n) 𝓘(ℝ, E) ∞ e) (hinj : Injective e)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, E) e x)) {σ : M → ℝ}
    (hσ : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ σ) :
    ∃ S : N → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ S ∧ ∀ x, S (e x) = σ x := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun _ => 0, contMDiff_const, fun x => hM.elim x⟩
  have hemb := he.continuous.isClosedEmbedding hinj
  have hinv : ∀ x, invFun e (e x) = x := leftInverse_invFun hinj
  obtain ⟨S, hS, hSe⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local (I := 𝓘(ℝ, E))
    hemb.isClosed_range (f := σ ∘ invFun e) (by
      rintro _ ⟨x, rfl⟩
      have h := HalfSpace.isImmersionAtOfComplement_of_injective_mfderiv
        (Fin (Module.finrank ℝ E - n) → ℝ) (by simp; omega) he (hd x)
      set φ := h.domChart.extend (𝓡∂ n)
      set ψ := h.codChart
      have hxφ : x ∈ φ.source := by
        rw [OpenPartialHomeomorph.extend_source]
        exact h.mem_domChart_source
      -- the function in the chart, extended across the boundary
      have hc : ContDiffOn ℝ ∞ (σ ∘ φ.symm) φ.target := contMDiffOn_iff_contDiffOn.1
        (hσ.comp_contMDiffOn ((contMDiffOn_extend_symm h.domChart_mem_maximalAtlas).mono
          fun y hy => ⟨(𝓡∂ n).symm y, (h.domChart.extend_target (I := 𝓡∂ n) ▸ hy).1,
            (𝓡∂ n).right_inv (h.domChart.extend_target (I := 𝓡∂ n) ▸ hy).2⟩))
      obtain ⟨U, hU, haU, hUφ⟩ := mem_nhdsWithin.1
        (h.domChart.extend_target_mem_nhdsWithin (I := 𝓡∂ n) h.mem_domChart_source)
      rw [range_modelWithCornersEuclideanHalfSpace] at hUφ
      obtain ⟨g, O, hO, haO, hg, hgeq⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
        (EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (e := EuclideanSpace.single 0 1) (by simp) (a := 0) (f := σ ∘ φ.symm) (x := φ x)
        (hc.mono hUφ) (hU.mem_nhds haU)
      -- the chart of the manifold, projected
      let Ψ : N → EuclideanSpace ℝ (Fin n) := fun y => (h.equiv.symm (ψ y)).1
      have hΨ : ContMDiffOn 𝓘(ℝ, E) (𝓡 n) ∞ Ψ ψ.source :=
        (contDiff_fst.comp h.equiv.symm.contDiff).contMDiff.comp_contMDiffOn
          (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas)
      have hΨe : ∀ w ∈ φ.source, Ψ (e w) = φ w := fun w hw => by
        have h1 := h.writtenInCharts (φ.map_source hw)
        rw [comp_apply, comp_apply, φ.left_inv hw] at h1
        show (h.equiv.symm (ψ (e w))).1 = φ w
        rw [show ψ (e w) = h.equiv (φ w, 0) from h1, h.equiv.symm_apply_apply]
      have hA : φ.source ∩ φ ⁻¹' O ∈ 𝓝 x :=
        inter_mem (h.domChart.extend_source_mem_nhds h.mem_domChart_source)
          ((h.domChart.continuousAt_extend h.mem_domChart_source).preimage_mem_nhds
            (hO.mem_nhds haO))
      rw [hemb.isInducing.nhds_eq_comap] at hA
      obtain ⟨B, hB, hBA⟩ := hA
      refine ⟨B ∩ (ψ.source ∩ Ψ ⁻¹' O), inter_mem hB ?_, g ∘ Ψ, ?_, ?_⟩
      · refine (hΨ.continuousOn.isOpen_inter_preimage ψ.open_source hO).mem_nhds
          ⟨h.mem_codChart_source, ?_⟩
        rwa [mem_preimage, hΨe x hxφ]
      · exact (contMDiffOn_iff_contDiffOn.2 hg).comp (hΨ.mono fun y hy => hy.2.1) fun y hy => hy.2.2
      · rintro _ ⟨hy, w, rfl⟩
        obtain ⟨hwφ, hwO⟩ := hBA hy.1
        show g (Ψ (e w)) = σ (invFun e (e w))
        rw [hΨe w hwφ, hinv, hgeq _ hwO ((range_modelWithCornersEuclideanHalfSpace n).le
          (mem_range_self _)), comp_apply, φ.left_inv hwφ])
  exact ⟨S, hS, fun x => (hSe (mem_range_self x)).trans (congrArg σ (hinv x))⟩

end FurtherProofs.PropertyP

end

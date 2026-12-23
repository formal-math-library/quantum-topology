import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.Lemmas.FloerAnalysis.CPT.Setting
import Canon.Published2.HolomorphicStrip

/-!
# Holomorphic strips on parts of the closed strip

The proofs on compactness use maps `v` of the part of the strip `[0, 1] × ℝ` in an open set `D`,
smooth up to the two lines, that solve `∂v/∂s + J ∂v/∂t = 0` on the open strip,
`FloerAnalysis.IsStripSolution`.  There `J` may depend on both coordinates.  When `J = J_s` is a
path of almost complex structures these are the official holomorphic strips on the part of the
closed strip in `D`, `Published2.HolomorphicStrip.IsStripOn`, which solve the equation on the two
lines as well.

## Main results

* `isStripSolution_iff`: the two notions agree for every path of almost complex structures.
-/

open Set Filter FloerAnalysis HeegaardFloer Published2.HolomorphicStrip Bundle
open scoped Manifold ContDiff Topology

namespace Published2.Links.HolomorphicStrip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ℝ → ∀ q : X, TangentSpace 𝓘(ℝ, E) q →L[ℝ] TangentSpace 𝓘(ℝ, E) q}
  {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → X} {T₀ T₁ : Set X}

/-- For a path `J` of almost complex structures and an open set `D`, a map solves the equation of
the proofs on the part of the strip in `D` exactly when it is an official holomorphic strip
there. -/
theorem isStripSolution_iff (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J) (hD : IsOpen D) :
    IsStripSolution T₀ T₁ (fun z => J z.1) D v ↔
      IsStripOn 𝓘(ℝ, E) J T₁ T₀ (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) v := by
  have hU : UniqueDiffOn ℝ (D ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
    rw [inter_comm]
    exact ((uniqueDiffOn_Icc one_pos).prod uniqueDiffOn_univ).inter hD
  have hV : ∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) z =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z := fun z hz =>
    mfderivWithin_of_mem_nhds (mem_of_superset
      ((hD.inter (isOpen_Ioo.prod isOpen_univ)).mem_nhds hz)
      (inter_subset_inter_right _ (prod_mono Ioo_subset_Icc_self Subset.rfl)))
  constructor
  · intro h
    refine ⟨hU, h.contMDiffOn, fun p hp => ⟨?_, ?_, ?_⟩⟩
    · -- the left side is continuous up to the two lines
      set U := D ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
      let e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) (v p)
      have hd := h.contMDiffOn.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn
      let A : ℝ × ℝ → ℝ × ℝ → TangentBundle 𝓘(ℝ, E) X := fun w z =>
        ⟨v z, mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v U z w⟩
      have hw : ∀ w : ℝ × ℝ, Continuous fun z : ℝ × ℝ =>
          (⟨z, w⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) := fun w => by
        have := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
          (continuous_id.prodMk (continuous_const (y := w)))
        rwa [tangentBundleModelSpaceHomeomorph_coe_symm] at this
      have hA : ∀ w, ContinuousOn (A w) U := fun w =>
        hd.comp (hw w).continuousOn fun z hz => hz
      let F : ℝ × TangentBundle 𝓘(ℝ, E) X → TangentBundle 𝓘(ℝ, E) X := fun a =>
        ⟨a.2.1, J a.1 a.2.1 a.2.2⟩
      have hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ) := hJ.2.continuousOn
      have hB : ContinuousOn (fun z => F (z.1, A (0, 1) z)) U :=
        hF.comp (continuous_fst.continuousOn.prodMk (hA _)) fun z hz => ⟨hz.2.1, trivial⟩
      have hep : ∀ C : ℝ × ℝ → TangentBundle 𝓘(ℝ, E) X, ContinuousOn C U → (C p).proj = v p →
          ContinuousWithinAt (fun z => (e (C z)).2) U p := fun C hC hCp => by
        have h1 : ContinuousAt e (C p) := e.continuousAt (e.mem_source.2 (by
          rw [hCp]
          exact FiberBundle.mem_baseSet_trivializationAt' _))
        exact (continuous_snd.continuousAt.comp h1).comp_continuousWithinAt (hC p hp)
      have hg := (hep _ (hA (1, 0)) rfl).add (hep _ hB rfl)
      set V := D ∩ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
      have hVU : V ⊆ U := inter_subset_inter_right _ (prod_mono Ioo_subset_Icc_self Subset.rfl)
      have hpV : p ∈ closure V := hD.inter_closure ⟨hp.1, by
        rw [closure_prod_eq, closure_Ioo one_ne_zero.symm, closure_univ]
        exact hp.2⟩
      have := mem_closure_iff_nhdsWithin_neBot.1 hpV
      have hlin : ∀ x ∈ e.baseSet, ∀ a b : TangentSpace 𝓘(ℝ, E) x,
          (e ⟨x, a⟩).2 + (e ⟨x, b⟩).2 = (e ⟨x, a + b⟩).2 := fun x hx a b =>
        ((e.linear ℝ hx).map_add a b).symm
      have h0 : ∀ᶠ z in 𝓝[V] p, (e (A (1, 0) z)).2 + (e (F (z.1, A (0, 1) z))).2 = 0 := by
        have hbase : ∀ᶠ z in 𝓝[V] p, v z ∈ e.baseSet :=
          ((h.contMDiffOn p hp).continuousWithinAt.mono hVU).eventually
            (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' _))
        filter_upwards [hbase, self_mem_nhdsWithin] with z hz hzV
        refine (hlin _ hz _ _).trans ?_
        have := h.equation z hzV
        rw [← hV z hzV] at this
        exact (congrArg (fun a : TangentSpace 𝓘(ℝ, E) (v z) => (e ⟨v z, a⟩).2) this).trans
          (e.linear ℝ hz).map_zero
      have hp0 : v p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
      have hlim := (hlin _ hp0 _ _).symm.trans
        (tendsto_nhds_unique ((hg.mono hVU).congr' h0) tendsto_const_nhds)
      exact (e.continuousLinearEquivAt ℝ (v p) hp0).injective
        (hlim.trans (map_zero (e.continuousLinearEquivAt ℝ (v p) hp0)).symm)
    · rintro h1
      obtain ⟨s, t⟩ := p
      obtain rfl : s = 1 := h1
      exact h.edge_one t hp.1
    · rintro h0
      obtain ⟨s, t⟩ := p
      obtain rfl : s = 0 := h0
      exact h.edge_zero t hp.1
  · intro h
    refine ⟨hD, h.2.1, fun z hz => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · rw [← hV z hz]
      exact (h.2.2 z ⟨hz.1, Ioo_subset_Icc_self hz.2.1, hz.2.2⟩).1
    · exact (h.2.2 (0, t) ⟨ht, ⟨le_rfl, zero_le_one⟩, trivial⟩).2.2 rfl
    · exact (h.2.2 (1, t) ⟨ht, ⟨zero_le_one, le_rfl⟩, trivial⟩).2.1 rfl

end Published2.Links.HolomorphicStrip

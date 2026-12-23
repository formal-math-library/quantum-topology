/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.CrossedProduct.SectionsStar
import Mathlib.Topology.UrysohnsLemma

/-!
# Local frames with constant sections

Near each point of a locally compact Hausdorff space the frames of a twisting have a continuous
section such that every compact operator is the value of a global section of the bundle of algebras
at all these frames.

## Main results

* `KTheory.CompactOperatorBundle.exists_frames_sections`.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

open Classical in
/-- **Local frames** at which every compact operator is the constant value of a section. -/
theorem exists_frames_sections [T2Space X] [LocallyCompactSpace X] (x₀ : X) :
    ∃ (U : Set X) (s : X → P), IsOpen U ∧ x₀ ∈ U ∧ ContinuousOn s U ∧
      (∀ x ∈ U, τ.proj (s x) = x) ∧ ∀ K : H →L[ℂ] H, IsCompactOperator K →
        ∃ a : τ.Sections, ∀ x ∈ U, a (s x) = K := by
  obtain ⟨V, hV, hx, φ, hφ₁, hφ₂⟩ := τ.exists_trivialization x₀
  obtain ⟨K₀, hK₀, hK₁, hK₂⟩ := exists_compact_between (isCompact_singleton (x := x₀)) hV
    (Set.singleton_subset_iff.2 hx)
  obtain ⟨K₁, hK₃, hK₄, hK₅⟩ := exists_compact_between (isCompact_singleton (x := x₀))
    isOpen_interior hK₁
  obtain ⟨ρ, hρ₁, hρ₀, hρc, -⟩ := exists_continuous_one_zero_of_isCompact hK₃
    isOpen_interior.isClosed_compl (Set.disjoint_compl_right_iff_subset.2 hK₅)
  have hρV : tsupport ρ ⊆ V := by
    refine (closure_minimal (fun x hx' => ?_) hK₀.isClosed).trans hK₂
    by_contra h
    exact hx' (hρ₀ fun h' => h (interior_subset h'))
  have hsV : interior K₁ ⊆ V := interior_subset.trans (hK₅.trans (interior_subset.trans hK₂))
  let s : X → P := fun y => if h : y ∈ V then (φ.symm (⟨y, h⟩, Frame.one)).1
    else (φ.symm (⟨x₀, hx⟩, Frame.one)).1
  have hs (y : V) : s y = (φ.symm (y, Frame.one)).1 := dif_pos y.2
  refine ⟨interior K₁, s, isOpen_interior, hK₄ rfl, ?_, fun y hy => ?_, fun T hT => ?_⟩
  · refine ContinuousOn.mono ?_ hsV
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (φ.symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (Frame.one : Frame H)))))).congr fun y =>
        (hs y).symm
  · rw [hs ⟨y, hsV hy⟩, ← hφ₁, φ.apply_symm_apply]
  let c : P → H →L[ℂ] H := fun q => if h : q ∈ τ.proj ⁻¹' V then (φ ⟨q, h⟩).2.1 T else 0
  have hc (q : τ.proj ⁻¹' V) : c q = (φ q).2.1 T := dif_pos q.2
  have hcon : ContinuousOn c (τ.proj ⁻¹' V) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (Frame.continuous_iff_apply.1 (continuous_snd.comp φ.continuous) T hT).congr fun q =>
      (hc q).symm
  refine ⟨Sections.mk (fun q => (ρ (τ.proj q) : ℂ) • c q) ⟨?_, fun q => ?_, fun q u => ?_,
    fun ε hε => ⟨tsupport ρ, hρc, fun q hq => ?_⟩⟩, fun y hy => ?_⟩
  · refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : τ.proj q ∈ V
    · exact (Complex.continuous_ofReal.comp (ρ.continuous.comp τ.continuous_proj)).continuousAt.smul
        (hcon.continuousAt ((hV.preimage τ.continuous_proj).mem_nhds hq))
    · refine (continuousAt_const (y := (0 : H →L[ℂ] H))).congr ?_
      filter_upwards [((isClosed_tsupport ρ).isOpen_compl.preimage
        τ.continuous_proj).mem_nhds fun h => hq (hρV h)] with q' hq'
      simp [image_eq_zero_of_notMem_tsupport hq']
  · refine IsCompactOperator.smul (f := c q) ?_ _
    by_cases h : q ∈ τ.proj ⁻¹' V
    · rw [hc ⟨q, h⟩]
      exact Frame.isCompactOperator _ hT
    · simp only [c, dif_neg h]
      exact isCompactOperator_zero
  · dsimp only
    rw [τ.proj_act, mul_smul_comm, smul_mul_assoc]
    congr 1
    by_cases h : q ∈ τ.proj ⁻¹' V
    · have h' : τ.act q u ∈ τ.proj ⁻¹' V := by rwa [Set.mem_preimage, τ.proj_act]
      rw [hc ⟨q, h⟩, hc ⟨_, h'⟩, hφ₂ ⟨q, h⟩ u h', Frame.act_apply]
    · have h' : τ.act q u ∉ τ.proj ⁻¹' V := by rwa [Set.mem_preimage, τ.proj_act]
      simp only [c, dif_neg h, dif_neg h', mul_zero, zero_mul]
  · simpa [image_eq_zero_of_notMem_tsupport hq] using hε
  · have h1 : τ.proj (s y) = y := by rw [hs ⟨y, hsV hy⟩, ← hφ₁, φ.apply_symm_apply]
    have h2 : c (s y) = T := by
      rw [hs ⟨y, hsV hy⟩, hc (φ.symm _), φ.apply_symm_apply, Frame.one_apply]
    refine (Sections.mk_apply (τ := τ) _ _ (s y)).trans ?_
    rw [h1, h2, hρ₁ (interior_subset hy)]
    simp

end KTheory.CompactOperatorBundle

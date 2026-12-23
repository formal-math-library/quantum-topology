/-
The intersection form of a bordism on closed two-forms with compact support.
-/
import Canon.Lemmas.Manifold.CechDeRham.BoundarySignature
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.EmbeddedPair
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.TimeChange

/-!
# The intersection form of a bordism

The intersection form of the four-manifold of a bordism, on the classes of closed two-forms with
compact support, is the cup form of the compact cobordism to which half-cylinders are attached.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.IsCompletion.exists_isIntersectionPair`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module AlgebraicTopology QuadraticForm

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {N N' : FloerSlice} {X : Bordism (fun _ : Unit => N) fun _ : Unit => N'}
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {j : N.Space ⊕ N'.Space → W} {f : W → X.Space}

namespace IsCompletion

variable (h : X.IsCompletion oW j f)
include h

/-- The boundary of the cobordism. -/
theorem range_boundary : range j = (𝓡∂ 4).boundary W := h.isOrientedCobordism.2.2.2.1

/-- A bordism can be pushed into the interior of the cobordism. -/
theorem exists_pushIn : ∃ ψ : X.Space × ℝ → X.Space,
    ContMDiff ((𝓘(ℝ, ℝ).prod (𝓡 3)).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ ψ ∧
      (∀ x, ψ (x, 1) = x) ∧ ∀ x, ψ (x, 0) ∈ f '' (𝓡∂ 4).interior W := by
  have (e : Unit ⊕ Unit) : CompactSpace (Sum.elim (fun _ => N) (fun _ => N') e).Space :=
    inferInstance
  obtain ⟨ψ, hψ, h1, h2⟩ := X.areHalfCylinders.exists_pushIn
  refine ⟨ψ, hψ, h1, fun x => ?_⟩
  have hi (p) (hp : p.1 ≤ -1) : X.incoming () p ≠ ψ (x, 0) := fun hpx =>
    h2 x (.inl ()) ⟨p, (show 1 ≤ -1 * p.1 by linarith), hpx⟩
  have ho (p) (hp : 1 ≤ p.1) : X.outgoing () p ≠ ψ (x, 0) := fun hpx =>
    h2 x (.inr ()) ⟨p, (show 1 ≤ 1 * p.1 by linarith), hpx⟩
  obtain ⟨w, hw⟩ : ψ (x, 0) ∈ range f := by
    rw [h.range_eq]
    rintro (⟨p, hp, hpx⟩ | ⟨p, hp, hpx⟩)
    exacts [hi p (le_of_lt hp) hpx, ho p (le_of_lt hp) hpx]
  refine ⟨w, ?_, hw⟩
  rw [← (𝓡∂ 4).compl_boundary, ← h.range_boundary]
  rintro ⟨y | y, rfl⟩
  exacts [hi _ le_rfl ((h.apply_inl y).symm.trans hw), ho _ le_rfl ((h.apply_inr y).symm.trans hw)]

/-- The boundary of the cobordism can be pushed off each compact set. -/
theorem exists_pushOut {K : Set X.Space} (hK : IsCompact K) : ∃ ψ : X.Space × ℝ → X.Space,
    ContMDiff ((𝓘(ℝ, ℝ).prod (𝓡 3)).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ ψ ∧
      (∀ x, ψ (x, 1) = x) ∧ ∀ᶠ y in 𝓝ˢ ((𝓡∂ 4).boundary W), ψ (f y, 0) ∉ K := by
  have (e : Unit ⊕ Unit) : CompactSpace (Sum.elim (fun _ => N) (fun _ => N') e).Space :=
    inferInstance
  obtain ⟨ψ, hψ, h1, h2⟩ := X.areHalfCylinders.exists_pushOut hK
  refine ⟨ψ, hψ, h1, ?_⟩
  have hO : IsOpen (X.incoming () '' {p | p.1 < -1 / 2} ∪ X.outgoing () '' {p | 1 / 2 < p.1}) := by
    refine ((X.incoming ()).isOpen_image_of_subset_source (isOpen_lt continuous_fst
      continuous_const) fun p hp => ?_).union ((X.outgoing ()).isOpen_image_of_subset_source
        (isOpen_lt continuous_const continuous_fst) fun p hp => ?_)
    · rw [X.source_incoming]
      exact (show p.1 < -1 / 2 from hp).trans (by norm_num)
    · rw [X.source_outgoing]
      exact (by norm_num : (0 : ℝ) < 1 / 2).trans hp
  filter_upwards [(hO.preimage h.contMDiff.continuous).mem_nhdsSet.2 (by
    rw [← h.range_boundary]
    rintro _ ⟨y | y, rfl⟩
    · exact .inl ⟨(-1, y), by norm_num, (h.apply_inl y).symm⟩
    · exact .inr ⟨(1, y), by norm_num, (h.apply_inr y).symm⟩)] with w hw
  obtain ⟨p, hp, hpw⟩ | ⟨p, hp, hpw⟩ := hw
  · rw [← hpw]
    exact h2 (.inl ()) p (show 1 / 2 ≤ -1 * p.1 by linarith [show p.1 < -1 / 2 from hp])
  · rw [← hpw]
    exact h2 (.inr ()) p (show 1 / 2 ≤ 1 * p.1 by linarith [show 1 / 2 < p.1 from hp])

/-- **The intersection form of a bordism** is the cup form of the compact cobordism. -/
theorem exists_isIntersectionPair {oX : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) X.Space}
    (ho : oW.Preserves oX f) {z : singularChain W 4} (hz : IsFundamentalCycle oW z)
    {Q : QuadraticForm ℝ (relativeCohomology ℝ W ℝ ((𝓡∂ 4).boundary W) 2)}
    (hQ : ∀ φ : relativeCocycles ℝ W ℝ ((𝓡∂ 4).boundary W) 2, Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) z) :
    ∃ P P', IsIntersectionPair oX P P' ∧ finrank ℝ P = sigPos Q ∧ finrank ℝ P' = sigNeg Q := by
  obtain ⟨A, B, hA, hB, hAQ, hBQ, hAB, hAp, hBn, hspan⟩ := exists_closedForms_sigPos_sigNeg oW hz hQ
  obtain ⟨P, P', hP, h1, h2⟩ := exists_isIntersectionPair_of_push h.contMDiff h.injective ho
    h.exists_pushIn (fun K hK => h.exists_pushOut hK) hAB hAp hBn hspan
  exact ⟨P, P', hP, h1.trans hAQ, h2.trans hBQ⟩

end IsCompletion

end FurtherProofs.InstantonKnot.Bordism

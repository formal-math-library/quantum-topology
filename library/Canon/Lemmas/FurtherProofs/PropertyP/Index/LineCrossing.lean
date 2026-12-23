/-
The spectral flow of a term which moves a line of the kernel across zero.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SmallTerms
import Canon.Lemmas.SpectralFlow.CompactResolvent.Crossing

/-!
# The flow across a kernel of dimension one

Let the kernel of an operator with compact resolvent be a line, and let a bounded symmetric term be
not negative.  If the operator with a multiple of the term has no kernel, for all factors between
`-1` and `1` but zero, then the flow from the factor `-1` to the factor `1` is one.

## Main results

* `FurtherProofs.PropertyP.boundedFlow_eq_one`
-/

open Set AffineMap Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

open SpectralFlow FarTopology.InstantonClosed

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}
  {K L : 𝓗 →L[ℝ] 𝓗}

/-- **The flow across a kernel of dimension one.** -/
theorem boundedFlow_eq_one (hT : CompactResolvent j T) (hL : L ∈ symmOps 𝓗) (hK : K ∈ symmOps 𝓗)
    (hK0 : ∀ v, 0 ≤ ⟪K v, v⟫)
    (hinj : ∀ t ∈ Icc (-1 : ℝ) 1, t ≠ 0 → Function.Injective (perturbed j T (L + t • K))) {p : X}
    (hp : perturbed j T L p = 0) (hp0 : p ≠ 0)
    (hker : ∀ a, perturbed j T L a = 0 → ∃ c : ℝ, a = c • p) :
    boundedFlow j T (L - K) (L + K) = 1 := by
  have hLK : ∀ t : ℝ, L + t • K ∈ symmOps 𝓗 := fun t => add_mem_symmOps hL (smul_mem_symmOps hK t)
  have hpos : 0 < ⟪K (j p), j p⟫ := by
    refine lt_of_le_of_ne (hK0 _) fun h0 => hp0 ?_
    have h1 := norm_sq_le_mul_inner hK hK0 (μ := ‖K‖ + 1) (by positivity) (by linarith) (j p)
    rw [← h0, mul_zero] at h1
    have h2 : K (j p) = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm h1 (sq_nonneg _)))
    refine (injective_iff_map_eq_zero _).1 (hinj 1 (by norm_num) one_ne_zero) p ?_
    rw [one_smul, perturbed_apply, _root_.add_apply, h2, add_zero]
    exact hp
  have hline : ∀ t : ℝ, perturbed j T L + t • (K ∘L j) = perturbed j T (L + t • K) := fun t => by
    ext a
    simp [perturbed_apply, add_assoc]
  obtain ⟨ε, hflow, hε0, hε1⟩ := ((CompactResolvent.eventually_isSpectralFlow_crossing
    (Q := K ∘L j) (fun t => hline t ▸ compactResolvent_perturbed hT (hLK t)) hp hker hpos).and
      (Ioc_mem_nhdsGT one_pos)).exists
  have h1 : boundedFlow j T (L + (-ε) • K) (L + ε • K) = 1 := by
    refine segmentFlow_eq (hflow.congr_family fun t _ => ?_)
    rw [hline, lineMap_apply_module]
    congr 2
    module
  have h2 : ∀ s t : ℝ, (∀ r ∈ Icc (0 : ℝ) 1, lineMap s t r ∈ Icc (-1 : ℝ) 1 ∧
      lineMap s t r ≠ 0) → boundedFlow j T (L + s • K) (L + t • K) = 0 := fun s t h =>
    boundedFlow_eq_zero hT (hLK s) (hLK t) fun r hr => by
      have h3 : lineMap (L + s • K) (L + t • K) r = L + (lineMap s t r : ℝ) • K := by
        simp only [lineMap_apply_module, smul_eq_mul]
        module
      rw [h3]
      exact hinj _ (h r hr).1 (h r hr).2
  have h3 := h2 (-1) (-ε) fun r hr => by
    have h4 := (convex_Icc (-1) (-ε)).lineMap_mem (left_mem_Icc.2 (by linarith))
      (right_mem_Icc.2 (by linarith)) hr
    exact ⟨⟨h4.1, by linarith [h4.2]⟩, by linarith [h4.2]⟩
  have h4 := h2 ε 1 fun r hr => by
    have h4 := (convex_Icc ε 1).lineMap_mem (left_mem_Icc.2 hε1) (right_mem_Icc.2 hε1) hr
    exact ⟨⟨by linarith [h4.1], h4.2⟩, (hε0.trans_le h4.1).ne'⟩
  have h5 := boundedFlow_add hT (hLK (-1)) (hLK (-ε)) (hLK ε)
  have h6 := boundedFlow_add hT (hLK (-1)) (hLK ε) (hLK 1)
  rw [neg_one_smul, one_smul, ← sub_eq_add_neg] at h6
  rw [neg_one_smul, ← sub_eq_add_neg] at h3 h5
  rw [one_smul] at h4
  omega

end FurtherProofs.PropertyP

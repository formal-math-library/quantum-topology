/-
Regular structures for a submanifold and its small pushes.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Volume
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckPath
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckSolution
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PushedPoints

/-!
# A submanifold and its small pushes

A Lagrangian submanifold of the product of a fibre with planes is pushed by the flow of a function
that is a Morse function on it and turns the planes far out.  For small times there are structures
near the complex one which are regular for the submanifold and its push.

## Main result

* `SymplecticKhovanov.IsPoleTarget.eventually_exists_isRegularPush`: the structures.
-/

open Set Filter Function HeegaardFloer EmbeddedKahler FloerAnalysis FurtherProofs.SeidelSmith
open SeidelSmith Metric FurtherTheory.SymplecticKhovanov
open Manifold.IsChartExtension (restrictPath)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

namespace SymplecticKhovanov

variable {n N : ℕ} {M Z X : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace Z] [ChartedSpace (Fin (2 * n) → ℂ) Z] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X]
  {ι : M → Slice n} {κ : Z → Slice n} {j : M → X} {i : Z → X} {s : ℝ}

/-- **A submanifold and its small pushes** have regular structures near the complex one. -/
theorem IsPoleTarget.eventually_exists_isRegularPush [T2Space X] [SecondCountableTopology X]
    (h : IsPoleTarget ι κ j i) (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hμ : Injective μ)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ)
    (hY : range ι = fibre n μ) (hs : 0 < s) {V P : Set (PlaneSpace (Slice n) N)}
    {θ H : PlaneSpace (Slice n) N → ℝ} {k : PlaneSpace (Slice n) N → ℕ} {R : ℝ}
    (hV : IsGradedLagrangian (overPlanes (range ι) N) (planeVolume N (fibreVolume n)) V θ)
    (hVc : IsClosed V) (hVb : Bornology.IsBounded (WithLp.fst '' V)) {e : ℂ} (he : e ≠ 0)
    (he' : (e ^ 2).im = 0) (hVa : ∀ p ∈ V, ∀ k, s * R ≤ ‖p.snd k‖ → (e * (p.snd k) ^ 2).im = 0)
    (hf : IsMorseOn V H P k) {Φ : ℝ × PlaneSpace (Slice n) N → PlaneSpace (Slice n) N}
    (hΦ : IsLevelFlow (fun p => fibreEquation n (μ, p.fst)) (overPlanes (range ι) N) H Φ)
    {F : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)} {C : Set M} (hC : IsCompact C) {S : Set ℂ}
    (hF : IsPlaneFlow (d := 2 * n) (planesEmbedding s N ι) C S R 1 F)
    (hFΦ : ∀ t p, planesEmbedding s N ι (F t p) = Φ (t, planesEmbedding s N ι p))
    {c : ℝ} (hc : 1 < c) {B₀ : Set (M × (Fin N → ℂ))} (hB₀ : IsCompact B₀)
    (hPB₀ : planesEmbedding s N ι ⁻¹' P ⊆ interior B₀) : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      F (-σ) '' (planesEmbedding s N ι ⁻¹' V) ∩ planesEmbedding s N ι ⁻¹' V =
        planesEmbedding s N ι ⁻¹' P ∧
      ∃ K, IsRegularPush hs hι j c (planesEmbedding s N ι ⁻¹' V) F σ
          (fun p => k (planesEmbedding s N ι p)) K ∧
        IsTamedStructure (planesEmbedding s N ι) B₀ (restrictPath (Prod.map j id) K) := by
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
  have hreg : IsRegularFibre (fun y => fibreEquation n (μ, y)) (range ι) :=
    hY ▸ isRegularFibre_fibre hn' hμ
  have hη : IsVolumeFormOn (range ι) (fibreVolume n) := hY ▸ isVolumeFormOn_fibre hn' hμ
  have hιc : Topology.IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  set ψ : M × (Fin N → ℂ) → PlaneSpace (Slice n) N := planesEmbedding s N ι
  have hψ : IsKahlerEmbedding (d := 2 * n + N) ψ := isKahlerEmbedding_planesEmbedding hs hι
  have hinj : Injective ψ := hψ.1.isEmbedding.injective
  have hV4 : ∀ p ∈ V, ∀ k, s * R ≤ ‖p.snd k‖ → ((p.snd k) ^ 4).im = 0 := fun p hp k hk => by
    have h1 := hVa p hp k hk
    have h2 : (e ^ 2).re ≠ 0 := fun h2 => pow_ne_zero 2 he (Complex.ext h2 he')
    have h3 : e ^ 2 * (p.snd k) ^ 4 = (e * (p.snd k) ^ 2) * (e * (p.snd k) ^ 2) := by ring
    have h4 := congrArg Complex.im h3
    rw [Complex.mul_im, Complex.mul_im, h1, he', mul_zero, zero_mul, zero_mul, add_zero,
      add_zero] at h4
    exact (mul_eq_zero.1 h4).resolve_left h2
  -- the first coordinates lie in a compact subset
  obtain ⟨ρ, hρ⟩ := ((hC.image hιc.continuous).isBounded.union hVb).exists_norm_le
  have hB : IsCompact (ι ⁻¹' closedBall 0 ρ) :=
    hιc.isCompact_preimage (isCompact_closedBall (0 : Slice n) ρ)
  have hfst (p : M × (Fin N → ℂ)) (hp : p ∈ ψ ⁻¹' V) : ι p.1 ∈ closedBall (0 : Slice n) ρ :=
    mem_closedBall_zero_iff.2 (hρ _ (.inr (mem_image_of_mem WithLp.fst hp)))
  obtain ⟨R', hR'⟩ := (hB₀.image continuous_snd).isBounded.exists_norm_le
  -- exact submanifolds are isotropic
  have hiso {T : Set (M × (Fin N → ℂ))} {g : PlaneSpace (Slice n) N → ℝ} (hg : ContDiff ℝ ∞ g)
      (hT : IsPrimitiveOn ((1 / 2 : ℝ) • imInner (PlaneSpace (Slice n) N)) g (ψ '' T))
      (hTf : GLUB.IsFlattened (d := 2 * n + N) T) : ∀ x ∈ T,
        ∀ v ∈ tangentVectors (d := 2 * n + N) T x, ∀ w ∈ tangentVectors (d := 2 * n + N) T x,
          inducedForm ψ x v w = 0 := by
    have h1 := isExactSubset_of_primitive hψ (L₀ := ψ '' T) hg fun y hy v hv => by
      have h2 := LinearMap.eqOn_span (f := (fderiv ℝ g y).toLinearMap)
        (g := (((1 / 2 : ℝ) • imInner (PlaneSpace (Slice n) N)) y).toLinearMap)
        (fun w hw => (hT y hy w hw).symm) hv
      exact h2.trans (half_imInner_apply y v)
    rw [preimage_image_eq _ hinj] at h1
    exact h1.inducedForm_eq_zero hψ hTf
  filter_upwards [eventually_push_planes hreg hι (finrank_slice_eq_add n) hs hη hV hVc hVb he hVa hf
    hΦ hFΦ hF] with σ ⟨g, h1, h2, h3, h4⟩
  have hfin : (F (-σ) '' (ψ ⁻¹' V) ∩ ψ ⁻¹' V).Finite := h2 ▸ hf.finite.preimage hinj.injOn
  obtain ⟨gα, gβ, B₁, hB₁⟩ := exists_isConfinedPair_push hreg hι hs hV hVc hVb hC hV4 hf.contDiff hΦ
    hFΦ hF h1 hfin (hB₀.image continuous_fst) (R' := R')
  have hc₀ := hB₁ _ (isTamedStructure_complexStructurePath hψ)
  have hfst' : ∀ p ∈ F (-σ) '' (ψ ⁻¹' V), ι p.1 ∈ closedBall (0 : Slice n) ρ := by
    rintro _ ⟨q, hq, rfl⟩
    by_cases hqC : (F (-σ) q).1 ∈ C
    · exact mem_closedBall_zero_iff.2 (hρ _ (.inl (mem_image_of_mem ι hqC)))
    · rw [← hF.fst_eq σ _ (.inl hqC), ← hF.add, add_neg_cancel, hF.zero]
      exact hfst q hq
  obtain ⟨C', hC', K, hK⟩ := h.exists_isNeckPath hι hκ hs h1 hc₀.isClosed_fst hc₀.isClosed_snd hfin
    hB hfst' hfst (hiso hc₀.contDiff_fst hc₀.isPrimitiveOn_fst h1.flattened_fst)
    (hiso hc₀.contDiff_snd hc₀.isPrimitiveOn_snd h1.flattened_snd) isOpen_interior (h2 ▸ hPB₀)
    (isOpen_Ioo (a := (2 / 3 : ℝ)) (b := 1)) ⟨4 / 5, by norm_num, by norm_num⟩ hc (p := 4)
    (by norm_num) (by simp)
  have hK' := hK.isTamedStructure.mono (hC'.trans interior_subset)
  refine ⟨h2, K, ⟨h1, ⟨g, θ ∘ ψ, h3, h4⟩, ⟨C', hK⟩, _, gα, gβ, B₁, hB₁ _ (hK'.mono fun p hp =>
    ⟨mem_image_of_mem _ hp, fun k => (norm_le_pi_norm p.2 k).trans
      (hR' _ (mem_image_of_mem _ hp))⟩), fun t ht x a ha => ?_⟩, hK'⟩
  exact (hK.isTamedStructure.pos t ht x a ha).trans_eq (taming_half_imInner ψ _ a).symm

end SymplecticKhovanov

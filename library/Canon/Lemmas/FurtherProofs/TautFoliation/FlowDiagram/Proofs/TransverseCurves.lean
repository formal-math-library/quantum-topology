/-
Curves on a closed surface are moved until they cross the zeros of a function.
-/
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.GenericParameter
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits

/-!
# Curves in general position on a surface

Let a smooth function on a closed manifold have a nonzero differential on a closed set of zeros.
Then there is a flow which, for arbitrarily small times, moves finitely many curves until they cross
this set with nonzero speed.  The flow may be required to fix a closed set on which the curves
already do so.

## Main results

* `FurtherProofs.TautFoliation.exists_flow_crossing`.
-/

noncomputable section

open Set Filter Function Topology
open Canon (IsFlowOf exists_isFlowOf)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- **Curves in general position.** -/
theorem exists_flow_crossing {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X] [T2Space X] [CompactSpace X]
    {ι : Type*} [Finite ι] {c : ι → ℝ → X} (hc : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ (c i))
    {K : Set ℝ} (hK : IsCompact K) {f : X → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f)
    {B : Set X} (hB : IsClosed B) (hf0 : ∀ z ∈ B, f z = 0)
    (hfd : ∀ z ∈ B, mfderiv (𝓡 n) 𝓘(ℝ) f z ≠ 0) {S : Set X} (hS : IsClosed S)
    (hcS : ∀ i, ∀ t ∈ K, c i t ∈ S → c i t ∈ B → deriv (fun s => f (c i s)) t ≠ 0) :
    ∃ (Y : X → EuclideanSpace ℝ (Fin n)) (ψ : ℝ → X → X), IsFlowOf ψ Y ∧
      (∀ z ∈ S, ∀ r, ψ r z = z) ∧
      ∃ᶠ r in 𝓝[≠] 0, ∀ i, ∀ t ∈ K, ψ r (c i t) ∈ B → deriv (fun s => f (ψ r (c i s))) t ≠ 0 := by
  obtain ⟨Y₀, hY₀, hY₁⟩ := Manifold.exists_field_mfderiv_eq_one hf hB hfd
  obtain ⟨χ, hχ, hχs, -⟩ := hS.isOpen_compl.exists_contMDiff_support_eq (𝓡 n) (n := ⊤)
  have hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun x => (⟨x, χ x • Y₀ x⟩ : TangentBundle (𝓡 n) X) := hχs.smul_section hY₀
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf (X := fun x => χ x • Y₀ x) hY
  refine ⟨_, ψ, hψ, fun z hz r => hψ.eq_self_of_field_eq_zero hY ?_ r, ?_⟩
  · exact (congrArg (· • Y₀ z) (notMem_support.1 fun h => (hχ ▸ h) hz)).trans (zero_smul ℝ _)
  set g : ι → ℝ × ℝ → ℝ := fun i p => f (ψ p.1 (c i p.2)) with hgdef
  have hψc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ fun p : ℝ × ℝ => ψ p.1 (c i p.2) := fun i =>
    hψ.contMDiff.comp (contDiff_fst.contMDiff.prodMk ((hc i).comp contDiff_snd.contMDiff))
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i => (hf.comp (hψc i)).contDiff
  refine (ContactClass.frequently_forall_notMem (κ := ι) (B := fun i => {p : ℝ × ℝ |
    ψ p.1 (c i p.2) ∈ B ∧ deriv (fun s => f (ψ p.1 (c i s))) p.2 = 0}) hK fun i t ht => ?_).mono
      fun r hr i t ht h h0 => hr i t ht ⟨h, h0⟩
  have hg2 : ContDiffAt ℝ 2 (g i) (0, t) := contDiffAt_infty.1 (hg i).contDiffAt 2
  have hev := ContactClass.eventually_deriv_eq hg2
  by_cases hB0 : c i t ∈ B
  swap
  · refine ContactClass.isThinAt_of_eventually_notMem (eventually_nhdsWithin_of_eventually_nhds ?_)
    have h : ψ (0 : ℝ) (c i t) ∈ Bᶜ := by rwa [hψ.map_zero]
    filter_upwards [(hψc i).continuous.continuousAt.eventually_mem (x := (0, t))
      (hB.isOpen_compl.mem_nhds h)] with p hp hp'
    exact hp hp'.1
  refine (ContactClass.isThinAt_double_zeros hg2 fun _ h0 => ?_).mono ?_
  · have h1 : deriv (fun s => f (c i s)) t = 0 := by
      have h := hev.self_of_nhds.1.trans h0
      simpa only [hgdef, hψ.map_zero] using h
    have hχc : χ (c i t) ≠ 0 := by
      rw [← mem_support, hχ]
      exact fun h => hcS i t ht h hB0 h1
    have h2 := hψ.hasDerivAt_comp (hf.mdifferentiable (by simp)) (c i t) 0
    have h3 := (((hg i).differentiable (by simp) (0, t)).hasFDerivAt.comp (0 : ℝ)
      (hasFDerivAt_prodMk_left (0 : ℝ) t)).hasDerivAt
    have h4 := h3.unique h2
    rw [hψ.map_zero] at h4
    refine ne_of_eq_of_ne (h4.trans ((map_smul _ _ _).trans ?_)) hχc
    exact (congrArg (χ (c i t) • ·) (hY₁ _ hB0)).trans (mul_one _)
  · filter_upwards [hev] with p hp hp'
    exact ⟨hf0 _ hp'.1, hp.1.symm.trans hp'.2⟩

end FurtherProofs.TautFoliation

end

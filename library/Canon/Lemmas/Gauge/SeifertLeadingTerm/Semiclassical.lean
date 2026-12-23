/-
The sum over flat connections through the sum over classes of representations.
-/
import Canon.Gauge.ChernSimons
import Canon.Gauge.GaugeEquivalence
import Canon.Gauge.Irreducible
import Canon.Gauge.ReidemeisterTorsion
import Canon.Gauge.SpectralFlow
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Parameters

/-!
# The semiclassical sum from the classes

If the irreducible flat connections up to gauge correspond to the classes, and the Chern-Simons
invariant, the spectral flow modulo four and the torsion of a connection are those of its class,
then the sum over representatives of the connections is the sum over the classes.

## Main results

* `Gauge.SeifertLeadingTerm.tendsto_sub_semiclassical`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertLeadingTerm

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **The semiclassical sum is the sum over the classes.** -/
theorem tendsto_sub_semiclassical (p : Fin 3 → ℕ) (q : Fin 3 → ℤ)
    (o : Manifold.Orientation (𝓡 3) M)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    {Rel : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) → ℕ × (Fin 3 → ℕ) → Prop}
    (hclass : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → A.IsIrreducible → ∃ d ∈ classes p q, Rel A d)
    (hsurj : ∀ d ∈ classes p q, ∃ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat ∧ A.IsIrreducible ∧ Rel A d)
    (hinj : ∀ A A' : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → A.IsIrreducible → A'.IsFlat → A'.IsIrreducible →
      ∀ d ∈ classes p q, Rel A d → Rel A' d → GaugeEquivalent A A')
    (hgauge : ∀ A A' : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → A'.IsFlat → GaugeEquivalent A A' →
      ∀ d ∈ classes p q, ∀ d' ∈ classes p q, Rel A d → Rel A' d' → d = d')
    (hrefl : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → GaugeEquivalent A A)
    (hcs : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → A.IsIrreducible → ∀ d ∈ classes p q, Rel A d →
        ∃ n : ℤ, chernSimons o A = (csValue p q d + n : ℝ))
    (htau : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → A.IsIrreducible → ∀ d ∈ classes p q, Rel A d →
      ∀ (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ))
        (h : ∀ j, Module.Basis (Fin 0) ℝ (A.twistedCohomology j)) (t : ℝ),
        IsReidemeisterTorsion A B h t → Real.sqrt t = amplitude p d)
    (hflow : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → A.IsIrreducible → ∀ d ∈ classes p q, Rel A d →
      ∀ i : ZMod 8, IsSpectralFlow g o A i → (i.val : ℤ) ≡ flowValue p q d [ZMOD 4])
    {F : ℕ → ℂ}
    (hF : Tendsto (fun k : ℕ => F k - 1 / 2 * Complex.exp (-3 * Real.pi * Complex.I / 4) *
      ∑ d ∈ classes p q, summand p q d (k + 2)) atTop (nhds 0))
    {S : Set (Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ))}
    (hS : ∀ A ∈ S, A.IsFlat ∧ A.IsIrreducible)
    (huniq : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → A.IsIrreducible → ∃! B, B ∈ S ∧ GaugeEquivalent A B)
    {sf : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) → ZMod 8}
    (hsf : ∀ A ∈ S, IsSpectralFlow g o A (sf A))
    {τ : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) → ℝ}
    (hτ : ∀ A ∈ S, ∃ (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ))
      (h : ∀ j, Module.Basis (Fin 0) ℝ (A.twistedCohomology j)),
      IsReidemeisterTorsion A B h (τ A)) :
    Tendsto
      (fun k : ℕ => F k - 1 / 2 * Complex.exp (-3 * Real.pi * Complex.I / 4) *
        ∑ᶠ A ∈ S,
          Complex.exp (2 * Real.pi * Complex.I * chernSimons o A * (k + 2)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((sf A).val : ℂ) / 4) *
          (Real.sqrt (τ A) : ℂ))
      atTop (nhds 0) := by
  classical
  choose! cl hcl hrel using fun A hA => hclass A (hS A hA).1 (hS A hA).2
  have hInj : Set.InjOn cl S := fun A hA A' hA' he => by
    obtain ⟨B, -, hB⟩ := huniq A (hS A hA).1 (hS A hA).2
    exact (hB A ⟨hA, hrefl A (hS A hA).1⟩).trans (hB A' ⟨hA', hinj A A' (hS A hA).1 (hS A hA).2
      (hS A' hA').1 (hS A' hA').2 _ (hcl A hA) (hrel A hA) (he ▸ hrel A' hA')⟩).symm
  have hfin : S.Finite :=
    Set.Finite.of_finite_image (((classes p q).finite_toSet).subset
      (Set.image_subset_iff.2 hcl)) hInj
  refine hF.congr fun k => ?_
  refine congrArg (fun z => F k - 1 / 2 * Complex.exp (-3 * Real.pi * Complex.I / 4) * z) ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine (Finset.sum_bij (fun A _ => cl A) (fun A hA => hcl A (hfin.mem_toFinset.1 hA))
    (fun A hA A' hA' he => hInj (hfin.mem_toFinset.1 hA) (hfin.mem_toFinset.1 hA') he)
    (fun d hd => ?_) fun A hA => ?_).symm
  · obtain ⟨A, hA, hAi, hAd⟩ := hsurj d hd
    obtain ⟨B, ⟨hB, hAB⟩, -⟩ := huniq A hA hAi
    exact ⟨B, hfin.mem_toFinset.2 hB, (hgauge A B hA (hS B hB).1 hAB d hd _ (hcl B hB) hAd
      (hrel B hB)).symm⟩
  · rw [hfin.mem_toFinset] at hA
    obtain ⟨hAf, hAi⟩ := hS A hA
    obtain ⟨n, hn⟩ := hcs A hAf hAi _ (hcl A hA) (hrel A hA)
    obtain ⟨B, h, ht⟩ := hτ A hA
    rw [summand, htau A hAf hAi _ (hcl A hA) (hrel A hA) B h _ ht,
      exp_eq_neg_I_zpow (hflow A hAf hAi _ (hcl A hA) (hrel A hA) _ (hsf A hA)), hn]
    congr 2
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨n * (k + 2), by push_cast; ring⟩

end Gauge.SeifertLeadingTerm

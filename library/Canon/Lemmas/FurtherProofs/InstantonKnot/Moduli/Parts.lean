/-
An integral through measurable parts of parametrisations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Convergence

/-!
# Integrals through measurable parts of parametrisations

A space that is covered by countably many parametrised parts is covered once by measurable parts of
the parametrisations, and integrals over the space are sums of integrals over such parts.

## Main results

* `FurtherProofs.InstantonKnot.IsDensityChart.exists_parts`: the parts.
* `FurtherProofs.InstantonKnot.IsDensityChart.hasSum_setIntegral`: the integral is a sum.
-/

open MeasureTheory Set

namespace FurtherProofs.InstantonKnot.IsDensityChart

variable {E S : Type*} [MeasurableSpace E] [MeasurableSpace S] {μ : Measure S} {ν : Measure E}
  {V : ℕ → Set E} {φ : ℕ → E → S} {g : ℕ → E → ℝ} (hφ : ∀ n, IsDensityChart μ ν (V n) (φ n) (g n))

include hφ

/-- **A covered set is covered once** by measurable parts of the parametrisations. -/
theorem exists_parts (hcov : ∀ x, ∃ n, ∃ s ∈ V n, φ n s = x) :
    ∃ K : ℕ → Set E, (∀ n, MeasurableSet (K n) ∧ K n ⊆ V n) ∧
      ∀ x, ∃! p : ℕ × E, p.2 ∈ K p.1 ∧ φ p.1 p.2 = x := by
  classical
  refine ⟨fun n => V n ∩ φ n ⁻¹' (⋃ m < n, φ m '' V m)ᶜ, fun n => ⟨?_, inter_subset_left⟩,
    fun x => ?_⟩
  · exact (hφ n).measurableSet_inter_preimage (.compl (.biUnion (to_countable _) fun m _ =>
      (hφ m).measurableSet_image (hφ m).measurableSet subset_rfl))
  obtain ⟨s, hs, hx⟩ := Nat.find_spec (hcov x)
  refine ⟨(_, s), ⟨⟨hs, fun h => ?_⟩, hx⟩, ?_⟩
  · obtain ⟨m, hm, hx'⟩ := mem_iUnion₂.1 h
    exact Nat.find_min (hcov x) hm (hx ▸ hx')
  · rintro ⟨m, t⟩ ⟨⟨ht, hm⟩, hx'⟩
    obtain rfl : m = Nat.find (hcov x) := le_antisymm
      (le_of_not_gt fun h => hm (mem_biUnion h ⟨s, hs, hx.trans hx'.symm⟩))
      (Nat.find_min' (hcov x) ⟨t, ht, hx'⟩)
    exact congrArg _ (injOn_iff_injective.2 (hφ _).measurableEmbedding.injective ht hs
      (hx'.trans hx.symm))

/-- **The integral is the sum of the integrals over parts** that cover the space once. -/
theorem hasSum_setIntegral {K : ℕ → Set E} (hK : ∀ n, MeasurableSet (K n) ∧ K n ⊆ V n)
    (hcov : ∀ x, ∃! p : ℕ × E, p.2 ∈ K p.1 ∧ φ p.1 p.2 = x) {h : S → ℝ} (hh : Integrable h μ) :
    (∀ n, IntegrableOn (fun s => g n s * h (φ n s)) (K n) ν) ∧
      (Summable fun n => ∫ s in K n, |g n s * h (φ n s)| ∂ν) ∧
        HasSum (fun n => ∫ s in K n, g n s * h (φ n s) ∂ν) (∫ x, h x ∂μ) := by
  have hsum {f : S → ℝ} (hf : Integrable f μ) :
      HasSum (fun n => ∫ s in K n, g n s * f (φ n s) ∂ν) (∫ x, f x ∂μ) := by
    have hU : ⋃ n, φ n '' K n = univ := eq_univ_of_forall fun x =>
      let ⟨p, hp, _⟩ := hcov x
      mem_iUnion.2 ⟨p.1, p.2, hp⟩
    have hd : Pairwise (Function.onFun Disjoint fun n => φ n '' K n) := fun m n hmn =>
      disjoint_left.2 fun x ⟨s, hs⟩ ⟨t, ht⟩ =>
        hmn (congrArg Prod.fst ((hcov x).unique (y₁ := (m, s)) (y₂ := (n, t)) hs ht))
    simpa only [hU, setIntegral_univ, fun n => (hφ n).setIntegral_image (hK n).1 (hK n).2 f] using
      hasSum_integral_iUnion (fun n => (hφ n).measurableSet_image (hK n).1 (hK n).2) hd
        hf.integrableOn
  refine ⟨fun n => ((hφ n).integrableOn_image_iff (hK n).1 (hK n).2 h).1 hh.integrableOn,
    (hsum hh.abs).summable.congr fun n => setIntegral_congr_fun (hK n).1 fun s hs => ?_, hsum hh⟩
  simp only [abs_mul, abs_of_nonneg ((hφ n).nonneg ((hK n).2 hs))]

end FurtherProofs.InstantonKnot.IsDensityChart

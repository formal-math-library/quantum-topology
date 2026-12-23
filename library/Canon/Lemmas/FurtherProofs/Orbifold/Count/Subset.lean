/-
Problems over orbifolds with the same number of solutions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Basic

/-!
# Numbers of solutions and representatives over orbifolds

## Main results

* `FurtherProofs.Orbifold.Problem.count_congr`: the numbers of two problems agree.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] {𝒯 : Theory T V D} {Λ Φ Φ' : Type*}
  [FiniteDimensional ℝ D] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] {P : Problem 𝒯 Λ Φ} {P' : Problem 𝒯 Λ Φ'}
  {K K' : Set (Λ × (M → V))}

/-- **The numbers of solutions of two problems agree** if each regular solution of one of them is
equivalent to a regular solution of the other one, with the same sign. -/
theorem count_congr {σ σ' : Λ × (M → V) → ℤ}
    (hσ : ∀ z ∈ P.solutions K, ∀ w ∈ P.solutions K, z.1 = w.1 → 𝒯.IsGaugeEquivalent z.2 w.2 →
      P.IsRegular z → P.IsRegular w ∧ σ z = σ w)
    (hσ' : ∀ z ∈ P'.solutions K', ∀ w ∈ P'.solutions K', z.1 = w.1 → 𝒯.IsGaugeEquivalent z.2 w.2 →
      P'.IsRegular z → P'.IsRegular w ∧ σ' z = σ' w)
    (h : ∀ z ∈ P.solutions K, P.IsRegular z → ∃ w ∈ P'.solutions K', w.1 = z.1 ∧
      𝒯.IsGaugeEquivalent w.2 z.2 ∧ P'.IsRegular w ∧ σ' w = σ z)
    (h' : ∀ w ∈ P'.solutions K', P'.IsRegular w → ∃ z ∈ P.solutions K, z.1 = w.1 ∧
      𝒯.IsGaugeEquivalent z.2 w.2 ∧ P.IsRegular z) : P.count K σ = P'.count K' σ' := by
  classical
  let A := {c : Quotient (P.setoid K) | P.IsRegular c.out.1}
  let A' := {c : Quotient (P'.setoid K') | P'.IsRegular c.out.1}
  have h1 : P.count K σ = ∑ᶠ c : A, σ c.1.out.1 := by
    rw [finsum_set_coe_eq_finsum_mem A (f := fun c => σ c.out.1), finsum_mem_def]
    exact finsum_congr fun c => (indicator_apply A (fun c => σ c.out.1) c).symm
  have h2 : P'.count K' σ' = ∑ᶠ c : A', σ' c.1.out.1 := by
    rw [finsum_set_coe_eq_finsum_mem A' (f := fun c => σ' c.out.1), finsum_mem_def]
    exact finsum_congr fun c => (indicator_apply A' (fun c => σ' c.out.1) c).symm
  choose f hf hf1 hf2 hf3 hf4 using fun c : A => h _ c.1.out.2 c.2
  let q (c : A) : Quotient (P'.setoid K') := ⟦⟨f c, hf c⟩⟧
  have h3 (c : A) : (q c).out.1.1 = (f c).1 ∧ 𝒯.IsGaugeEquivalent (q c).out.1.2 (f c).2 :=
    Quotient.mk_out (s := P'.setoid K') _
  have h4 (c : A) : P'.IsRegular (q c).out.1 ∧ σ' (f c) = σ' (q c).out.1 :=
    hσ' _ (hf c) _ (q c).out.2 (h3 c).1.symm (𝒯.equivalence.symm (h3 c).2) (hf3 c)
  rw [h1, h2]
  refine finsum_eq_of_bijective (fun c => ⟨q c, (h4 c).1⟩ : A → A') ⟨fun c c' hc => ?_, fun c => ?_⟩
    fun c => (hf4 c).symm.trans (h4 c).2
  · obtain ⟨h5, h6⟩ := Quotient.exact (s := P'.setoid K') (congrArg Subtype.val hc)
    refine Subtype.ext ?_
    rw [← Quotient.out_eq c.1, ← Quotient.out_eq c'.1]
    exact Quotient.sound (s := P.setoid K) ⟨(hf1 c).symm.trans (h5.trans (hf1 c')),
      𝒯.equivalence.trans (𝒯.equivalence.symm (hf2 c)) (𝒯.equivalence.trans h6 (hf2 c'))⟩
  · obtain ⟨z, hz, h5, h6, h7⟩ := h' _ c.1.out.2 c.2
    let a : Quotient (P.setoid K) := ⟦⟨z, hz⟩⟧
    have h8 : a.out.1.1 = z.1 ∧ 𝒯.IsGaugeEquivalent a.out.1.2 z.2 :=
      Quotient.mk_out (s := P.setoid K) _
    let b : A := ⟨a, (hσ _ hz _ a.out.2 h8.1.symm (𝒯.equivalence.symm h8.2) h7).1⟩
    refine ⟨b, Subtype.ext (Eq.trans (Quotient.sound (s := P'.setoid K') ?_) (Quotient.out_eq c.1))⟩
    exact ⟨(hf1 b).trans (h8.1.trans h5), 𝒯.equivalence.trans (hf2 b) (𝒯.equivalence.trans h8.2 h6)⟩

end FurtherProofs.Orbifold.Problem

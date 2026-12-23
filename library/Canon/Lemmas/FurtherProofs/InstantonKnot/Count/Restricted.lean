/-
The number of solutions with a property.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Parts

/-!
# The number of solutions with a property

Gauge transformations may keep a property of the solutions of a problem.  The number of solutions
with this property is the sum of their signs over all solutions.

## Main results

* `FurtherProofs.InstantonKnot.Problem.count_eq_one`: the solutions which are equivalent to one.
* `FurtherProofs.InstantonKnot.Problem.count_sep`: the solutions with a property.
-/

open scoped ContDiff
open Manifold Set

noncomputable section

namespace FurtherProofs.InstantonKnot.Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] {𝒯 : Theory T V D} {Λ Φ : Type*} [FiniteDimensional ℝ D]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {P : Problem 𝒯 Λ Φ}
  {K : Set (Λ × (M → V))}

/-- **Equivalent regular solutions** are counted once. -/
theorem count_eq_one (hr : ∀ z ∈ P.solutions K, ∀ w ∈ P.solutions K, z.1 = w.1 →
      𝒯.IsGaugeEquivalent z.2 w.2 → P.IsRegular z → P.IsRegular w) {w : Λ × (M → V)}
    (hw : w ∈ P.solutions K) (h : P.IsRegular w)
    [DecidablePred fun z : Λ × (M → V) => z.1 = w.1 ∧ 𝒯.IsGaugeEquivalent z.2 w.2] :
    P.count K (fun z => if z.1 = w.1 ∧ 𝒯.IsGaugeEquivalent z.2 w.2 then 1 else 0) = 1 := by
  let c : Quotient (P.setoid K) := ⟦⟨w, hw⟩⟧
  obtain ⟨h1, h2⟩ := Quotient.mk_out (s := P.setoid K) ⟨w, hw⟩
  refine (finsum_eq_single _ c fun d hd => ?_).trans
    ((if_pos (hr w hw _ c.out.2 h1.symm (𝒯.equivalence.symm h2) h)).trans (if_pos ⟨h1, h2⟩))
  have h3 : ¬(d.out.1.1 = w.1 ∧ 𝒯.IsGaugeEquivalent d.out.1.2 w.2) := fun h =>
    hd (d.out_eq.symm.trans (Quotient.sound (s := P.setoid K) h))
  simp only [if_neg h3, ite_self]

variable {σ : Λ × (M → V) → ℤ} {p : Λ × (M → V) → Prop} [DecidablePred p]
  (hσ : ∀ z ∈ P.solutions K, ∀ w ∈ P.solutions K, z.1 = w.1 → 𝒯.IsGaugeEquivalent z.2 w.2 →
    P.IsRegular z → P.IsRegular w ∧ σ z = σ w)
  (hp : ∀ z ∈ P.solutions K, ∀ w ∈ P.solutions K, z.1 = w.1 → 𝒯.IsGaugeEquivalent z.2 w.2 →
    p z → p w)
include hp

/-- Finitely many solutions with a property can be counted. -/
theorem IsCounted.sep (h : P.IsCounted K σ) : P.IsCounted K fun z => if p z then σ z else 0 := by
  refine ⟨fun z hz w hw hzw hg hr => ?_, h.exists_finset⟩
  obtain ⟨h1, h2⟩ := h.eq_of_isGaugeEquivalent z hz w hw hzw hg hr
  exact ⟨h1, if_congr ⟨hp z hz w hw hzw hg, hp w hw z hz hzw.symm (𝒯.equivalence.symm hg)⟩ h2 rfl⟩

include hσ in
/-- **The number of solutions with a property** which gauge transformations keep. -/
theorem count_sep :
    P.count {z | z ∈ K ∧ p z} σ = P.count K fun z => if p z then σ z else 0 := by
  let i (z : P.solutions {z | z ∈ K ∧ p z}) : P.solutions K := ⟨z.1, z.2.1, z.2.2.1⟩
  let f : Quotient (P.setoid {z | z ∈ K ∧ p z}) → Quotient (P.setoid K) :=
    Quotient.map i fun _ _ h => h
  have hf : Function.Injective f := fun c c' => Quotient.inductionOn₂ c c' fun _ _ h =>
    Quotient.sound (s := P.setoid {z | z ∈ K ∧ p z}) (Quotient.exact (s := P.setoid K) h)
  have h1 (c) : (f c).out.1.1 = c.out.1.1 ∧ 𝒯.IsGaugeEquivalent (f c).out.1.2 c.out.1.2 :=
    Quotient.exact (s := P.setoid K) ((f c).out_eq.trans (congrArg f c.out_eq.symm))
  rw [count, count]
  refine (finsum_congr fun c => ?_).trans ((finsum_mem_range hf).symm.trans
    ((finsum_mem_def _ _).trans (finsum_congr fun c => indicator_apply_eq_self.2 fun hc => ?_)))
  · have h2 := (i c.out).2
    have h3 := 𝒯.equivalence.symm (h1 c).2
    rw [if_pos (hp _ h2 _ (f c).out.2 (h1 c).1.symm h3 c.out.2.2.2)]
    by_cases hr : P.IsRegular c.out.1
    · obtain ⟨h4, h5⟩ := hσ _ h2 _ (f c).out.2 (h1 c).1.symm h3 hr
      rw [if_pos hr, if_pos h4, ← h5]
    · rw [if_neg hr, if_neg fun h => hr (hσ _ (f c).out.2 _ h2 (h1 c).1 (h1 c).2 h).1]
  · have h2 : ¬p c.out.1 := fun h => hc ⟨⟦⟨c.out.1, c.out.2.1, c.out.2.2, h⟩⟧, c.out_eq⟩
    rw [if_neg h2, ite_self]

end FurtherProofs.InstantonKnot.Problem

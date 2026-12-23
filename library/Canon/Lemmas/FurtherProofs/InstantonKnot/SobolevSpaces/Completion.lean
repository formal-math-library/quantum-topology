/-
Banach spaces of sections over the cylinder that are completions of the smooth sections with compact
support are the weighted Sobolev spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Spaces

/-!
# Banach spaces of sections over the cylinder

A Banach space of sections in which the smooth sections with compact support are dense, with a norm
that is equivalent to the norms in the charts, is the weighted Sobolev space.

## Main definitions and results

* `FurtherProofs.InstantonKnot.Official.IsCompletion`: the completions of the smooth sections.
* `FurtherProofs.InstantonKnot.Official.IsCompletion.range_eq`: they are the Sobolev spaces.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Filter Manifold MeasureTheory InstantonWeb Function
open InstantonFloer.Admissible

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {ε : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Banach space `E` of sections, with the classes `c`, is the completion of the smooth sections
with compact support, which `J` includes, in the norms of order `k` in the charts. -/
structure IsCompletion (P : BifoldBundle A) (ε : ℝ) (k : ℕ) (c : E →ₗ[ℝ] SectionClass A)
    (J : testSubmodule P →ₗ[ℝ] E) : Prop where
  injective : Injective c
  denseRange : DenseRange J
  normSq_le : ∀ i C, IsCompact C → C ⊆ A.domain i → ∃ K : ℝ≥0, ∀ φ : testSubmodule P,
    normSq ε k i C φ ≤ K * ‖J φ‖ₑ ^ 2
  le_normSq : ∃ (s : Finset A.Index) (C : A.Index → Set (Coord 3)) (K : ℝ≥0),
    (∀ i ∈ s, IsCompact (C i) ∧ C i ⊆ A.domain i) ∧ ∀ φ : testSubmodule P,
      ‖J φ‖ₑ ^ 2 ≤ K * ∑ i ∈ s, normSq ε k i (C i) φ
  exists_subseq : ∀ {φ : ℕ → testSubmodule P} {y : E}, Tendsto (fun n => J (φ n)) atTop (𝓝 y) →
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ v : ℝ → FramePair A, Submodule.Quotient.mk v = c y ↔
      ∀ i, ∀ᵐ p, Tendsto (fun n => valueAt (φ (ns n) : ℝ → FramePair A) i p) atTop
        (𝓝 (valueAt v i p))

omit [NormedSpace ℝ E] in
/-- The squares of the distances of the members of a sequence tend to zero when it converges. -/
theorem tendsto_enorm_sub_sq {x : ℕ → E} {y : E} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n : ℕ × ℕ => ‖x n.1 - x n.2‖ₑ ^ 2) atTop (𝓝 0) := by
  rw [← prod_atTop_atTop_eq]
  have h1 : Tendsto (fun n : ℕ × ℕ => x n.1 - x n.2) (atTop ×ˢ atTop) (𝓝 (y - y)) :=
    (hx.comp tendsto_fst).sub (hx.comp tendsto_snd)
  have h2 := ENNReal.Tendsto.pow (n := 2) h1.enorm
  simpa using h2

omit [NormedSpace ℝ E] in
/-- A sequence converges when the squares of the distances of its members tend to zero. -/
theorem cauchySeq_of_tendsto_enorm {x : ℕ → E}
    (hx : Tendsto (fun n : ℕ × ℕ => ‖x n.1 - x n.2‖ₑ ^ 2) atTop (𝓝 0)) : CauchySeq x := by
  rw [EMetric.cauchySeq_iff]
  intro r hr
  have hr2 : (0 : ℝ≥0∞) < r ^ 2 := ENNReal.pow_pos hr 2
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hx.eventually (gt_mem_nhds hr2))
  refine ⟨max n.1 n.2, fun m hm m' hm' => ?_⟩
  have h1 := hn (m, m') ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hm'⟩
  rw [edist_eq_enorm_sub]
  exact lt_of_pow_lt_pow_left' 2 h1

/-- Part of a sequence of sections tends to the same section. -/
theorem tendsToIn_comp {φ : ℕ → ℝ → FramePair A} {v : ℝ → FramePair A} (h : TendsToIn ε k φ v)
    {ns : ℕ → ℕ} (hns : StrictMono ns) : TendsToIn ε k (fun n => φ (ns n)) v := by
  refine ⟨fun i => ?_, h.2.1, fun K hK => ?_⟩
  · filter_upwards [h.1 i] with p hp
    exact hp.comp hns.tendsto_atTop
  · have h1 : Tendsto (Prod.map ns ns) atTop atTop :=
      hns.tendsto_atTop.prod_atTop hns.tendsto_atTop
    have h2 := (h.2.2 K hK).comp h1
    exact h2

namespace IsCompletion

variable {c : E →ₗ[ℝ] SectionClass A} {J : testSubmodule P →ₗ[ℝ] E} (h : IsCompletion P ε k c J)
  {φ : ℕ → testSubmodule P} {v : ℝ → FramePair A}

include h

/-- **Sections that tend to a section over the charts** do so in the Banach space. -/
theorem exists_tendsto [CompleteSpace E] (hφ : TendsToIn ε k (fun n => φ n) v) :
    ∃ y, Tendsto (fun n => J (φ n)) atTop (𝓝 y) ∧ Submodule.Quotient.mk v = c y := by
  obtain ⟨s, C, K, hC, hK⟩ := h.le_normSq
  have h3 (n : ℕ × ℕ) : ‖J (φ n.1) - J (φ n.2)‖ₑ ^ 2 ≤
      K * ∑ i ∈ s, normSq ε k i (C i) ((φ n.1 : ℝ → FramePair A) - φ n.2) := by
    rw [← map_sub]
    exact hK (φ n.1 - φ n.2)
  have h1 : Tendsto (fun n : ℕ × ℕ => ‖J (φ n.1) - J (φ n.2)‖ₑ ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ × ℕ => ∑ i ∈ s, normSq ε k i (C i)
        ((φ n.1 : ℝ → FramePair A) - φ n.2)) atTop (𝓝 (∑ i ∈ s, 0)) :=
      tendsto_finsetSum s fun i hi => hφ.tendsto_normSq (hC i hi).1 (hC i hi).2
    have h2 := ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.coe_ne_top (r := K)))
    rw [Finset.sum_const_zero, mul_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le) h3
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_tendsto_enorm (x := fun n => J (φ n)) h1)
  obtain ⟨ns, hns, hc⟩ := h.exists_subseq hy
  exact ⟨y, hy, (hc v).2 (tendsToIn_comp hφ hns).1⟩

/-- **Sections that tend to a section in the Banach space** do so over the charts, after the choice
of a subsequence. -/
theorem exists_tendsToIn [CompactSpace M] {y : E} (hy : Tendsto (fun n => J (φ n)) atTop (𝓝 y))
    (hv : Submodule.Quotient.mk v = c y) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ TendsToIn ε k (fun n => φ (ns n)) v := by
  obtain ⟨ns, hns, hc⟩ := h.exists_subseq hy
  refine ⟨ns, hns, tendsToIn_iff.2 ⟨(hc v).1 hv, fun i C hC hCi => ?_⟩⟩
  obtain ⟨K, hK⟩ := h.normSq_le i C hC hCi
  have h1 : Tendsto (fun n => J (φ (ns n))) atTop (𝓝 y) := hy.comp hns.tendsto_atTop
  have h2 := ENNReal.Tendsto.const_mul (tendsto_enorm_sub_sq h1)
    (Or.inr (ENNReal.coe_ne_top (r := K)))
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le)
    fun n => ?_
  change _ ≤ K * ‖J (φ (ns n.1)) - J (φ (ns n.2))‖ₑ ^ 2
  rw [← map_sub]
  exact hK (φ (ns n.1) - φ (ns n.2))

/-- **The Banach space is the Sobolev space.** -/
theorem range_eq [CompactSpace M] [CompleteSpace E] :
    LinearMap.range c = sobolevSubmodule P ε k := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    obtain ⟨z, hz, hzy⟩ := mem_closure_iff_seq_limit.1 (h.denseRange y)
    choose φ hφ using hz
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (c y)
    obtain ⟨ns, hns, hn⟩ := h.exists_tendsToIn (φ := φ) (by simpa only [hφ] using hzy) hv
    exact ⟨v, _, hv, fun n => (φ (ns n)).2, hn⟩
  · rintro _ ⟨v, φ, rfl, hφ, hv⟩
    obtain ⟨y, -, hy⟩ := h.exists_tendsto (φ := fun n => ⟨φ n, hφ n⟩) hv
    exact ⟨y, hy.symm⟩

end IsCompletion

end FurtherProofs.InstantonKnot.Official

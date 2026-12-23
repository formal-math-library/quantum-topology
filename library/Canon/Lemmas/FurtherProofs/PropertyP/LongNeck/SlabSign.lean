/-
Gauge transformations on the two sides of a neck agree up to a sign.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTransform

/-!
# Signs on a slab of a neck

On a slab of a neck let two gauge transformations carry one connection near to forms which do not
depend on the time, and which are transforms of one connection without parallel functions.  Then the
two agree, up to the transformations of the slice and a sign for each component of the slice.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.norm_gaugeTransform_slice_sub_le`: slices of transforms.
* `FurtherProofs.PropertyP.exists_sign_of_isPreconnected`: the sign does not depend on the time.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold Filter
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ N] in
/-- Slices of gauge transformations. -/
theorem IsProductEnd.slice_mem_gaugeGroup {q : G → ℍ[ℝ]} (h : IsProductEnd G f e τ R j)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup I q) {t : ℝ} (ht : 0 < t) :
    (fun y => g (j (t, y))) ∈ gaugeGroup J q :=
  ⟨fun y => (hg.1 _).comp y ((h.contMDiffAt (p := (t, y)) ht).comp y
    (contMDiffAt_const.prodMk contMDiffAt_id)), fun y => hg.2.1 _, fun a y => by
    show g (j (t, a • y)) * q a = _
    rw [h.smul a t y ht, hg.2.2]⟩

/-- **Slices of a transform** which is near a form that does not depend on the time. -/
theorem IsProductEnd.norm_gaugeTransform_slice_sub_le (h : IsProductEnd G f e τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) {g : M → ℍ[ℝ]} (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    {A : Fin 4 → M → ℍ[ℝ]} {β : Fin 3 → N → ℍ[ℝ]} {t ε : ℝ} (ht : 0 < t) {y : N}
    (hA : ∀ i, ‖gaugeTransform e g A i (j (t, y)) - ∑ l : Fin 3, R y l.succ i • β l y‖ ≤ ε)
    (i : Fin 3) : ‖gaugeTransform f (fun y => g (j (t, y)))
      (fun i y => productForm R j A i.succ (t, y)) i y - β i y‖ ≤ 4 * ε := by
  have h1 := hg.mdifferentiableAt (x := j (t, y)) (by simp)
  have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) (fun p => g (j p)) (t, y) :=
    h1.comp (t, y) ((h.contMDiffAt (p := (t, y)) ht).mdifferentiableAt (by simp))
  have h3 : gaugeTransform f (fun y => g (j (t, y)))
      (fun i y => productForm R j A i.succ (t, y)) i y =
        productForm R j (gaugeTransform e g A) i.succ (t, y) := by
    rw [← h.isProductPart.gaugeTransform_productForm hf (p := (t, y)) ht h1, gaugeTransform,
      gaugeTransform, frameDeriv_cylinderFrame_succ h2]
  have h4 : β i y = ∑ k, R y i.succ k • ∑ l : Fin 3, R y l.succ k • β l y := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, sum_row_mul_row (h.turn_mem y), Fin.succ_inj, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h5 : ∀ k, ‖R y i.succ k‖ ≤ 1 :=
    entry_norm_bound_of_unitary (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem y)).1 i.succ
  rw [h3, h4, productForm, ← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  refine (norm_sum_le_of_le _ fun k _ => (norm_smul _ _).trans_le
    ((mul_le_of_le_one_left (norm_nonneg _) (h5 k)).trans (hA k))).trans_eq ?_
  simp

end Slice

/-- Unit quaternions which agree up to the sign and an error. -/
private theorem inner_of_norm_le {a b : ℍ[ℝ]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {δ : ℝ} (hδ : δ < 1) :
    (‖a - b‖ ≤ δ → 0 < ⟪a, b⟫) ∧ (‖a + b‖ ≤ δ → ⟪a, b⟫ < 0) := by
  have h1 := norm_sub_sq_real a b
  have h2 := norm_add_sq_real a b
  rw [ha, hb] at h1 h2
  have h3 := norm_nonneg (a - b)
  have h4 := norm_nonneg (a + b)
  exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩

/-- **The sign does not depend on the time.**  If two functions on a slab with values of norm one
agree up to the sign and a small error, then the sign is a continuous function on the slice. -/
theorem exists_sign_of_isPreconnected {N : Type*} [TopologicalSpace N] {S : Set ℝ}
    (hS : IsPreconnected S) (hS0 : S.Nonempty) {a b : ℝ × N → ℍ[ℝ]}
    (ha : ContinuousOn a (S ×ˢ univ)) (hb : ContinuousOn b (S ×ˢ univ)) (ha1 : ∀ p, ‖a p‖ = 1)
    (hb1 : ∀ p, ‖b p‖ = 1) {δ : ℝ} (hδ : δ < 1)
    (h : ∀ t ∈ S, ∀ y, ‖a (t, y) - b (t, y)‖ ≤ δ ∨ ‖a (t, y) + b (t, y)‖ ≤ δ) :
    ∃ γ : N → ℤˣ, Continuous γ ∧ (∀ t ∈ S, ∀ y, γ y = 1 ↔ ‖a (t, y) - b (t, y)‖ ≤ δ) ∧
      ∀ t ∈ S, ∀ y, ‖a (t, y) - ((γ y : ℤ) : ℝ) • b (t, y)‖ ≤ δ := by
  obtain ⟨t₀, ht₀⟩ := hS0
  have hφ : ContinuousOn (fun p => ⟪a p, b p⟫) (S ×ˢ univ) := ha.inner hb
  have hpos : ∀ t ∈ S, ∀ y, 0 < ⟪a (t, y), b (t, y)⟫ ↔ ‖a (t, y) - b (t, y)‖ ≤ δ := fun t ht y => by
    have h1 := inner_of_norm_le (ha1 (t, y)) (hb1 (t, y)) hδ
    exact ⟨fun h2 => (h t ht y).resolve_right fun h3 => (h1.2 h3).not_gt h2, h1.1⟩
  have hneg : ∀ t ∈ S, ∀ y, ¬0 < ⟪a (t, y), b (t, y)⟫ → ⟪a (t, y), b (t, y)⟫ < 0 :=
    fun t ht y h2 => (inner_of_norm_le (ha1 (t, y)) (hb1 (t, y)) hδ).2
      ((h t ht y).resolve_left fun h3 => h2 ((hpos t ht y).2 h3))
  have htime : ∀ t ∈ S, ∀ y, 0 < ⟪a (t, y), b (t, y)⟫ ↔ 0 < ⟪a (t₀, y), b (t₀, y)⟫ := by
    have h1 : ∀ s ∈ S, ∀ t ∈ S, ∀ y, 0 < ⟪a (s, y), b (s, y)⟫ → 0 < ⟪a (t, y), b (t, y)⟫ :=
      fun s hs t ht y h2 => by
        by_contra h3
        obtain ⟨r, hr, hr0⟩ := hS.intermediate_value ht hs (f := fun t => ⟪a (t, y), b (t, y)⟫)
          (hφ.comp (by fun_prop) fun t ht => ⟨ht, mem_univ _⟩) ⟨(hneg t ht y h3).le, h2.le⟩
        have h4 : ⟪a (r, y), b (r, y)⟫ = 0 := hr0
        exact (hneg r hr y h4.not_gt).ne h4
    exact fun t ht y => ⟨h1 t ht t₀ ht₀ y, h1 t₀ ht₀ t ht y⟩
  have hφ₀ : Continuous fun y => ⟪a (t₀, y), b (t₀, y)⟫ := continuousOn_univ.1
    (hφ.comp (by fun_prop) fun y _ => ⟨ht₀, mem_univ _⟩)
  refine ⟨fun y => if 0 < ⟪a (t₀, y), b (t₀, y)⟫ then 1 else -1, ?_, fun t ht y => ?_,
    fun t ht y => ?_⟩
  · refine (IsLocallyConstant.iff_eventually_eq _).2 (fun y => ?_) |>.continuous
    by_cases hy : 0 < ⟪a (t₀, y), b (t₀, y)⟫
    · filter_upwards [hφ₀.continuousAt.eventually_const_lt hy] with z hz
      rw [if_pos hz, if_pos hy]
    · filter_upwards [hφ₀.continuousAt.eventually_lt_const (hneg t₀ ht₀ y hy)] with z hz
      rw [if_neg hz.not_gt, if_neg hy]
  · rw [← hpos t ht, htime t ht]
    by_cases hy : 0 < ⟪a (t₀, y), b (t₀, y)⟫ <;> simp [hy]
  · by_cases hy : 0 < ⟪a (t₀, y), b (t₀, y)⟫
    · simpa [hy] using (hpos t ht y).1 ((htime t ht y).2 hy)
    · simpa [hy] using (h t ht y).resolve_left
        fun h2 => hy ((htime t ht y).1 ((hpos t ht y).2 h2))

end FurtherProofs.PropertyP

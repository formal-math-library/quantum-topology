/-
Gauge transformations between two connections from local ones.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Defect
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Calculus

/-!
# Patching gauge transformations

Let a framed manifold be covered by pieces, and let two connections `A` and `B` have transforms on
every piece which are close to each other, by local gauge transformations with nearly the same
transition functions.  Then the local gauge transformations that nearly carry `A` to `B` are close
to each other where two pieces meet, and their average, divided by its norm, is a gauge
transformation which nearly carries `A` to `B`.

## Main results

* `FurtherProofs.PropertyP.norm_defect_average_le`: the defect of an average.
* `FurtherProofs.PropertyP.exists_gauge_of_pieces`: the patched gauge transformation.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
  {ν : Type*} [Fintype ν] {w : ν → M → ℝ} {A B : ι → M → ℍ[ℝ]}

/-- **Averages of functions which nearly carry `A` to `B`** nearly do so, if the functions are close
to each other. -/
theorem norm_defect_average_le {f : ν → M → ℍ[ℝ]} {x : M} {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hA : ∀ i, (A i x).re = 0) (hB : ∀ i, (B i x).re = 0) (hw : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (w k))
    (hw0 : ∀ k, 0 ≤ w k x) (hw1 : ∀ᶠ y in 𝓝 x, ∑ k, w k y = 1)
    (hf : ∀ k, x ∈ tsupport (w k) → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (f k) x ∧ ‖f k x‖ = 1)
    (hff : ∀ k m, x ∈ tsupport (w k) → x ∈ tsupport (w m) → ‖f k x - f m x‖ ≤ δ) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => ∑ k, w k y • f k y) x ∧
      ∑ k, w k x • f k x ≠ 0 ∧ ∀ i,
      ‖defect e A B (fun y => ‖∑ k, w k y • f k y‖⁻¹ • ∑ k, w k y • f k y) i x‖ ≤
        2 * (∑ k, w k x * ‖defect e A B (f k) i x‖ + (∑ k, ‖frameDeriv e i (w k) x‖) * δ) := by
  classical
  have hsum := hw1.self_of_nhds
  have h0 : ∀ k, x ∉ tsupport (w k) → w k x = 0 ∧ (∀ i, frameDeriv e i (w k) x = 0) ∧
      (fun y => w k y • f k y) =ᶠ[𝓝 x] fun _ => 0 := fun k hk => by
    have h1 := notMem_tsupport_iff_eventuallyEq.1 hk
    exact ⟨h1.eq_of_nhds, fun i => frameDeriv_eq_zero_of_notMem_tsupport e i hk,
      h1.mono fun y hy => by simp [hy]⟩
  obtain ⟨m, hm⟩ : ∃ m, w m x ≠ 0 := by
    by_contra! hn
    simp [hn] at hsum
  have hmt : x ∈ tsupport (w m) := subset_tsupport _ hm
  have hterm : ∀ k, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => w k y • f k y) x := fun k => by
    by_cases hk : x ∈ tsupport (w k)
    · exact (hw k x).smul (hf k hk).1
    · exact contMDiffAt_const.congr_of_eventuallyEq (h0 k hk).2.2
  have hF : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => ∑ k, w k y • f k y) x :=
    ContMDiffAt.sum fun k _ => hterm k
  have h1 : ‖∑ k, w k x • f k x - f m x‖ ≤ δ := by
    have h2 : ∑ k, w k x • f k x - f m x = ∑ k, w k x • (f k x - f m x) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
    rw [h2]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans_eq
      (by rw [← Finset.sum_mul, hsum, one_mul] : ∑ k, w k x * δ = δ))
    rw [norm_smul, Real.norm_of_nonneg (hw0 k)]
    by_cases hk : x ∈ tsupport (w k)
    · exact mul_le_mul_of_nonneg_left (hff k m hk hmt) (hw0 k)
    · simp [(h0 k hk).1]
  have h2 : 1 / 2 ≤ ‖∑ k, w k x • f k x‖ := by
    have h3 := norm_sub_norm_le (f m x) (∑ k, w k x • f k x)
    rw [(hf m hmt).2, norm_sub_rev] at h3
    linarith
  have hF0 : ∑ k, w k x • f k x ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  refine ⟨hF, hF0, fun i => ?_⟩
  have hD' : ∑ k, frameDeriv e i (w k) x = 0 := by
    rw [← frameDeriv_finsetSum e i Finset.univ fun k _ => (hw k x).mdifferentiableAt (by simp),
      ← frameDeriv_fun_const e i (1 : ℝ) x]
    simp only [frameDeriv]
    rw [Filter.EventuallyEq.mfderiv_eq (hw1 : (fun y => ∑ k, w k y) =ᶠ[𝓝 x] fun _ => 1)]
    rfl
  have h3 : defect e A B (fun y => ∑ k, w k y • f k y) i x =
      ∑ k, (w k x • defect e A B (f k) i x + frameDeriv e i (w k) x • (f k x - f m x)) := by
    have h4 : ∀ k, defect e A B (fun y => w k y • f k y) i x =
        w k x • defect e A B (f k) i x + frameDeriv e i (w k) x • f k x := fun k => by
      by_cases hk : x ∈ tsupport (w k)
      · exact defect_smul ((hw k x).mdifferentiableAt (by simp))
          ((hf k hk).1.mdifferentiableAt (by simp)) i
      · obtain ⟨h5, h6, h7⟩ := h0 k hk
        have h8 : frameDeriv e i (fun y => w k y • f k y) x = 0 := by
          rw [← frameDeriv_fun_const e i (0 : ℍ[ℝ]) x]
          simp only [frameDeriv, h7.mfderiv_eq]
          rfl
        simp [defect, h5, h6 i, h8]
    simp only [smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, hD',
      zero_smul, sub_zero]
    rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl fun k _ => h4 k]
    simp only [defect, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum,
      Finset.sum_mul]
    rw [frameDeriv_finsetSum e i Finset.univ fun k _ => (hterm k).mdifferentiableAt (by simp)]
  refine (norm_defect_inv_norm_smul_le (hF.mdifferentiableAt (by simp)) hF0 (hA i) (hB i)).trans ?_
  refine mul_le_mul ?_ ?_ (norm_nonneg _) two_pos.le
  · rw [inv_le_comm₀ (by linarith) two_pos, ← one_div]
    exact h2
  · rw [h3, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine norm_sum_le_of_le _ fun k _ => ?_
    by_cases hk : x ∈ tsupport (w k)
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (hw0 k)]
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hff k m hk hmt) (norm_nonneg _)
    · simp [(h0 k hk).1, (h0 k hk).2.1 i]

variable {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **Patching gauge transformations.**  If two connections have transforms which are close to each
other on every piece of a covering, and the transition functions of the local gauges are close to
each other too, then some gauge transformation nearly carries the first connection to the
second. -/
theorem exists_gauge_of_pieces (h : IsTwist e q) (hA : ∀ i x, (A i x).re = 0)
    (hB : ∀ i x, (B i x).re = 0) (hw : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (w k) ∧ (∀ x, 0 ≤ w k x) ∧
      ∀ (g : G) (x : M), w k (g • x) = w k x) (hw1 : ∀ x, ∑ k, w k x = 1)
    {u v : ν → M → ℍ[ℝ]} (hut : ∀ k, IsTwisted q (u k) ∧ IsTwisted q (v k))
    (hu : ∀ k, ∀ x ∈ tsupport (w k), ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (u k) x ∧ ‖u k x‖ = 1 ∧
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (v k) x ∧ ‖v k x‖ = 1) {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (huv : ∀ k m, ∀ x ∈ tsupport (w k) ∩ tsupport (w m),
      ‖(v k x)⁻¹ * v m x - (u k x)⁻¹ * u m x‖ ≤ δ) :
    ∃ g ∈ gaugeGroup I q, ∀ i x, ‖defect e A B g i x‖ ≤
      2 * (∑ k, w k x * ‖gaugeTransform e (u k) A i x - gaugeTransform e (v k) B i x‖ +
        (∑ k, ‖frameDeriv e i (w k) x‖) * δ) := by
  set f : ν → M → ℍ[ℝ] := fun k y => u k y * (v k y)⁻¹
  set F : M → ℍ[ℝ] := fun y => ∑ k, w k y • f k y
  have hF : IsTwisted q F := IsTwisted.sum fun k _ =>
    ((hut k).1.mul h.ne_zero (hut k).2.inv).smul (hw k).2.2
  have h0 : ∀ {z : ℍ[ℝ]}, ‖z‖ = 1 → z ≠ 0 := fun hz => norm_ne_zero_iff.1 (by simp [hz])
  have hf : ∀ x k, x ∈ tsupport (w k) →
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (f k) x ∧ ‖f k x‖ = 1 := fun x k hk => by
    obtain ⟨h1, h2, h3, h4⟩ := hu k x hk
    exact ⟨contMDiffAt_mul h1 (contMDiffAt_inv h3 (h0 h4)), by simp [f, h2, h4]⟩
  have hff : ∀ x k m, x ∈ tsupport (w k) → x ∈ tsupport (w m) → ‖f k x - f m x‖ ≤ δ := by
    intro x k m hk hm
    obtain ⟨-, h1, -, h2⟩ := hu k x hk
    obtain ⟨-, h3, -, h4⟩ := hu m x hm
    have h5 : f k x - f m x =
        u k x * ((v k x)⁻¹ * v m x - (u k x)⁻¹ * u m x) * (v m x)⁻¹ := by
      simp only [f, mul_sub, sub_mul]
      rw [mul_assoc, mul_assoc, mul_inv_cancel₀ (h0 h4), mul_one, ← mul_assoc (u k x) (u k x)⁻¹,
        mul_inv_cancel₀ (h0 h1), one_mul]
    rw [h5, norm_mul, norm_mul, norm_inv, h1, h4, inv_one, mul_one, one_mul]
    exact huv k m x ⟨hk, hm⟩
  have key := fun x => norm_defect_average_le (e := e) hδ (fun i => hA i x) (fun i => hB i x)
    (fun k => (hw k).1) (fun k => (hw k).2.1 x) (Eventually.of_forall hw1) (hf x) (hff x)
  have hg1 : ∀ x, ‖‖F x‖⁻¹ • F x‖ = 1 := fun x => by
    have h1 : F x ≠ 0 := (key x).2.1
    simp [norm_smul, h1]
  refine ⟨fun y => ‖F y‖⁻¹ • F y, ⟨fun x => ?_, hg1, fun g x => ?_⟩, fun i x =>
    ((key x).2.2 i).trans ?_⟩
  · have h1 : F x ≠ 0 := (key x).2.1
    have h2 : ContDiffAt ℝ ∞ (fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) (F x) :=
      ((contDiffAt_norm ℝ h1).inv (norm_ne_zero_iff.2 h1)).smul contDiffAt_id
    exact h2.comp_contMDiffAt (key x).1
  · show ‖F (g • x)‖⁻¹ • F (g • x) * q g = q g * (‖F x‖⁻¹ • F x)
    rw [hF g x]
    simp [h.norm_eq_one g, mul_assoc, h.ne_zero g]
  · refine mul_le_mul_of_nonneg_left
      (add_le_add_left (Finset.sum_le_sum fun k _ => ?_) _) two_pos.le
    by_cases hk : x ∈ tsupport (w k)
    · obtain ⟨h1, h2, h3, h4⟩ := hu k x hk
      have h5 := contMDiffAt_inv h3 (h0 h4)
      rw [defect_mul (B := gaugeTransform e (v k) B) (h1.mdifferentiableAt (by simp))
        (h5.mdifferentiableAt (by simp)),
        defect_gaugeTransform_inv (h3.mdifferentiableAt (by simp)) (h0 h4), mul_zero, add_zero,
        norm_mul, norm_inv, h4, inv_one, mul_one, norm_gaugeTransform_sub h2]
    · rw [image_eq_zero_of_notMem_tsupport hk, zero_mul, zero_mul]

end FurtherProofs.PropertyP

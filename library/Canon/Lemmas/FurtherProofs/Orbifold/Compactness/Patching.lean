/-
Gauge transformations between two connections of a bundle from local ones, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Defect

/-!
# Patching gauge transformations over orbifolds

Let a manifold be covered by pieces, and let two connections `A` and `B` have transforms on every
piece which are close to each other, by local gauge transformations with nearly the same transition
functions.  Then the local gauge transformations that nearly carry `A` to `B` are close to each
other where two pieces meet, and their average, divided by its norm, is a gauge transformation
which nearly carries `A` to `B`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.norm_defect_average_le`: the defect of an average.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_section_of_pieces`,
  `FurtherProofs.Orbifold.QuaternionBundle.exists_gauge_of_pieces`: the patched gauge
  transformation.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n}

/-- The norm of the product of the derivative of a function with a vector. -/
theorem MetricFrame.norm_tensorDeriv_apply {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (θ : M → ℝ) (x : M) (p : V) :
    ‖T.tensorDeriv V θ x p‖ = ‖(MetricBundle.trivial T ℝ).gradient θ x‖ * ‖p‖ := by
  simp only [PiLp.norm_eq_of_L2, T.tensorDeriv_apply, norm_smul, mul_pow, ← Finset.sum_mul,
    MetricBundle.gradient_apply, MetricBundle.deriv_trivial]
  rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

namespace QuaternionBundle

variable {F : QuaternionBundle T} {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {ν : Type*} [Fintype ν]
  {w : ν → M → ℝ} {δ : ℝ}

omit [Fintype ν] in
/-- Sums of sections which are smooth at a point, and their defect. -/
private theorem isSmoothAt_sum (s : Finset ν) {f : ν → M → ℍ[ℝ]} {x : M}
    (hf : ∀ k, F.IsSmoothAt (f k) x) : F.IsSmoothAt (fun y => ∑ k ∈ s, f k y) x ∧
      F.defect A B (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, F.defect A B (f k) x := by
  induction s using Finset.cons_induction with
  | empty =>
    have h1 : F.IsSmooth fun _ => 0 := MetricBundle.isSmooth_zero
    refine ⟨h1.isSmoothAt x, ?_⟩
    have h2 := defect_smul (F := F) (A := A) (B := B) (isSmoothFunction_const (0 : ℝ)
      |>.isDiffFunctionAt x)
      (h1.isDiffAt x)
    simpa using h2
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact ⟨(hf a).add ih.1, by rw [defect_add (hf a).isDiffAt ih.1.isDiffAt, ih.2]⟩

/-- Averages of sections which are all close to each other. -/
private theorem norm_defect_average_le_aux {f : ν → M → ℍ[ℝ]} {x : M} (hδ : δ ≤ 1 / 2)
    (hA : ∀ i, (A x i).re = 0) (hB : ∀ i, (B x i).re = 0) (hw : ∀ k, IsSmoothFunction I (w k))
    (hw0 : ∀ k, 0 ≤ w k x) (hw1 : ∀ᶠ y in 𝓝 x, ∑ k, w k y = 1)
    (hf : ∀ k, F.IsSmoothAt (f k) x ∧ ‖f k x‖ = 1) {m : ν} (hff : ∀ k, ‖f k x - f m x‖ ≤ δ) :
    F.IsSmoothAt (fun y => ∑ k, w k y • f k y) x ∧ ∑ k, w k x • f k x ≠ 0 ∧
      ‖F.defect A B (fun y => ‖∑ k, w k y • f k y‖⁻¹ • ∑ k, w k y • f k y) x‖ ≤
        2 * (∑ k, w k x * ‖F.defect A B (f k) x‖ +
          (∑ k, ‖(MetricBundle.trivial T ℝ).gradient (w k) x‖) * δ) := by
  have hsum := hw1.self_of_nhds
  obtain ⟨h1, h2⟩ := isSmoothAt_sum (F := F) (A := A) (B := B) Finset.univ
    (f := fun k y => w k y • f k y) fun k => (hf k).1.smul ((isSmoothFunction_iff.1 (hw k)) x)
  have h3 : ‖∑ k, w k x • f k x - f m x‖ ≤ δ := by
    have h4 : ∑ k, w k x • f k x - f m x = ∑ k, w k x • (f k x - f m x) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
    rw [h4]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans_eq
      (by rw [← Finset.sum_mul, hsum, one_mul] : ∑ k, w k x * δ = δ))
    rw [norm_smul, Real.norm_of_nonneg (hw0 k)]
    exact mul_le_mul_of_nonneg_left (hff k) (hw0 k)
  have h4 : 1 / 2 ≤ ‖∑ k, w k x • f k x‖ := by
    have h5 := norm_sub_norm_le (f m x) (∑ k, w k x • f k x)
    rw [(hf m).2, norm_sub_rev] at h5
    linarith
  have h5 : ∑ k, w k x • f k x ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  refine ⟨h1, h5, (norm_defect_inv_norm_smul_le h1 h5 hA hB).trans ?_⟩
  have h6 : ∑ k, T.tensorDeriv ℍ[ℝ] (w k) x (f m x) = 0 := by
    have h7 := T.tensorDeriv_eq_zero (V := ℍ[ℝ]) (θ := fun y => ∑ k, w k y) hw1
    have h8 (i : Fin n) : ∑ k, T.frameDeriv i (w k) x • f m x = 0 := by
      rw [← Finset.sum_smul, ← T.frameDeriv_finsetSum i Finset.univ fun k _ =>
        (hw k).isDiffFunctionAt x, ← T.tensorDeriv_apply, h7]
      rfl
    ext i : 1
    simpa using h8 i
  have h7 : F.defect A B (fun y => ∑ k, w k y • f k y) x =
      ∑ k, (w k x • F.defect A B (f k) x + T.tensorDeriv ℍ[ℝ] (w k) x (f k x - f m x)) := by
    simp only [h2, defect_smul ((hw _).isDiffFunctionAt x) (hf _).1.isDiffAt, map_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, h6, sub_zero]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) two_pos.le
  · rw [inv_le_comm₀ (by linarith) two_pos, ← one_div]
    exact h4
  · rw [h7, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine norm_sum_le_of_le _ fun k _ => (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (hw0 k)]
    · rw [MetricFrame.norm_tensorDeriv_apply]
      exact mul_le_mul_of_nonneg_left (hff k) (norm_nonneg _)

/-- **Averages of sections which nearly carry `A` to `B`** nearly do so, if the sections are close
to each other. -/
theorem norm_defect_average_le {f : ν → M → ℍ[ℝ]} {x : M} (hδ : δ ≤ 1 / 2)
    (hA : ∀ i, (A x i).re = 0) (hB : ∀ i, (B x i).re = 0) (hw : ∀ k, IsSmoothFunction I (w k))
    (hw0 : ∀ k, 0 ≤ w k x) (hw1 : ∀ᶠ y in 𝓝 x, ∑ k, w k y = 1)
    (hf : ∀ k, x ∈ tsupport (w k) → F.IsSmoothAt (f k) x ∧ ‖f k x‖ = 1)
    (hff : ∀ k m, x ∈ tsupport (w k) → x ∈ tsupport (w m) → ‖f k x - f m x‖ ≤ δ) :
    F.IsSmoothAt (fun y => ∑ k, w k y • f k y) x ∧ ∑ k, w k x • f k x ≠ 0 ∧
      ‖F.defect A B (fun y => ‖∑ k, w k y • f k y‖⁻¹ • ∑ k, w k y • f k y) x‖ ≤
        2 * (∑ k, w k x * ‖F.defect A B (f k) x‖ +
          (∑ k, ‖(MetricBundle.trivial T ℝ).gradient (w k) x‖) * δ) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, w m x ≠ 0 := by
    by_contra! hn
    simpa [hn] using hw1.self_of_nhds
  have hmt : x ∈ tsupport (w m) := subset_tsupport _ hm
  -- replace the sections which do not matter near the point
  set g : ν → M → ℍ[ℝ] := fun k => if x ∈ tsupport (w k) then f k else f m with hg
  have hg1 (k : ν) (hk : x ∈ tsupport (w k)) : g k = f k := if_pos hk
  have hg2 (k : ν) (hk : x ∉ tsupport (w k)) : g k = f m := if_neg hk
  have h1 : (fun y => ∑ k, w k y • f k y) =ᶠ[𝓝 x] fun y => ∑ k, w k y • g k y := by
    have h2 : ∀ᶠ y in 𝓝 x, ∀ k, w k y • f k y = w k y • g k y := eventually_all.2 fun k => by
      by_cases hk : x ∈ tsupport (w k)
      · rw [hg1 k hk]
        exact .of_forall fun _ => rfl
      · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hk] with y hy
        simp [hy]
    exact h2.mono fun y hy => Finset.sum_congr rfl fun k _ => hy k
  have h2 := norm_defect_average_le_aux (F := F) (f := g) (m := m) hδ hA hB hw hw0 hw1
    (fun k => by
      by_cases hk : x ∈ tsupport (w k)
      · exact hg1 k hk ▸ hf k hk
      · exact hg2 k hk ▸ hf m hmt) fun k => by
      rw [hg1 m hmt]
      by_cases hk : x ∈ tsupport (w k)
      · exact hg1 k hk ▸ hff k m hk hmt
      · exact hg2 k hk ▸ hff m m hmt hmt
  refine ⟨h2.1.congr_of_eventuallyEq h1, h1.eq_of_nhds ▸ h2.2.1, ?_⟩
  have h3 : F.defect A B (fun y => ‖∑ k, w k y • f k y‖⁻¹ • ∑ k, w k y • f k y) x =
      F.defect A B (fun y => ‖∑ k, w k y • g k y‖⁻¹ • ∑ k, w k y • g k y) x := by
    have h4 : (fun y => ‖∑ k, w k y • f k y‖⁻¹ • ∑ k, w k y • f k y) =ᶠ[𝓝 x]
        fun y => ‖∑ k, w k y • g k y‖⁻¹ • ∑ k, w k y • g k y := h1.mono fun y hy => by
      simp only [hy]
    ext i : 1
    simp only [defect_apply, MetricBundle.deriv_congr_of_eventuallyEq h4, h1.eq_of_nhds]
  rw [h3]
  refine h2.2.2.trans_eq ?_
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : x ∈ tsupport (w k)
  · rw [hg1 k hk]
  · rw [image_eq_zero_of_notMem_tsupport hk, zero_mul, zero_mul]

/-- **Patching gauge transformations** over a set.  If two connections have transforms which are
close to each other on every piece of a covering, and the transition functions of the local gauge
transformations are close to each other too, then some section of length one nearly carries the
first connection to the second. -/
theorem exists_section_of_pieces {S : Set M} (hA : ∀ x i, (A x i).re = 0)
    (hB : ∀ x i, (B x i).re = 0) (hw : ∀ k, IsSmoothFunction I (w k) ∧ ∀ x, 0 ≤ w k x)
    (hw1 : ∀ x, ∑ k, w k x = 1) {u v : ν → M → ℍ[ℝ]} (hu : ∀ k, ∀ x ∈ S, x ∈ tsupport (w k) →
      (F.IsSmoothAt (u k) x ∧ ‖u k x‖ = 1) ∧ F.IsSmoothAt (v k) x ∧ ‖v k x‖ = 1)
    (hδ : δ ≤ 1 / 2) (huv : ∀ k m, ∀ x ∈ S, x ∈ tsupport (w k) ∩ tsupport (w m) →
      ‖(v k x)⁻¹ * v m x - (u k x)⁻¹ * u m x‖ ≤ δ) :
    ∃ g : M → ℍ[ℝ], ∀ x ∈ S, (F.IsSmoothAt g x ∧ ‖g x‖ = 1) ∧ ‖F.gaugeTransform g A x - B x‖ ≤
      2 * (∑ k, w k x * ‖F.gaugeTransform (u k) A x - F.gaugeTransform (v k) B x‖ +
        (∑ k, ‖(MetricBundle.trivial T ℝ).gradient (w k) x‖) * δ) := by
  set f : ν → M → ℍ[ℝ] := fun k y => u k y * (v k y)⁻¹
  set g : M → ℍ[ℝ] := fun y => ∑ k, w k y • f k y
  have h0 {z : ℍ[ℝ]} (hz : ‖z‖ = 1) : z ≠ 0 := norm_ne_zero_iff.1 (by simp [hz])
  refine ⟨fun y => ‖g y‖⁻¹ • g y, fun x hx => ?_⟩
  have hf (k : ν) (hk : x ∈ tsupport (w k)) : F.IsSmoothAt (f k) x ∧ ‖f k x‖ = 1 := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hu k x hx hk
    exact ⟨isSmoothAt_mul h1 (isSmoothAt_inv h3 (h0 h4)), by simp [f, h2, h4]⟩
  have hff (k m : ν) (hk : x ∈ tsupport (w k)) (hm : x ∈ tsupport (w m)) :
      ‖f k x - f m x‖ ≤ δ := by
    obtain ⟨⟨-, h1⟩, -, h2⟩ := hu k x hx hk
    obtain ⟨-, -, h4⟩ := hu m x hx hm
    have h5 : f k x - f m x =
        u k x * ((v k x)⁻¹ * v m x - (u k x)⁻¹ * u m x) * (v m x)⁻¹ := by
      simp only [f, mul_sub, sub_mul]
      rw [mul_assoc, mul_assoc, mul_inv_cancel₀ (h0 h4), mul_one, ← mul_assoc (u k x) (u k x)⁻¹,
        mul_inv_cancel₀ (h0 h1), one_mul]
    rw [h5, norm_mul, norm_mul, norm_inv, h1, h4, inv_one, mul_one, one_mul]
    exact huv k m x hx ⟨hk, hm⟩
  obtain ⟨h1, h2, h3⟩ := norm_defect_average_le (F := F) (A := A) (B := B) hδ (hA x) (hB x)
    (fun k => (hw k).1) (fun k => (hw k).2 x) (Eventually.of_forall hw1) hf hff
  have h4 : ‖‖g x‖⁻¹ • g x‖ = 1 := by
    have h5 : g x ≠ 0 := h2
    simp [norm_smul, h5]
  refine ⟨⟨(isSmoothAt_inv_norm_smul h1 h2).2, h4⟩, (norm_gaugeTransform_sub (F := F) (A := A)
    (B := B) (f := fun y => ‖g y‖⁻¹ • g y) h4).trans_le (h3.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (Finset.sum_le_sum fun k _ => ?_) _) two_pos.le))⟩
  by_cases hk : x ∈ tsupport (w k)
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hu k x hx hk
    rw [norm_defect_mul_inv h1 h2 h3 h4]
  · rw [image_eq_zero_of_notMem_tsupport hk, zero_mul, zero_mul]

/-- **Patching gauge transformations** over the manifold. -/
theorem exists_gauge_of_pieces [I.Boundaryless] (hA : ∀ x i, (A x i).re = 0)
    (hB : ∀ x i, (B x i).re = 0)
    (hw : ∀ k, IsSmoothFunction I (w k) ∧ ∀ x, 0 ≤ w k x) (hw1 : ∀ x, ∑ k, w k x = 1)
    {u v : ν → M → ℍ[ℝ]} (hu : ∀ k, ∀ x ∈ tsupport (w k),
      (F.IsSmoothAt (u k) x ∧ ‖u k x‖ = 1) ∧ F.IsSmoothAt (v k) x ∧ ‖v k x‖ = 1)
    (hδ : δ ≤ 1 / 2) (huv : ∀ k m, ∀ x ∈ tsupport (w k) ∩ tsupport (w m),
      ‖(v k x)⁻¹ * v m x - (u k x)⁻¹ * u m x‖ ≤ δ) :
    ∃ g ∈ F.gaugeGroup, ∀ x, ‖F.gaugeTransform g A x - B x‖ ≤
      2 * (∑ k, w k x * ‖F.gaugeTransform (u k) A x - F.gaugeTransform (v k) B x‖ +
        (∑ k, ‖(MetricBundle.trivial T ℝ).gradient (w k) x‖) * δ) := by
  obtain ⟨g, hg⟩ := exists_section_of_pieces (F := F) (S := univ) hA hB hw hw1
    (fun k x _ hk => hu k x hk) hδ fun k m x _ hk => huv k m x hk
  exact ⟨g, ⟨MetricBundle.isSmooth_iff.2 fun x => (hg x trivial).1.1, fun x =>
    (hg x trivial).1.2⟩, fun x => (hg x trivial).2⟩

end QuaternionBundle

end FurtherProofs.Orbifold

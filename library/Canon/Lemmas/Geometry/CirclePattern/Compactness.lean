/-
Subsequences of radii of circle patterns.
-/
import Mathlib.Topology.Sequences
import Canon.Lemmas.Geometry.CirclePattern.Shrinking

/-!
# Degenerations of circle patterns

A sequence of positive radii has a subsequence that converges to positive radii, or along which
some circles shrink to points, or along which some grow without bound; in the last two cases the
angle total at those circles tends to its supremum, respectively infimum.

## Main results

* `CirclePattern.exists_subseq_radii`: the trichotomy.
-/

noncomputable section

open Real Set Filter
open scoped Topology

namespace CirclePattern

variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (V × V × V)} {θ : V → V → ℝ}
  {B : Finset V} {b : V → ℝ}

/-- A sequence of radii fixed on `B` subconverges to positive radii, or degenerates at a set `M`
disjoint from `B`, where the angle total then tends to one of its two bounds. -/
theorem exists_subseq_radii {θs : ℕ → V → V → ℝ} (hθ : ∀ u v, θ u v ∈ Icc 0 (π / 2))
    (hθs : ∀ n u v, θs n u v ∈ Icc 0 (π / 2))
    (hlim : ∀ u v, Tendsto (fun n => θs n u v) atTop (𝓝 (θ u v))) {rs : ℕ → V → ℝ}
    (hr : ∀ n v, 0 < rs n v) (hrb : ∀ n, ∀ v ∈ B, rs n v = b v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ r : V → ℝ, (∀ v, 0 < r v) ∧ (∀ v ∈ B, r v = b v) ∧
          ∀ v, Tendsto (fun n => rs (φ n) v) atTop (𝓝 (r v))) ∨
        (∃ M : Finset V, M.Nonempty ∧ Disjoint M B ∧
          (∀ v, v ∈ M ↔ Tendsto (fun n => rs (φ n) v) atTop (𝓝 0)) ∧
          Tendsto (fun n => angleTotal T (θs (φ n)) (rs (φ n)) M) atTop (𝓝 (maxAngle T θ M))) ∨
        ∃ M : Finset V, M.Nonempty ∧ Disjoint M B ∧
          ((∀ v ∈ M, Tendsto (fun n => rs (φ n) v) atTop atTop) ∧
            ∀ v ∉ M, ∃ x, 0 < x ∧ Tendsto (fun n => rs (φ n) v) atTop (𝓝 x)) ∧
          Tendsto (fun n => angleTotal T (θs (φ n)) (rs (φ n)) M) atTop (𝓝 (minAngle T θ M))) := by
  let ws : ℕ → V → ℝ := fun n v => rs n v / (1 + rs n v)
  have hws : ∀ n, ws n ∈ Set.univ.pi fun _ : V => Icc (0 : ℝ) 1 := fun n v _ => by
    have := hr n v
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  obtain ⟨w, hw, φ, hφ, hwlim⟩ :=
    (isCompact_univ_pi fun _ : V => isCompact_Icc).tendsto_subseq hws
  have hlim' : ∀ v, Tendsto (fun n => ws (φ n) v) atTop (𝓝 (w v)) := fun v =>
    (tendsto_pi_nhds.1 hwlim) v
  have hrw : ∀ n v, rs n v = ws n v / (1 - ws n v) := fun n v => by
    have h1 : (1 : ℝ) + rs n v ≠ 0 := by linarith [hr n v]
    simp only [ws]
    rw [one_sub_div h1, div_div_div_cancel_right₀ h1, add_sub_cancel_right, div_one]
  have hfin : ∀ v, w v ≠ 1 →
      Tendsto (fun n => rs (φ n) v) atTop (𝓝 (w v / (1 - w v))) := fun v hv =>
    ((hlim' v).div ((hlim' v).const_sub 1) (sub_ne_zero.2 (Ne.symm hv))).congr fun n =>
      (hrw _ v).symm
  have hinv : ∀ v, w v ≠ 0 →
      Tendsto (fun n => (rs (φ n) v)⁻¹) atTop (𝓝 ((1 - w v) / w v)) := fun v hv =>
    (((hlim' v).const_sub 1).div (hlim' v) hv).congr fun n => by rw [hrw _ v, inv_div]; rfl
  have hzero : ∀ v, w v = 0 → Tendsto (fun n => rs (φ n) v) atTop (𝓝 0) := fun v hv => by
    have := hfin v (by rw [hv]; exact zero_ne_one)
    rwa [hv, zero_div] at this
  have htop : ∀ v, w v = 1 → Tendsto (fun n => rs (φ n) v) atTop atTop := fun v hv => by
    have := hinv v (by rw [hv]; exact one_ne_zero)
    rw [hv, sub_self, zero_div] at this
    have := (tendsto_nhdsWithin_iff.2 ⟨this, Eventually.of_forall fun n =>
      mem_Ioi.2 (inv_pos.2 (hr _ v))⟩).inv_tendsto_nhdsGT_zero
    exact this.congr fun n => by simp only [Pi.inv_apply, inv_inv]
  have hnz : ∀ v, w v ≠ 0 → ¬Tendsto (fun n => rs (φ n) v) atTop (𝓝 0) := fun v hv h => by
    have h1 := h.mul (hinv v hv)
    rw [zero_mul] at h1
    exact one_ne_zero (tendsto_nhds_unique
      (tendsto_const_nhds.congr fun n => (mul_inv_cancel₀ (hr _ v).ne').symm) h1)
  have hpos : ∀ v, w v ≠ 0 → w v ≠ 1 → 0 < w v / (1 - w v) := fun v h0 h1 =>
    div_pos ((hw v trivial).1.lt_of_ne h0.symm) (sub_pos.2 ((hw v trivial).2.lt_of_ne h1))
  have hB : ∀ v ∈ B, w v ∈ Ioo (0 : ℝ) 1 := fun v hv => by
    have hb : 0 < b v := hrb 0 v hv ▸ hr 0 v
    have : w v = b v / (1 + b v) := tendsto_nhds_unique (hlim' v)
      (tendsto_const_nhds.congr fun n => by simp only [ws, hrb _ v hv])
    rw [this]
    exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  refine ⟨φ, hφ, ?_⟩
  classical
  by_cases h0 : ∃ v, w v = 0
  · right; left
    refine ⟨Finset.univ.filter (w · = 0), by simpa [Finset.Nonempty] using h0,
      Finset.disjoint_left.2 fun v hv hvB => (hB v hvB).1.ne' (Finset.mem_filter.1 hv).2,
      fun v => ⟨fun hv => hzero v (Finset.mem_filter.1 hv).2, fun h => Finset.mem_filter.2
        ⟨Finset.mem_univ v, by_contra fun hne => hnz v hne h⟩⟩,
      tendsto_angleTotal hθ (fun n => hθs _) (fun u v => (hlim u v).comp hφ.tendsto_atTop)
        (fun n v => hr _ v) fun u hu v hv => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    have := (hzero u hu).mul (hinv v hv)
    rw [zero_mul] at this
    exact this.congr fun n => (div_eq_mul_inv _ _).symm
  by_cases h1 : ∃ v, w v = 1
  · right; right
    refine ⟨Finset.univ.filter (w · = 1), by simpa [Finset.Nonempty] using h1,
      Finset.disjoint_left.2 fun v hv hvB => (hB v hvB).2.ne (Finset.mem_filter.1 hv).2,
      ⟨fun v hv => htop v (Finset.mem_filter.1 hv).2, fun v hv => ?_⟩, ?_⟩
    · have hv1 : w v ≠ 1 := fun h => hv (Finset.mem_filter.2 ⟨Finset.mem_univ v, h⟩)
      exact ⟨_, hpos v (not_exists.1 h0 v) hv1, hfin v hv1⟩
    refine Tendsto.congr (fun n => (angleTotal_compl (hθs (φ n)) (hr (φ n))).symm) ?_
    refine (tendsto_angleTotal hθ (fun n => hθs _) (fun u v => (hlim u v).comp hφ.tendsto_atTop)
      (fun n v => hr _ v) fun u hu v hv => ?_).const_sub _
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu hv
    have := (hfin u hu).mul (hinv v (by rw [hv]; exact one_ne_zero))
    rw [hv, sub_self, zero_div, mul_zero] at this
    exact this.congr fun n => (div_eq_mul_inv _ _).symm
  push Not at h0 h1
  left
  refine ⟨fun v => w v / (1 - w v), fun v => hpos v (h0 v) (h1 v), fun v hv => ?_,
    fun v => hfin v (h1 v)⟩
  exact tendsto_nhds_unique (hfin v (h1 v))
      (tendsto_const_nhds.congr fun n => (hrb _ v hv).symm)

end CirclePattern

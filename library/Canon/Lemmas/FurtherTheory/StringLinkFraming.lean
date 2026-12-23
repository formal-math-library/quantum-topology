/-
Existence of framings of the arcs of a tangle.
-/
import Canon.Tangle.Framed
import Canon.Lemmas.Tangle.FrameCurves
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Framings of tangles of intervals

A tangle of intervals has a framing as soon as it does not leave the faces of its box along the
`y`-axis, the direction of the framing vector at the end points, and only then.

* `FurtherTheory.StringLinkFraming.exists_field`: a framing field along one curve, built from a
  constant direction that the velocity never has and from two short segments at the ends.
* `FurtherTheory.StringLinkFraming.exists_framed_iff`: which tangles of intervals have a framing.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory.StringLinkFraming

/-- Along a smooth curve of vectors there is a constant vector that is a multiple of none of
them and that lies in neither of two planes spanned by a given vector and a vector of the
curve. -/
theorem exists_direction {τ : ℝ → (ℝ × ℝ × ℝ)} (hτ : ContDiff ℝ 1 τ) (e : (ℝ × ℝ × ℝ)) :
    ∃ u : (ℝ × ℝ × ℝ), (∀ t r : ℝ, u ≠ r • τ t) ∧ (∀ x y : ℝ, u ≠ x • e + y • τ 0) ∧
      ∀ x y : ℝ, u ≠ x • e + y • τ 1 := by
  have hrank : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ (ℝ × ℝ × ℝ) := by simp
  have hd : Dense (range fun p : ℝ × ℝ => p.1 • τ p.2)ᶜ :=
    ContDiff.dense_compl_range_of_finrank_lt_finrank
      (contDiff_fst.smul (hτ.comp contDiff_snd)) hrank
  let L : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) := fun v =>
    (LinearMap.fst ℝ ℝ ℝ).smulRight e + (LinearMap.snd ℝ ℝ ℝ).smulRight v
  have hL : ∀ v, Dense (range (L v))ᶜ ∧ IsOpen (range (L v))ᶜ := by
    intro v
    refine ⟨ContDiff.dense_compl_range_of_finrank_lt_finrank ?_ hrank, ?_⟩
    · exact (L v).toContinuousLinearMap.contDiff
    · rw [← LinearMap.coe_range]
      exact (Submodule.closed_of_finiteDimensional _).isOpen_compl
  have hd' : Dense ((range (L (τ 0)))ᶜ ∩ (range (L (τ 1)))ᶜ ∩
      (range fun p : ℝ × ℝ => p.1 • τ p.2)ᶜ) :=
    ((hL (τ 0)).1.inter_of_isOpen_left (hL (τ 1)).1 (hL (τ 0)).2).inter_of_isOpen_left hd
      ((hL (τ 0)).2.inter (hL (τ 1)).2)
  obtain ⟨u, ⟨h0, h1⟩, h2⟩ := hd'.nonempty
  refine ⟨u, fun t r h => h2 ⟨(r, t), h.symm⟩, fun x y h => h0 ⟨(x, y), ?_⟩,
    fun x y h => h1 ⟨(x, y), ?_⟩⟩ <;> simp [L, h]

/-- Near a parameter at which a segment misses the line of the velocity it misses it too. -/
theorem eventually_segment_ne {τ : ℝ → (ℝ × ℝ × ℝ)} (hτ : Continuous τ) {e u : (ℝ × ℝ × ℝ)} {t₀ : ℝ}
    (h0 : τ t₀ ≠ 0) (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, e + s • (u - e) ≠ r • τ t₀) :
    ∀ᶠ t in 𝓝 t₀, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, e + s • (u - e) ≠ r • τ t := by
  have hG : Continuous fun q : ℝ × ℝ => (![τ q.1, e + q.2 • (u - e)] : Fin 2 → (ℝ × ℝ × ℝ)) := by
    refine continuous_pi fun k => ?_
    fin_cases k
    · exact hτ.comp continuous_fst
    · change Continuous fun q : ℝ × ℝ => e + q.2 • (u - e)
      fun_prop
  have key : ∀ᶠ t in 𝓝 t₀, ∀ s ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![τ t, e + s • (u - e)] :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
      (hG.continuousAt (x := (t₀, s))).eventually_mem (isOpen_setOfPred_linearIndependent.mem_nhds
        (show LinearIndependent ℝ (![τ t₀, e + s • (u - e)] : Fin 2 → (ℝ × ℝ × ℝ)) from
          (LinearIndependent.pair_iff' h0).2 fun r hr => h s hs r hr.symm))
  filter_upwards [key] with t ht s hs r hr
  exact (LinearIndependent.pair_iff' ((ht s hs).ne_zero 0)).1 (ht s hs) r hr.symm

/-- A smooth field along the unit interval that is nowhere a multiple of the velocity and has
the value `(0, -1, 0)` at both ends, where the velocity is not along the `y`-axis. -/
theorem exists_field {τ : ℝ → (ℝ × ℝ × ℝ)} (hτ : ContDiff ℝ 1 τ)
    (h0 : (τ 0).1 ≠ 0 ∨ (τ 0).2.2 ≠ 0) (h1 : (τ 1).1 ≠ 0 ∨ (τ 1).2.2 ≠ 0) :
    ∃ ν : ℝ → (ℝ × ℝ × ℝ), ContDiff ℝ ∞ ν ∧ ν 0 = (0, -1, 0) ∧ ν 1 = (0, -1, 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, ν t ≠ r • τ t := by
  set e : (ℝ × ℝ × ℝ) := (0, -1, 0) with he
  obtain ⟨u, hu, hu0, hu1⟩ := exists_direction hτ e
  have hseg : ∀ v : (ℝ × ℝ × ℝ), (v.1 ≠ 0 ∨ v.2.2 ≠ 0) → (∀ x y : ℝ, u ≠ x • e + y • v) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, e + s • (u - e) ≠ r • v := by
    intro v hv huv s _ r hr
    rcases eq_or_ne s 0 with rfl | hs
    · rw [zero_smul, add_zero] at hr
      exact TangleB.depth_ne_smul hv r hr
    · refine huv (1 - s⁻¹) (s⁻¹ * r) ?_
      rw [mul_smul, ← hr, smul_add, inv_smul_smul₀ hs]
      module
  have hne : ∀ v : (ℝ × ℝ × ℝ), (v.1 ≠ 0 ∨ v.2.2 ≠ 0) → v ≠ 0 := by
    rintro v hv rfl
    simp at hv
  obtain ⟨δ₀, hδ₀, hd0⟩ := Metric.eventually_nhds_iff.1
    (eventually_segment_ne hτ.continuous (hne _ h0) (hseg _ h0 hu0))
  obtain ⟨δ₁, hδ₁, hd1⟩ := Metric.eventually_nhds_iff.1
    (eventually_segment_ne hτ.continuous (hne _ h1) (hseg _ h1 hu1))
  set δ : ℝ := min δ₀ δ₁ with hδdef
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  set χ : ℝ → ℝ := fun t => Real.smoothTransition (t / δ) *
    Real.smoothTransition ((1 - t) / δ) with hχ
  have hχs : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ))
  have hχ01 : ∀ t, χ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hχ0 : χ 0 = 0 := by simp [hχ, Real.smoothTransition.zero_of_nonpos]
  have hχ1 : χ 1 = 0 := by simp [hχ, Real.smoothTransition.zero_of_nonpos]
  refine ⟨fun t => e + χ t • (u - e), contDiff_const.add (hχs.smul contDiff_const),
    by simp [hχ0], by simp [hχ1], fun t ht r => ?_⟩
  by_cases hmid : δ ≤ t ∧ t ≤ 1 - δ
  · have e1 : χ t = 1 := by
      have a : Real.smoothTransition (t / δ) = 1 :=
        Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ]; linarith [hmid.1])
      have b : Real.smoothTransition ((1 - t) / δ) = 1 :=
        Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ]; linarith [hmid.2])
      simp [hχ, a, b]
    simp only [e1, one_smul, add_sub_cancel]
    exact hu t r
  · rcases not_and_or.1 hmid with h | h
    · exact hd0 (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        linarith [min_le_left δ₀ δ₁]) (χ t) (hχ01 t) r
    · exact hd1 (by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
        linarith [min_le_right δ₀ δ₁]) (χ t) (hχ01 t) r

variable {m : ℕ}

/-- A tangle of intervals has a framing exactly when no arc has the direction of the `y`-axis at
one of its end points. -/
theorem exists_framed_iff (T : TangleB m 0) :
    (∃ F : FramedTangleB m 0, F.toTangleB = T) ↔
      ∀ i, ((deriv (T.arc i) 0).1 ≠ 0 ∨ (deriv (T.arc i) 0).2.2 ≠ 0) ∧
        ((deriv (T.arc i) 1).1 ≠ 0 ∨ (deriv (T.arc i) 1).2.2 ≠ 0) := by
  constructor
  · rintro ⟨F, rfl⟩ i
    constructor <;> by_contra hcon <;> rw [not_or, not_not, not_not] at hcon
    · have h := F.arcFrame_not_tangent i 0 (left_mem_Icc.2 zero_le_one)
        (-((deriv (F.arc i) 0).2.1)⁻¹)
      rw [F.arcFrame_zero] at h
      exact h (TangleB.depth_eq_smul (F.arc_deriv_ne_zero i 0 (left_mem_Icc.2 zero_le_one))
        hcon.1 hcon.2)
    · have h := F.arcFrame_not_tangent i 1 (right_mem_Icc.2 zero_le_one)
        (-((deriv (F.arc i) 1).2.1)⁻¹)
      rw [F.arcFrame_one] at h
      exact h (TangleB.depth_eq_smul (F.arc_deriv_ne_zero i 1 (right_mem_Icc.2 zero_le_one))
        hcon.1 hcon.2)
  · intro h
    have hτ : ∀ i, ContDiff ℝ 1 (deriv (T.arc i)) := fun i =>
      ((contDiff_infty_iff_deriv.1 (T.arc_contDiff i)).2).of_le (by exact_mod_cast le_top)
    choose ν hν h0 h1 hne using fun i => exists_field (hτ i) (h i).1 (h i).2
    exact ⟨{ T with
      arcFrame := ν
      circleFrame := fun j => j.elim0
      arcFrame_not_tangent := hne
      arcFrame_zero := h0
      arcFrame_one := h1
      arcFrame_contDiff := hν
      circleFrame_not_tangent := fun j => j.elim0
      circleFrame_periodic := fun j => j.elim0
      circleFrame_contDiff := fun j => j.elim0 }, rfl⟩

/-- A smooth angle of a framing of a vertical strand makes an integer number of full turns. -/
theorem exists_int_turns {θ : ℝ} {θ' : ℝ} (h : Real.sin θ = 0 ∧ Real.cos θ = 1)
    (h' : Real.sin θ' = 0 ∧ Real.cos θ' = 1) : ∃ k : ℤ, θ' - θ = 2 * Real.pi * k := by
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff θ).1 h.2
  obtain ⟨n', hn'⟩ := (Real.cos_eq_one_iff θ').1 h'.2
  exact ⟨n' - n, by rw [← hn, ← hn']; push_cast; ring⟩

end FurtherTheory.StringLinkFraming

end

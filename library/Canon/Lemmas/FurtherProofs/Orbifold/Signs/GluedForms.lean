/-
Gluing of orienting two-forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.UnitSection
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.PulledForms

/-!
# Orienting two-forms from local ones

Orienting two-forms over open parts of a four-orbifold which agree up to positive factors are the
restrictions of one, up to positive factors.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.exists_isOrientingForm`: **gluing.**
-/

open scoped Manifold Matrix
open Set

namespace FurtherProofs.Orbifold.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4}

/-- **Gluing**: two-forms over open parts which agree up to positive factors. -/
theorem exists_isOrientingForm {κ : Type*} {U : κ → Set M} (hU : ∀ k, IsOpen (U k))
    (hc : ⋃ k, U k = univ) {b : κ → M → Matrix (Fin 4) (Fin 4) ℝ}
    (hb : ∀ k, ∀ x ∈ U k, T.IsOrientingFormAt (b k) x)
    (h : ∀ k l, ∀ x ∈ U k ∩ U l, ∃ c > (0 : ℝ), b l x = c • b k x) :
    ∃ a, T.IsOrientingForm a ∧ ∀ k, ∀ x ∈ U k, ∃ c > (0 : ℝ), a x = c • b k x := by
  choose k hk using fun x => mem_iUnion.1 (hc.symm ▸ mem_univ x : x ∈ ⋃ k, U k)
  let r (l : κ) (x : M) : ℝ := ‖tensor (b l x)‖⁻¹
  have h0 {l : κ} {x : M} (hx : x ∈ U l) : tensor (b l x) ≠ 0 := fun h1 =>
    (hb l x hx).ne_zero (Matrix.ext fun i m => congrArg
      (fun v : PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ => v i m) h1)
  have hr {l : κ} {x : M} (hx : x ∈ U l) : 0 < r l x := inv_pos.2 (norm_pos_iff.2 (h0 hx))
  have h1 {l : κ} {x : M} (hx : x ∈ U l) : r (k x) x • b (k x) x = r l x • b l x := by
    obtain ⟨c, hc, h⟩ := h (k x) l x ⟨hk x, hx⟩
    have h2 : tensor (b l x) = c • tensor (b (k x) x) := congrArg tensor h
    simp only [r]
    rw [h2, h, norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_right_comm,
      inv_mul_cancel₀ hc.ne', one_mul]
  refine ⟨fun x => r (k x) x • b (k x) x, isOrientingForm_iff.2 fun x => ?_,
    fun l x hx => ⟨r l x, hr hx, h1 hx⟩⟩
  have h2 := hb (k x) x (hk x)
  have h3 : b (k x) (OrbifoldSpace.proj (OrbifoldSpace.lift (I := I) x)) = b (k x) x := by
    rw [OrbifoldSpace.proj_lift]
  refine ⟨?_, ?_, ?_, smul_ne_zero (hr (hk x)).ne' h2.ne_zero⟩
  · have h4 : (MetricBundle.trivial T ℝ).forms.forms.IsSmoothAt
        (fun y => r (k x) y • tensor (b (k x) y)) x :=
      (InstantonKnot.MetricBundle.IsSmoothAt.inv_norm_smul h2.isSmoothAt
        (fun h => h0 (hk x) ((congrArg tensor h3).symm.trans h))).2
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [(hU (k x)).mem_nhds (hk x)] with y hy
    exact congrArg tensor (h1 hy)
  · rw [Matrix.transpose_smul, h2.transpose_eq, smul_neg]
  · simp only [Matrix.smul_apply, smul_eq_mul]
    exact (mul_nonneg (sq_nonneg (r (k x) x)) h2.nonneg).trans_eq (by ring)

end FurtherProofs.Orbifold.MetricFrame

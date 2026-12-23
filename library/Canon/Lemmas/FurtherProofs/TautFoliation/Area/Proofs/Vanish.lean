/-
A flattened one-form made zero near the zeros of the changed flow.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.Cancel
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.InnerParts
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.RimPotential
import Canon.Lemmas.FurtherProofs.TautFoliation.Flatten.Proofs.Rims
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Settles

/-!
# A flattened one-form that is zero near the zeros of the changed flow

The zeros of the changed flow on a rim lie where a flattened one-form is closed.  There it is the
differential of a function, which is taken away.  At the source and the sink of a box nothing is
asked of the form, and it is multiplied by a function.

## Main results

* `FurtherProofs.TautFoliation.IsFlattened.exists_eq_zero_near`
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open FurtherProofs.TautFoliation.RimField
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : ClosedOrientedManifold 3} {N : ℕ} {B : FlowBoxes M.carrier N}
  {l l₀ : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {s : ℝ}

/-- The integral of a differential around a rim. -/
theorem integral_onRim_differential {F : M.carrier → ℝ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ F)
    (i : Fin N) : ∫ θ in 0..2 * Real.pi, onRim B (Manifold.differential (𝓡 3) F) i θ = 0 := by
  set R : ℝ → M.carrier := fun a => B.point i (exp (a * I), 0)
  have hR := contMDiff_rim B i
  have h1 : ∀ θ, HasDerivAt (F ∘ R) (onRim B (Manifold.differential (𝓡 3) F) i θ) θ := fun θ => by
    have h2 : onRim B (Manifold.differential (𝓡 3) F) i θ = fderiv ℝ (F ∘ R) θ 1 := by
      rw [← mfderiv_eq_fderiv, mfderiv_comp θ (hF.mdifferentiableAt (by simp))
        (hR.mdifferentiableAt (by simp))]
      exact Manifold.differential_apply (hF.mdifferentiableAt (by simp)) _
    rw [h2]
    exact ((hF.comp hR).contDiff.differentiable (by simp) θ).hasDerivAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => h1 θ)
    ((continuous_onRim (Manifold.isSmoothForm_differential hF)).intervalIntegrable _ _)]
  simp [R, Complex.exp_two_pi_mul_I]

/-- **A flattened one-form made zero** near the zeros of the changed flow. -/
theorem IsFlattened.exists_eq_zero_near (h : IsFlattened B.toFlowDiscs l l₀ s) (hs : s ≤ 1 / 2)
    (hB : 4 * B.thickness ≤ s) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : M.carrier → E} (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hed : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x)) {K : ℝ} (hK : 0 < K)
    (hl : ∀ x (v : Space), |l₀ x ![v]| ≤ K * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖) :
    ∃ l₁ : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      IsFlattened B.toFlowDiscs l l₁ s ∧
      (∀ x (v : Space), |l₁ x ![v]| ≤ 2 * K * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖) ∧
      (∀ x ∉ B.boxes, l₁ x = l₀ x) ∧ (∀ p ∈ B.newZeros, ∀ᶠ x in 𝓝 p, l₁ x = 0) ∧
      (∀ x ∉ B.toFlowDiscs.insides (3 / 4 * B.halfHeight),
        Manifold.extDeriv (𝓡 3) l₁ x = Manifold.extDeriv (𝓡 3) l₀ x) ∧
      ∀ i, ∫ θ in 0..2 * Real.pi, onRim B l₁ i θ = ∫ θ in 0..2 * Real.pi, onRim B l₀ i θ := by
  have hh := B.halfHeight_pos
  have hε := B.thickness_pos
  have hr := B.isThreshold.sq_lt
  -- the zeros on the rims
  obtain ⟨F, hF, hFW, hFz, hFl⟩ := exists_differential_eq_near h.isSmoothForm he hed
    (Z := B.zerosOf 1 ∪ B.zerosOf 2) ((B.finite_zerosOf 1).union (B.finite_zerosOf 2))
    (W := B.core ∩ interior {x | Manifold.extDeriv (𝓡 3) l₀ x = 0})
    (B.isOpen_core.inter isOpen_interior) (by
      have h1 : ∀ i, ∀ w : ℂ, ‖w‖ = 1 → B.point i (w, 0) ∈ B.core ∩
          interior {x | Manifold.extDeriv (𝓡 3) l₀ x = 0} := fun i w hw =>
        ⟨(B.point_mem_core_iff i (B.mem_box_rim hw)).2 (by
          simp [toPlane, level, normSq_eq_norm_sq, hw, hε]), mem_interior_iff_mem_nhds.2
            (h.eventually_rim hs hB i hw)⟩
      rintro x (hx | hx) <;> obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hx <;> exact h1 i w hw.1)
    (fun x hx => interior_subset (s := {x | Manifold.extDeriv (𝓡 3) l₀ x = 0}) hx.2) hK
  -- the sources and sinks
  set V : Set M.carrier := B.core ∩ ⋃ i, (B.chart i).source ∩
    B.chart i ⁻¹' {y : Space | y 0 ^ 2 + y 1 ^ 2 < 1 - s ∧ |y 2| < 3 / 4 * B.halfHeight}
  have hV : IsOpen V := B.isOpen_core.inter <| isOpen_iUnion fun i =>
    (B.chart i).isOpen_inter_preimage
      ((isOpen_lt (f := fun y : Space => y 0 ^ 2 + y 1 ^ 2) (by fun_prop) continuous_const).inter
        (isOpen_lt (f := fun y : Space => |y 2|) (by fun_prop) continuous_const))
  have hVs : ∀ x ∈ V, ∀ i, x ∈ (B.chart i).source →
      B.chart i x 0 ^ 2 + B.chart i x 1 ^ 2 < 1 - s ∧ |B.chart i x 2| < 3 / 4 * B.halfHeight := by
    rintro x ⟨-, hx⟩ i hi
    obtain ⟨j, hj, hj'⟩ := mem_iUnion.1 hx
    obtain rfl : i = j := by_contra fun hne => disjoint_left.1 (B.disjoint hne) hi hj
    exact hj'
  have hZV : B.zerosOf 0 ∪ B.zerosOf 3 ⊆ V := by
    have h1 : ∀ i, ∀ t : ℝ, |t| = 1 → B.point i (0, t) ∈ V := fun i t ht => by
      have h2 := B.mem_box_axis (t := t) ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      have h3 : t ^ 2 = 1 := by rw [← sq_abs, ht, one_pow]
      refine ⟨(B.point_mem_core_iff i h2).2 ?_, mem_iUnion.2 ⟨i, B.point_mem_source i h2, ?_⟩⟩
      · simp [toPlane, level, h3, hε]
      · rw [mem_preimage, FlowBoxes.point, (B.chart i).right_inv (B.subset_target i ⟨_, h2, rfl⟩)]
        constructor
        · have h4 : 0 < 1 - s := by linarith
          simpa [ofModel] using h4
        · have h4 : |B.halfHeight / 2 * t| < 3 / 4 * B.halfHeight := by
            rw [abs_mul, ht, mul_one, abs_of_pos (half_pos hh)]
            linarith
          simpa [ofModel] using h4
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact h1 i 1 abs_one
    · exact h1 i (-1) (by simp)
  have hZ : IsClosed (B.zerosOf 0 ∪ B.zerosOf 3) :=
    ((B.finite_zerosOf 0).union (B.finite_zerosOf 3)).isClosed
  obtain ⟨t, ht, hZt, htV⟩ := normal_exists_closure_subset hZ hV hZV
  obtain ⟨ψ, hψ1, hψ0, hψ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3)
    (n := (⊤ : ℕ∞)) hZ (ht.interior_eq.symm ▸ hZt)
  -- the form
  have hdF := Manifold.isSmoothForm_differential hF
  set l' := l₀ - Manifold.differential (𝓡 3) F
  have hl' : Manifold.IsSmoothForm (𝓡 3) l' := h.isSmoothForm.sub hdF
  have hd : ∀ x ∉ V, Manifold.extDeriv (𝓡 3) (fun y => (1 - ψ y) • l' y) x =
      Manifold.extDeriv (𝓡 3) l₀ x := fun x hx => by
    have h1 := Manifold.extDeriv_add hl' hdF
    rw [sub_add_cancel, Manifold.differential, Manifold.extDeriv_extDeriv
      (Manifold.isSmoothForm_functionForm hF), add_zero] at h1
    rw [h1]
    refine Manifold.extDeriv_congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hx (htV h)] with y hy
    rw [hψ0 y fun h => hy (subset_closure h), sub_zero, one_smul]
  refine ⟨fun x => (1 - ψ x) • l' x, ⟨.fun_smul (contMDiff_const.sub ψ.contMDiff) hl',
    fun i x hi h1 h2 => ?_, fun x hx => ?_⟩, fun x v => ?_, fun x hx => ?_, fun p hp => ?_,
      fun x hx => ?_, fun i => ?_⟩
  · rw [hd x fun hx => by linarith [(hVs x hx i hi).1, (abs_le.1 h2).1]]
    exact h.extDeriv_eq_zero i x hi h1 h2
  · rw [hd x fun hV => by
      obtain ⟨i, hi, h1⟩ := mem_iUnion.1 hV.2
      linarith [hx i hi h1.2.le, h1.1]]
    exact h.exists_smul x hx
  · have h1 := hψ x
    have h2 : |l' x ![v]| ≤ 2 * K * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖ :=
      (hFl x v).trans (by linarith [hl x v])
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (by linarith [h1.2])]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [h1.1])).trans h2
  · have h1 := fun h => hx (B.mem_boxes_of_mem_core h)
    have h2 : l' x = l₀ x := by
      simp [l', differential_eq_zero fun h => h1 (hFW h).1]
    simp only
    rw [hψ0 x fun h => h1 (htV (subset_closure h)).1, sub_zero, one_smul, h2]
  · have h1 : p ∈ B.zerosOf 0 ∪ B.zerosOf 3 → ∀ᶠ x in 𝓝 p, (1 - ψ x) • l' x = 0 := fun hp => by
      filter_upwards [hψ1.filter_mono (nhds_le_nhdsSet hp)] with x hx
      rw [hx, sub_self, zero_smul]
    have h2 : p ∈ B.zerosOf 1 ∪ B.zerosOf 2 → ∀ᶠ x in 𝓝 p, (1 - ψ x) • l' x = 0 := fun hp => by
      filter_upwards [hFz p hp] with x hx
      rw [show l' x = 0 from sub_eq_zero.2 hx.symm, smul_zero]
    match B.newZeros_subset hp with
    | ⟨0, h⟩ => exact h1 (.inl h)
    | ⟨1, h⟩ => exact h2 (.inl h)
    | ⟨2, h⟩ => exact h2 (.inr h)
    | ⟨3, h⟩ => exact h1 (.inr h)
  · exact hd x fun hV => by
      obtain ⟨i, hi, h1⟩ := mem_iUnion.1 hV.2
      exact hx ⟨i, hi, by linarith [h1.1], h1.2⟩
  · have h1 : ∀ θ, onRim B (fun x => (1 - ψ x) • l' x) i θ =
        onRim B l₀ i θ - onRim B (Manifold.differential (𝓡 3) F) i θ := fun θ => by
      have hb := B.mem_box_rim (norm_exp_ofReal_mul_I θ)
      have h2 := B.normSq_coord i (B.point i (exp (θ * I), 0))
      rw [B.coord_point i hb, normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow] at h2
      have h3 : B.point i (exp (θ * I), 0) ∉ V := fun hV => by
        have h4 := (hVs _ hV i (B.point_mem_source i hb)).1
        nlinarith
      rw [onRim, hψ0 _ fun h => h3 (htV (subset_closure h)), sub_zero, one_smul]
      rfl
    simp only [h1]
    rw [intervalIntegral.integral_sub ((continuous_onRim h.isSmoothForm).intervalIntegrable _ _)
      ((continuous_onRim hdF).intervalIntegrable _ _), integral_onRim_differential hF, sub_zero]

end FurtherProofs.TautFoliation

end

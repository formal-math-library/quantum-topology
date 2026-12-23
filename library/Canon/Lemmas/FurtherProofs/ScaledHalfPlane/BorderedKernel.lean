/-
Solutions of an invertible bordered operator whose values lie in the weighted space are zero.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Family.Forms
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Decaying
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Operator
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.SmoothSections

/-!
# The kernel of a bordered operator

A smooth solution of an invertible bordered operator is zero as soon as its values lie in the
weighted space.  Nothing is asked of its derivatives, because it may be cut off by functions with
small scaled derivatives.

## Main results

* `ScaledHalfPlane.memLp_area_of_isCompact`: maps that vanish off compact sets are in `L⁴`.
* `ScaledHalfPlane.BorderedOperator.IsInvertible.eq_zero`: the kernel is zero.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

/-- A map that is continuous off the marked points and vanishes off a compact part of the half plane
without them lies in `L⁴`. -/
theorem memLp_area_of_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Finset ℂ}
    {C : ℝ} {w : ℂ → ℝ} (hX : IsMarking X) (hw : IsWeight X C w) {g : ℂ → E}
    (hg : ContinuousOn g (upperHalf \ X)) {K : Set ℂ} (hK : IsCompact K) (hKX : K ⊆ upperHalf \ X)
    (h0 : ∀ z ∈ upperHalf \ X, z ∉ K → g z = 0) : MemLp g 4 (area X w) := by
  have hs := fun z (hz : z ∈ upperHalf \ (X : Set ℂ)) => scale_pos hX.1 (z := z) hz.2
  have hmin (z : ℂ) (hz : z ∈ upperHalf \ (X : Set ℂ)) : 0 < min (scale X z) (scale X z)⁻¹ :=
    lt_min (hs z hz) (inv_pos.2 (hs z hz))
  have hc := continuousOn_scale hX
  have hf : ContinuousOn (fun z => w z * ‖g z‖ * (min (scale X z) (scale X z)⁻¹)⁻¹)
      (upperHalf \ X) :=
    (hw.contDiffOn.continuousOn.mul hg.norm).mul ((hc.inf (hc.inv₀ fun z hz => (hs z hz).ne')).inv₀
      fun z hz => (hmin z hz).ne')
  obtain ⟨c, h⟩ := hK.exists_bound_of_continuousOn (hf.mono hKX)
  refine memLp_area_of_norm_le hX hw hg one_pos (C := |c|) fun z hz => ?_
  rw [Real.rpow_one]
  by_cases hzK : z ∈ K
  · exact (mul_inv_le_iff₀ (hmin z hz)).1 ((le_abs_self _).trans ((h z hzK).trans (le_abs_self c)))
  · rw [h0 z hz hzK, norm_zero, mul_zero]
    exact mul_nonneg (abs_nonneg c) (hmin z hz).le

namespace BorderedOperator

variable {d : ℕ} {U Q : Type*} [Fintype U] [Fintype Q] {P : BorderedOperator d U Q}

/-- **The kernel.**  A smooth solution of an invertible bordered operator with values in the
weighted space is zero. -/
theorem IsInvertible.eq_zero {M C : ℝ} {n : ℕ} (h : P.IsInvertible M) (hP : P.IsAdmissible n C)
    {v : ℂ → Fin d → ℂ} (hv : ContDiffOn ℝ ∞ v (upperHalf \ P.marks))
    (hF : ∀ s : ℝ, (s : ℂ) ∉ P.marks → v s ∈ P.boundary s) (hm : MemLp v 4 (area P.marks P.weight))
    {q : U → ℝ} (hq : ∀ z ∈ upperHalf \ P.marks, fderivWithin ℝ v upperHalf z 1 +
      Complex.I • fderivWithin ℝ v upperHalf z Complex.I + P.term z (v z) +
        ∑ j, q j • P.vector j z = 0)
    (hf : ∀ i, ((P.form i).sum fun z ℓ => ℓ (v z)) = 0) :
    q = 0 ∧ ∀ z ∈ upperHalf \ P.marks, v z = 0 := by
  have hX := hP.isMarking
  have hw := hP.isWeight
  obtain ⟨e, -, he₁, he₂⟩ := h
  obtain ⟨χ, D, hD, hχ, hχ01, hχd, hχ1, hχK⟩ := exists_cutoff hX
  have hus (m : ℕ) : ContDiffOn ℝ ∞ (fun z => χ m z • v z) (upperHalf \ P.marks) :=
    ContDiffOn.smul (fun z hz => (hχ m z hz.2).contDiffWithinAt) hv
  have hsec (m : ℕ) : ∃ ξ : sections P.marks P.weight P.boundary,
      (ξ.1 : ℂ → _) =ᵐ[area P.marks P.weight] jet P.marks fun z => χ m z • v z := by
    obtain ⟨K, hK, hKX, hK0⟩ := hχK m
    refine exists_section hX (hus m) (fun s hs => Submodule.smul_mem _ _ (hF s hs))
      (memLp_area_of_isCompact hX hw (continuousOn_jet hX (hus m)) hK hKX fun z hz hzK => ?_)
    have h1 : (fun z => χ m z • v z) =ᶠ[𝓝[upperHalf] z] fun _ => 0 := by
      rw [← nhdsWithin_sdiff hz.2]
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hK.isClosed.isOpen_compl.mem_nhds hzK)] with y hy hyK
      rw [hK0 y hy hyK, zero_smul]
    have h2 : χ m z • v z = 0 := h1.self_of_nhdsWithin hz.1
    rw [jet, h1.fderivWithin_eq h2, h2]
    simp
  choose ξ hξ using hsec
  -- the added right-hand sides
  set Ψ : ℂ → Fin d → ℂ := fun z => scale P.marks z • ∑ j, q j • P.vector j z with hΨ
  have hΨm : MemLp Ψ 4 (area P.marks P.weight) := by
    simp only [hΨ, Finset.smul_sum, smul_comm (scale P.marks _)]
    refine memLp_finsetSum _ fun j _ => MemLp.const_smul (c := q j)
      ⟨?_, (hP.eLpNorm_vector_le j).trans_lt ENNReal.ofReal_lt_top⟩
    exact (aestronglyMeasurable_of_continuousOn ((continuousOn_scale hX).smul
      (hP.continuousOn_vector j))).mono_ac (area_absolutelyContinuous _ _)
  -- the images of the maps that are cut off tend to zero
  have hfst (m : ℕ) : ((e (ξ m, q)).1 : ℂ → Fin d → ℂ) =ᵐ[area P.marks P.weight] fun z =>
      (scale P.marks z * fderivWithin ℝ (χ m) upperHalf z 1) • v z +
        Complex.I • (scale P.marks z * fderivWithin ℝ (χ m) upperHalf z Complex.I) • v z +
          (1 - χ m z) • Ψ z := by
    filter_upwards [he₁ (ξ m, q), coeFn_operator (isBoundedField_symbol hX hP.continuousOn_term
      hP.norm_term_le) (ξ m), hξ m, ae_mem_area P.marks P.weight] with z h1 h2 h3 hz
    have h4 := jet_fun_smul (X := P.marks) hz.1
      ((hχ m z hz.2).differentiableAt (by simp)).differentiableWithinAt
      ((contDiffWithinAt_of_sdiff hv hz).differentiableWithinAt (by simp))
    have h5 : Ψ z = -(scale P.marks z • (fderivWithin ℝ v upperHalf z 1 +
        Complex.I • fderivWithin ℝ v upperHalf z Complex.I + P.term z (v z))) := by
      rw [← smul_neg]
      exact congrArg (scale P.marks z • ·) (eq_neg_of_add_eq_zero_right (hq z hz))
    rw [h1, h2, h3, symbol_apply, h4]
    change _ + Ψ z = _
    rw [sub_smul, one_smul, h5]
    simp only [jet, Prod.smul_mk, Prod.mk_add_mk, add_zero, map_smul, smul_add, smul_neg, mul_smul,
      smul_comm (scale P.marks z) (χ m z), smul_comm (scale P.marks z) Complex.I,
      smul_comm (χ m z) Complex.I]
    abel
  have hlim₁ : Tendsto (fun m => (e (ξ m, q)).1) atTop (𝓝 0) := by
    have hg : MemLp (fun z => 2 * D * ‖v z‖ + ‖Ψ z‖) 4 (area P.marks P.weight) :=
      (hm.norm.const_mul _).add hΨm.norm
    have hle (m : ℕ) : ∀ᵐ z ∂area P.marks P.weight, ‖(e (ξ m, q)).1 z‖ ≤
        2 * (D / (m + 1)) * ‖v z‖ + (1 - χ m z) * ‖Ψ z‖ := by
      filter_upwards [hfst m, ae_mem_area P.marks P.weight] with z h1 hz
      have hs := (scale_pos hX.1 hz.2).le
      have h2 (u : ℂ) (hu : ‖u‖ = 1) :
          ‖(scale P.marks z * fderivWithin ℝ (χ m) upperHalf z u) • v z‖ ≤
            D / (m + 1) * ‖v z‖ := by
        rw [norm_smul, norm_mul, Real.norm_of_nonneg hs,
          ((hχ m z hz.2).differentiableAt (by simp)).fderivWithin (uniqueDiffOn_upperHalf z hz.1)]
        have h3 := (fderiv ℝ (χ m) z).le_opNorm u
        rw [hu, mul_one] at h3
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h3 hs).trans (hχd m z hz.2))
          (norm_nonneg _)
      rw [h1, two_mul, add_mul]
      refine norm_add_le_of_le (norm_add_le_of_le (h2 1 norm_one) ?_) ?_
      · rw [norm_smul, Complex.norm_I, one_mul]
        exact h2 _ Complex.norm_I
      · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hχ01 m z).2)]
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [Lp.norm_def]
    refine (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (FloerAnalysis.LP.tendsto_eLpNorm_zero_of_dominated (by simp) (by simp)
        (fun m => Lp.aestronglyMeasurable _) hg (fun m => ?_) ?_)
    · filter_upwards [hle m] with z hz
      rw [Real.norm_of_nonneg (by positivity)]
      refine hz.trans (add_le_add ?_ (mul_le_of_le_one_left (norm_nonneg _)
        (sub_le_self 1 (hχ01 m z).1)))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_self hD (by simp))
        two_pos.le) (norm_nonneg _)
    · filter_upwards [ae_all_iff.2 hle] with z hz
      refine squeeze_zero_norm hz ?_
      have h1 := ((((tendsto_const_nhds (x := D)).div_atTop (tendsto_atTop_add_const_right _ 1
        tendsto_natCast_atTop_atTop)).const_mul 2).mul_const ‖v z‖).add
          (((hχ1 z).const_sub 1).mul_const ‖Ψ z‖)
      simpa using h1
  have hlim : Tendsto (fun m => e (ξ m, q)) atTop (𝓝 0) := by
    refine hlim₁.prodMk_nhds (tendsto_pi_nhds.2 fun i => ?_)
    have h1 (m : ℕ) : ((P.form i).sum fun z ℓ => ℓ (χ m z • v z)) = (e (ξ m, q)).2 i :=
      (hP.snd_apply (e := (e : _ →L[ℝ] _)) he₂ (ξ m) (hus m).continuousOn
        ((hξ m).fun_comp Prod.fst) q i).symm
    refine Tendsto.congr h1 ?_
    rw [Pi.zero_apply, ← hf i]
    refine tendsto_finsetSum _ fun z _ => ?_
    simpa using (hχ1 z).mul_const (P.form i z (v z))
  -- so they tend to zero themselves
  have h1 : Tendsto (fun m => (ξ m, q)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (e.symm.continuous.tendsto 0).comp hlim
  refine ⟨tendsto_nhds_unique tendsto_const_nhds ((continuous_snd.tendsto _).comp h1),
    fun z hz => ?_⟩
  obtain ⟨_, -, hev⟩ := exists_evaluation d n C
  obtain ⟨E, -, hE⟩ := hev _ _ hX hP.card_le hw P.boundary z hz
  have h2 : Tendsto (fun m => χ m z • v z) atTop (𝓝 0) := by
    simp only [← hE (ξ _) _ (hus _).continuousOn ((hξ _).fun_comp Prod.fst)]
    simpa [Function.comp_def] using
      (E.continuous.tendsto 0).comp ((continuous_fst.tendsto _).comp h1)
  exact tendsto_nhds_unique (by simpa using (hχ1 z).smul_const (v z)) h2

end BorderedOperator

end ScaledHalfPlane

end

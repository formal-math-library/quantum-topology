/-
The depth function of a cusp of a complete hyperbolic structure.
-/
import Canon.Lemmas.Hyperbolic.PinchedFilling.CuspCompact

/-!
# The depth function of a cusp

* `Hyperbolic.CompleteStructure.depthProfile`: the function `s ↦ √(1 + (max 0 s)²) - 1`. It is
  `C¹`, vanishes on `(-∞, 0]`, has derivative in `[0, 1]` and is at least `s - 1`.
* `Hyperbolic.CompleteStructure.CuspChart.depth`: the function on `X` which is
  `depthProfile (log t - 1/2)` at the point of height `t` of the cusp and `0` outside the cusp.
  It is continuous (`CuspChart.continuous_depth`), and in the coordinate of the chart it is
  `depthProfile (log t - 1/2)` on the horoball of height one and on all its translates
  (`CuspChart.depth_proj`).
* `Hyperbolic.CompleteStructure.CuspChart.image_setOf_mem`: the part of a cusp at the heights
  of a set `I` is the projection of the part of the horoball at these heights.
-/

open Metric Set Topology

noncomputable section

namespace Hyperbolic

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-! ## The profile -/

/-- A `C¹` function vanishing on `(-∞, 0]`, with derivative in `[0, 1]`, at least `s - 1`. -/
def depthProfile (s : ℝ) : ℝ := √(1 + (max 0 s) ^ 2) - 1

/-- The square of the positive part has derivative twice the positive part, at every point. -/
theorem hasDerivAt_max_zero_sq (s : ℝ) :
    HasDerivAt (fun s : ℝ => (max 0 s) ^ 2) (2 * max 0 s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h : (fun s : ℝ => (max 0 s) ^ 2) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hs] with u hu
      rw [max_eq_left hu.le]
      simp
    rw [max_eq_left hs.le, mul_zero]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hmem : Ioo (-c) c ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.2 hc) hc
    filter_upwards [hmem] with h hh
    have habs : |h| ≤ c := (abs_lt.2 ⟨hh.1, hh.2⟩).le
    have hmax : |max 0 h| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [max_eq_left h0]
        simp
      · rw [max_eq_right h0]
    simp only [zero_add, max_self, smul_eq_mul, mul_zero, sub_zero, Real.norm_eq_abs, abs_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    calc |max 0 h| ^ 2 ≤ |h| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmax 2
      _ = |h| * |h| := sq _
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  · have h : (fun s : ℝ => (max 0 s) ^ 2) =ᶠ[𝓝 s] fun s => s ^ 2 := by
      filter_upwards [lt_mem_nhds hs] with u hu
      rw [max_eq_right hu.le]
    rw [max_eq_right hs.le]
    have := (hasDerivAt_pow 2 s).congr_of_eventuallyEq h
    simpa using this

/-- The derivative of the profile. -/
theorem hasDerivAt_depthProfile (s : ℝ) :
    HasDerivAt depthProfile (max 0 s / √(1 + (max 0 s) ^ 2)) s := by
  have hpos : 0 < 1 + (max 0 s) ^ 2 := by positivity
  have h := (((hasDerivAt_max_zero_sq s).const_add 1).sqrt hpos.ne').sub_const 1
  have heq : 2 * max 0 s / (2 * √(1 + (max 0 s) ^ 2)) = max 0 s / √(1 + (max 0 s) ^ 2) :=
    mul_div_mul_left _ _ two_ne_zero
  rw [heq] at h
  exact h

/-- The derivative of `depthProfile` at `s` is `m / √(1 + m²)`, where `m` is the maximum of `0` and
`s`. -/
theorem deriv_depthProfile (s : ℝ) :
    deriv depthProfile s = max 0 s / √(1 + (max 0 s) ^ 2) :=
  (hasDerivAt_depthProfile s).deriv

/-- The function `depthProfile` is continuously differentiable. -/
theorem contDiff_depthProfile : ContDiff ℝ 1 depthProfile := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hasDerivAt_depthProfile s).differentiableAt, ?_⟩
  have : deriv depthProfile = fun s => max 0 s / √(1 + (max 0 s) ^ 2) :=
    funext deriv_depthProfile
  rw [this]
  refine (continuous_const.max continuous_id).div
    (Real.continuous_sqrt.comp (continuous_const.add ((continuous_const.max continuous_id).pow 2)))
    fun s => ?_
  have hpos : 0 < 1 + (max 0 s) ^ 2 := by positivity
  exact (Real.sqrt_pos.2 hpos).ne'

/-- The derivative of `depthProfile` has absolute value at most `1`. -/
theorem abs_deriv_depthProfile_le (s : ℝ) : |deriv depthProfile s| ≤ 1 := by
  have hpos : 0 < 1 + (max 0 s) ^ 2 := by positivity
  have hsq : 0 < √(1 + (max 0 s) ^ 2) := Real.sqrt_pos.2 hpos
  rw [deriv_depthProfile, abs_div, abs_of_pos hsq, div_le_one hsq]
  exact Real.abs_le_sqrt (by linarith)

/-- The function `depthProfile` vanishes at every `s ≤ 0`. -/
theorem depthProfile_of_nonpos {s : ℝ} (hs : s ≤ 0) : depthProfile s = 0 := by
  simp [depthProfile, max_eq_left hs]

/-- The function `depthProfile` takes no negative value. -/
theorem depthProfile_nonneg (s : ℝ) : 0 ≤ depthProfile s := by
  have h : (1 : ℝ) ≤ √(1 + (max 0 s) ^ 2) := by
    rw [Real.one_le_sqrt]
    have := sq_nonneg (max 0 s)
    linarith
  simp only [depthProfile]
  linarith

/-- The value of `depthProfile` at `s` is at least `s - 1`. -/
theorem sub_one_le_depthProfile (s : ℝ) : s - 1 ≤ depthProfile s := by
  have h : max 0 s ≤ √(1 + (max 0 s) ^ 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have := le_max_right 0 s
  simp only [depthProfile]
  linarith

/-! ## The cusp in the coordinate of the chart -/

namespace CuspChart

variable {S : CompleteStructure X} (C : S.CuspChart)

/-- Every complex number is a real combination of the two translation vectors. -/
theorem exists_eq_mul_add_mul (z : ℂ) : ∃ x y : ℝ, z = x * C.w + y * C.v := by
  set B := basisOfLinearIndependentOfCardEqFinrank C.linearIndependent (by simp) with hB
  have hz := B.sum_repr z
  rw [Fin.sum_univ_two, hB, coe_basisOfLinearIndependentOfCardEqFinrank] at hz
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul] at hz
  exact ⟨_, _, hz.symm⟩

/-- The point of the horoball of height one with coordinates `(z, t)` is a point of the cusp, of
height `t`. -/
theorem exists_apply_eq_proj {Q : UpperHalfSpace} (hQ : 1 ≤ Q.t) :
    ∃ u₁ u₂ : Circle, C.E (u₁, u₂, ⟨Q.t, hQ⟩) = S.proj (C.g • Q) := by
  obtain ⟨x, y, hxy⟩ := C.exists_eq_mul_add_mul Q.z
  refine ⟨Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y), ?_⟩
  rw [C.apply_exp]
  congr 2
  exact UpperHalfSpace.ext (by rw [UpperHalfSpace.mk_z, hxy]) (by rw [UpperHalfSpace.mk_t])

/-- Every point of the cusp is the projection of a point of the horoball of height one, of the
same height. -/
theorem exists_proj_eq_apply (q : Circle × Circle × Ici (1 : ℝ)) :
    ∃ Q : UpperHalfSpace, Q.t = (q.2.2 : ℝ) ∧ S.proj (C.g • Q) = C.E q := by
  obtain ⟨u₁, u₂, t⟩ := q
  obtain ⟨θ₁, rfl⟩ := Circle.exp_surjective u₁
  obtain ⟨θ₂, rfl⟩ := Circle.exp_surjective u₂
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨UpperHalfSpace.mk ((θ₁ / (2 * Real.pi) : ℝ) * C.w + (θ₂ / (2 * Real.pi) : ℝ) * C.v) t
    (lt_of_lt_of_le one_pos t.2), UpperHalfSpace.mk_t _ _ _, ?_⟩
  rw [← C.apply_exp, mul_div_cancel₀ _ hpi, mul_div_cancel₀ _ hpi]

/-- The part of the cusp at the heights of `I` is the projection of the part of the horoball of
height one at these heights. -/
theorem image_setOf_mem (I : Set ℝ) :
    C.E '' {q | (q.2.2 : ℝ) ∈ I} =
      S.proj '' ((fun P : UpperHalfSpace => C.g • P) '' {P | 1 ≤ P.t ∧ P.t ∈ I}) := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨Q, hQt, hQ⟩ := C.exists_proj_eq_apply q
    exact ⟨_, ⟨Q, ⟨hQt ▸ q.2.2.2, hQt ▸ hq⟩, rfl⟩, hQ⟩
  · rintro ⟨_, ⟨Q, ⟨hQ1, hQI⟩, rfl⟩, rfl⟩
    obtain ⟨u₁, u₂, h⟩ := C.exists_apply_eq_proj hQ1
    exact ⟨_, hQI, h⟩

/-- The part of the cusp above a height `c ≥ 1` is open. -/
theorem isOpen_image_setOf_lt {c : ℝ} (hc : 1 ≤ c) : IsOpen (C.E '' {q | c < (q.2.2 : ℝ)}) :=
  S.isOpen_image_setOf_lt C C.g C.image_setOf_mem hc

/-! ## The depth -/

open Classical in
/-- The depth of a point in a cusp: `depthProfile (log t - 1/2)` at the point of height `t` of
the cusp, and `0` outside the cusp. -/
def depth (x : X) : ℝ :=
  if h : x ∈ range C.E then depthProfile (Real.log ((Classical.choose h).2.2 : ℝ) - 1 / 2) else 0

/-- At the point of height `t` of the cusp, the depth is `depthProfile (log t - 1 / 2)`. -/
theorem depth_apply (q : Circle × Circle × Ici (1 : ℝ)) :
    C.depth (C.E q) = depthProfile (Real.log (q.2.2 : ℝ) - 1 / 2) := by
  have h : C.E q ∈ range C.E := mem_range_self q
  rw [depth, dif_pos h, C.isClosedEmbedding.injective (Classical.choose_spec h)]

/-- The depth vanishes at every point that is not in the part of the cusp above the height `exp (1 /
2)`. -/
theorem depth_of_notMem {x : X} (hx : x ∉ C.E '' {q | Real.exp (1 / 2) < (q.2.2 : ℝ)}) :
    C.depth x = 0 := by
  by_cases h : x ∈ range C.E
  · obtain ⟨q, rfl⟩ := h
    have hq : (q.2.2 : ℝ) ≤ Real.exp (1 / 2) := by
      by_contra hlt
      exact hx ⟨q, lt_of_not_ge hlt, rfl⟩
    have hpos : (0 : ℝ) < q.2.2 := lt_of_lt_of_le one_pos q.2.2.2
    rw [depth_apply]
    refine depthProfile_of_nonpos ?_
    have := (Real.log_le_iff_le_exp hpos).2 hq
    linarith
  · rw [depth, dif_neg h]

/-- The depth of a point in a cusp is a continuous function of the point. -/
theorem continuous_depth : Continuous C.depth := by
  -- on the cusp the depth is continuous
  have hon : ContinuousOn C.depth (range C.E) := by
    rw [continuousOn_iff_continuous_domRestrict]
    set e := C.isClosedEmbedding.isEmbedding.toHomeomorph with he
    have hcomp : (range C.E).domRestrict C.depth =
        (fun q : Circle × Circle × Ici (1 : ℝ) =>
          depthProfile (Real.log (q.2.2 : ℝ) - 1 / 2)) ∘ e.symm := by
      funext x
      obtain ⟨q, rfl⟩ := e.surjective x
      simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
      exact C.depth_apply q
    rw [hcomp]
    refine Continuous.comp ?_ e.symm.continuous
    refine contDiff_depthProfile.continuous.comp ((Real.continuousOn_log.comp_continuous
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)) fun q => ?_).sub
      continuous_const)
    exact (lt_of_lt_of_le one_pos q.2.2.2).ne'
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ C.E '' {q | (1 : ℝ) < (q.2.2 : ℝ)}
  · exact (hon.mono (image_subset_range _ _)).continuousAt
      ((C.isOpen_image_setOf_lt le_rfl).mem_nhds hx)
  · have hclosed : IsClosed (C.E '' {q | Real.exp (1 / 2) ≤ (q.2.2 : ℝ)}) :=
      C.isClosedEmbedding.isClosedMap _ (isClosed_le continuous_const
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
    have hexp : (1 : ℝ) < Real.exp (1 / 2) := Real.one_lt_exp_iff.2 (by norm_num)
    have hxc : x ∈ (C.E '' {q | Real.exp (1 / 2) ≤ (q.2.2 : ℝ)})ᶜ := by
      rintro ⟨q, hq, rfl⟩
      exact hx ⟨q, lt_of_lt_of_le hexp hq, rfl⟩
    have hzero : C.depth =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hclosed.isOpen_compl.mem_nhds hxc] with y hy
      refine C.depth_of_notMem ?_
      rintro ⟨q, hq, rfl⟩
      exact hy ⟨q, le_of_lt (show Real.exp (1 / 2) < (q.2.2 : ℝ) from hq), rfl⟩
    exact continuousAt_const.congr hzero.symm

/-- In the coordinate of the chart the depth is `depthProfile (log t - 1/2)`, on all of the
horoball of height one and on its translates. -/
theorem depth_proj {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) {Q : UpperHalfSpace}
    (hQ : 1 ≤ Q.t) :
    C.depth (S.proj (γ (C.g • Q))) = depthProfile (Real.log Q.t - 1 / 2) := by
  obtain ⟨u₁, u₂, h⟩ := C.exists_apply_eq_proj hQ
  rw [S.proj_apply_of_mem hγ, ← h, depth_apply]

end CuspChart

end CompleteStructure

end Hyperbolic

/-
The line over one point of the 3-sphere, cut down to a bounded interval of times: there the
linearised anti-self-duality operator of every connection is onto.
-/
import Canon.InstantonFloer.CobordismOperator
import Canon.Lemmas.InstantonFloer.PointCylinder
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Canon.Lemmas.Analysis.LinearEquationLine
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The operator over the point `1` for times in `(0, 1)`

Over the subsets `{1}` of the slices with times in `(0, 1)`, the sections are functions of the
time with values in `ℍ × ℍ³` and the linearised operator is `u ↦ u′ + K(a(t)) u` for an algebraic
operator `K` of the value `a(t)` of the connection.

## Main results

* `SingularInstanton.PointCylinder.surjOn_interval`: without the derivative of the perturbation
  at the solution, the operator at every connection is onto.
* `SingularInstanton.PointCylinder.isCobordismInstanton_jump`,
  `SingularInstanton.PointCylinder.exists_target_jump`: a perturbation whose derivative at the
  solution jumps in time makes the operator at that solution fail to be onto.
-/

open scoped Quaternion ContDiff Topology
open Set Filter

noncomputable section

namespace SingularInstanton

namespace PointCylinder

/-- The values of a pair of forms at one point. -/
abbrev PointValue : Type := ℍ[ℝ] × (Fin 3 → ℍ[ℝ])

/-- The point `1` at the times of the interval `(0, 1)` and no point at the other times. -/
def intervalSlices (t : ℝ) : Set ℍ[ℝ] := {x | x = 1 ∧ t ∈ Ioo (0 : ℝ) 1}

/-- The section over the interval with the values `f`. -/
def intervalSection (f : ℝ → PointValue) : PairPath := fun t =>
  restrict (intervalSlices t) (fun _ => (f t).1, fun k _ => (f t).2 k)

/-- The connection that has the same values `a` at all times and points. -/
def constConnection (a : PointValue) : PairPath := fun _ => (fun _ => a.1, fun k _ => a.2 k)

/-- The values at the point `1` of a section. -/
def pointValues (u : PairPath) (t : ℝ) : PointValue := ((u t).1 1, fun k => (u t).2 k 1)

/-- The curl of a left-invariant form and the brackets with the connection with value `a`: the
terms without derivatives of the operator at a point, as a bilinear map. -/
def bracketTerms : PointValue →ₗ[ℝ] PointValue →ₗ[ℝ] PointValue :=
  LinearMap.mk₂ ℝ
    (fun a u => (⁅a.1, u.1⁆ + ∑ k, ⁅a.2 k, u.2 k⁆,
      fun k => ⁅a.1, u.2 k⁆ - ⁅a.2 k, u.1⁆ + ⁅a.2 (k + 1), u.2 (k + 2)⁆ -
        ⁅a.2 (k + 2), u.2 (k + 1)⁆))
    (fun a b u => Prod.ext (by simp [Ring.lie_def, Fin.sum_univ_three, mul_add, add_mul]; abel)
      (funext fun k => by simp [Ring.lie_def, mul_add, add_mul]; abel))
    (fun r a u => Prod.ext
      (by simp [Ring.lie_def, Fin.sum_univ_three, smul_add, smul_sub])
      (funext fun k => by simp [Ring.lie_def, smul_add, smul_sub]))
    (fun a u v => Prod.ext (by simp [Ring.lie_def, Fin.sum_univ_three, mul_add, add_mul]; abel)
      (funext fun k => by simp [Ring.lie_def, mul_add, add_mul]; abel))
    (fun r a u => Prod.ext
      (by simp [Ring.lie_def, Fin.sum_univ_three, smul_add, smul_sub])
      (funext fun k => by simp [Ring.lie_def, smul_add, smul_sub]))

/-- The algebraic part of the operator at a point, at a connection with the value `a`. -/
def pointOperator (a : PointValue) : PointValue →L[ℝ] PointValue :=
  bracketTerms.toContinuousBilinearMap a -
    (2 : ℝ) • ((0 : PointValue →L[ℝ] ℍ[ℝ]).prod (ContinuousLinearMap.snd ℝ _ _))

/-- The value of the algebraic part of the operator. -/
theorem pointOperator_apply (a u : PointValue) :
    pointOperator a u = (⁅a.1, u.1⁆ + ∑ k, ⁅a.2 k, u.2 k⁆,
      fun k => ⁅a.1, u.2 k⁆ - ⁅a.2 k, u.1⁆ + ⁅a.2 (k + 1), u.2 (k + 2)⁆ -
        ⁅a.2 (k + 2), u.2 (k + 1)⁆ - (2 : ℝ) • u.2 k) := by
  refine Prod.ext ?_ (funext fun k => ?_) <;>
    simp [pointOperator, LinearMap.toContinuousBilinearMap_apply, bracketTerms]

/-- The imaginary parts of the values. -/
def imPart : PointValue →L[ℝ] PointValue :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (u.1.im, fun k => (u.2 k).im)
      map_add' := fun u v => by
        refine Prod.ext ?_ (funext fun k => ?_) <;> ext <;> simp
      map_smul' := fun r u => by
        refine Prod.ext ?_ (funext fun k => ?_) <;> ext <;> simp }

/-- The algebraic part of the operator commutes with taking imaginary parts. -/
theorem imPart_pointOperator (a u : PointValue) :
    imPart (pointOperator a u) = pointOperator a (imPart u) := by
  refine Prod.ext ?_ (funext fun k => ?_) <;>
    ext <;> simp [imPart, pointOperator_apply, Ring.lie_def, Fin.sum_univ_three] <;> ring

/-- A function with bounded derivative on `(0, 1)` extends continuously to the line. -/
theorem exists_continuous_eqOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f f' : ℝ → F} {C : ℝ}
    (hf : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (hC : ∀ s ∈ Ioo (0 : ℝ) 1, ‖f' s‖ ≤ C) :
    ∃ g : ℝ → F, Continuous g ∧ EqOn f g (Ioo 0 1) := by
  have h : LipschitzOnWith C.toNNReal f (Ioo (0 : ℝ) 1) :=
    (convex_Ioo 0 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun s hs => (hf s hs).hasDerivWithinAt) fun s hs => by
        rw [← NNReal.coe_le_coe, coe_nnnorm]
        exact (hC s hs).trans (Real.le_coe_toNNReal C)
  obtain ⟨g, hg, he⟩ := h.extend_finite_dimension
  exact ⟨g, hg.continuous, he⟩

/-- On the interval the equation `u′ + K(a) u = w`, with `a` of bounded derivative and `w`
bounded, has a bounded smooth solution with imaginary values when `w` has such values. -/
theorem exists_solution_interval {a : ℝ → PointValue} (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    {C : ℝ} (hC : ∀ s ∈ Ioo (0 : ℝ) 1, ‖deriv a s‖ ≤ C) {w : ℝ → PointValue}
    (hw : ContDiffOn ℝ ∞ w (Ioo 0 1)) (hwi : ∀ s ∈ Ioo (0 : ℝ) 1, imPart (w s) = w s)
    {D : ℝ} (hD : ∀ s ∈ Ioo (0 : ℝ) 1, ‖w s‖ ≤ D) :
    ∃ (u : ℝ → PointValue) (B : ℝ), ContDiffOn ℝ ∞ u (Ioo 0 1) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, imPart (u s) = u s ∧ ‖u s‖ ≤ B ∧
        deriv u s + pointOperator (a s) (u s) = w s := by
  have hda : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt a (deriv a s) s := fun s hs =>
    ((ha.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  obtain ⟨α, hα, hαa⟩ := exists_continuous_eqOn hda hC
  have hwc : ContinuousOn w (Ioo 0 1) := hw.continuousOn
  set W : ℝ → PointValue := fun s => ∫ r in (1 / 2 : ℝ)..s, w r
  have hW : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt W (w s) s := fun s hs => by
    have hsub : uIcc (1 / 2 : ℝ) s ⊆ Ioo 0 1 :=
      (ordConnected_Ioo).uIcc_subset ⟨by norm_num, by norm_num⟩ hs
    exact intervalIntegral.integral_hasDerivAt_right ((hwc.mono hsub).intervalIntegrable)
      (hwc.stronglyMeasurableAtFilter isOpen_Ioo s hs) (hwc.continuousAt (isOpen_Ioo.mem_nhds hs))
  obtain ⟨V, hV, hVW⟩ := exists_continuous_eqOn hW hD
  set Φ : ℝ → (PointValue × ℝ) →L[ℝ] (PointValue × ℝ) := fun s =>
    (-(pointOperator (α s)).comp (ContinuousLinearMap.fst ℝ PointValue ℝ) -
      (ContinuousLinearMap.snd ℝ PointValue ℝ).smulRight (pointOperator (α s) (V s))).prod 0
  have hK : Continuous fun s => pointOperator (α s) :=
    ((bracketTerms.toContinuousBilinearMap).continuous.comp hα).sub continuous_const
  have hΦ : Continuous Φ := by
    refine (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
      ((((hK.clm_comp continuous_const).neg).sub ?_).prodMk continuous_const)
    exact (ContinuousLinearMap.smulRightL ℝ (PointValue × ℝ) PointValue
      (ContinuousLinearMap.snd ℝ PointValue ℝ)).continuous.comp (hK.clm_apply hV)
  obtain ⟨G, hG0, hG⟩ := LinearEquationLine.exists_solution
    (𝔸 := (PointValue × ℝ) →L[ℝ] (PointValue × ℝ)) hΦ
  set y : ℝ → PointValue × ℝ := fun s => G s (0, 1)
  have hy : ∀ s, HasDerivAt y (Φ s (y s)) s := fun s => by
    have := (hG s).clm_apply (hasDerivAt_const s ((0 : PointValue), (1 : ℝ)))
    simpa [y] using this
  have hy2 : ∀ s, (y s).2 = 1 := fun s => by
    have h : ∀ r, HasDerivAt (fun r => (y r).2) 0 r := fun r => by
      have h' : (Φ r (y r)).2 = 0 := rfl
      exact ((ContinuousLinearMap.snd ℝ PointValue ℝ).hasFDerivAt.comp_hasDerivAt r (hy r)).congr_deriv
        h'
    rw [is_const_of_deriv_eq_zero (fun r => (h r).differentiableAt) (fun r => (h r).deriv) s 0]
    simp [y, hG0]
  set u₀ : ℝ → PointValue := fun s => (y s).1 + V s
  have hu₀ : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt u₀ (w s - pointOperator (a s) (u₀ s)) s :=
    fun s hs => by
    have h1 : HasDerivAt (fun r => (y r).1) (-pointOperator (a s) ((y s).1) -
        pointOperator (a s) (V s)) s := by
      refine ((ContinuousLinearMap.fst ℝ PointValue ℝ).hasFDerivAt.comp_hasDerivAt s
        (hy s)).congr_deriv ?_
      simp [Φ, hy2 s, hαa hs]
    have h2 : HasDerivAt V (w s) s := (hW s hs).congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using (hVW hr).symm)
    refine (h1.add h2).congr_deriv ?_
    simp only [u₀, map_add]
    abel
  set u : ℝ → PointValue := fun s => imPart (u₀ s)
  have hu : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt u (w s - pointOperator (a s) (u s)) s :=
    fun s hs => by
    have h := imPart.hasFDerivAt.comp_hasDerivAt s (hu₀ s hs)
    rwa [map_sub, hwi s hs, imPart_pointOperator] at h
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun s => (hy s).continuousAt
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := u) (imPart.continuous.comp (hyc.fst.add hV)).continuousOn
  refine ⟨u, B, contDiffOn_infty.2 fun n => ?_, fun s hs => ⟨?_, hB s (Ioo_subset_Icc_self hs), ?_⟩⟩
  · induction n with
    | zero => exact contDiffOn_zero.2 fun s hs => (hu s hs).continuousAt.continuousWithinAt
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun s hs => (hu s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      have hbil : ContDiff ℝ (n : WithTop ℕ∞) (bracketTerms.toContinuousBilinearMap :
          PointValue →L[ℝ] PointValue →L[ℝ] PointValue) := ContinuousLinearMap.contDiff _
      exact ((hw.of_le (mod_cast le_top)).sub (((hbil.comp_contDiffOn
        (ha.of_le (mod_cast le_top))).sub contDiffOn_const).clm_apply ih)).congr
          fun s hs => (hu s hs).deriv
  · refine Prod.ext ?_ (funext fun k => ?_) <;> ext <;> simp [u, imPart]
  · rw [(hu s hs).deriv, sub_add_cancel]

/-- The point `1` is in the slice at the times of the interval. -/
theorem one_mem_intervalSlices {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 1 ∈ intervalSlices t :=
  ⟨rfl, ht⟩

/-- The section with the values `f` has them at the point `1` at the times of the interval. -/
theorem pointValues_intervalSection (f : ℝ → PointValue) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    pointValues (intervalSection f) t = f t := by
  simp [pointValues, intervalSection, restrict, one_mem_intervalSlices ht]

/-- A section over the interval vanishes away from the point `1` and outside the interval. -/
theorem eq_zero_of_notMem {u : PairPath} (hu : IsSmoothSection intervalSlices u) {t : ℝ}
    {x : ℍ[ℝ]} (h : x ∉ intervalSlices t) : (u t).1 x = 0 ∧ ∀ k, (u t).2 k x = 0 :=
  ⟨(hu.2.2 t x).2.1 h, fun k => ((hu.2.2 t x).2.2 k).2 h⟩

/-- A smooth function on the interval with imaginary values is a smooth section. -/
theorem isSmoothSection_intervalSection {f : ℝ → PointValue}
    (hf : ContDiffOn ℝ ∞ f (Ioo 0 1)) (hi : ∀ s ∈ Ioo (0 : ℝ) 1, imPart (f s) = f s) :
    IsSmoothSection intervalSlices (intervalSection f) := by
  have hmap : MapsTo (Prod.fst : ℝ × ℍ[ℝ] → ℝ)
      {p | ‖p.2‖⁻¹ • p.2 ∈ intervalSlices p.1} (Ioo 0 1) := fun p hp => hp.2
  have hg := hf.comp contDiff_fst.contDiffOn hmap
  refine ⟨hg.fst.congr fun p hp => ?_, fun k => ((contDiffOn_pi.1 hg.snd) k).congr fun p hp => ?_,
    fun t x => ?_⟩
  · simp [intervalSection, restrict, mem_ofPred_eq.mp hp]
  · simp [intervalSection, restrict, mem_ofPred_eq.mp hp]
  · by_cases hx : x ∈ intervalSlices t
    · have h := hi t hx.2
      refine ⟨?_, fun h' => absurd hx h', fun k => ⟨?_, fun h' => absurd hx h'⟩⟩
      · rw [show ((intervalSection f t).1 x) = (f t).1 by simp [intervalSection, restrict, hx], ← h]
        simp [imPart]
      · rw [show ((intervalSection f t).2 k x) = (f t).2 k by
          simp [intervalSection, restrict, hx], ← h]
        simp [imPart]
    · simp [intervalSection, restrict, hx]

/-- The values of a smooth section are smooth on the interval and imaginary. -/
theorem contDiffOn_pointValues {u : PairPath} (hu : IsSmoothSection intervalSlices u) :
    ContDiffOn ℝ ∞ (pointValues u) (Ioo 0 1) ∧ ∀ t, imPart (pointValues u t) = pointValues u t := by
  have hline : ContDiff ℝ ∞ fun s : ℝ => (s, (1 : ℍ[ℝ])) := contDiff_id.prodMk contDiff_const
  have hmap : MapsTo (fun s : ℝ => (s, (1 : ℍ[ℝ]))) (Ioo 0 1)
      {p | ‖p.2‖⁻¹ • p.2 ∈ intervalSlices p.1} := fun s hs => by
    simpa using one_mem_intervalSlices hs
  refine ⟨ContDiffOn.prodMk ?_ (contDiffOn_pi.2 fun k => ?_), fun t => ?_⟩
  · simpa [Function.comp_def] using hu.1.comp hline.contDiffOn hmap
  · simpa [Function.comp_def] using (hu.2.1 k).comp hline.contDiffOn hmap
  · obtain ⟨h1, -, h2⟩ := hu.2.2 t 1
    refine Prod.ext ?_ (funext fun k => ?_) <;> ext <;> simp [imPart, pointValues, h1, (h2 _).1]

/-- A section decays in either norm exactly when its values are bounded on the interval. -/
theorem isDecaying_of_bound {u : PairPath} {C : ℝ}
    (hC : ∀ s ∈ Ioo (0 : ℝ) 1, ‖pointValues u s‖ ≤ C) :
    IsDecaying intervalSlices (formNorm fun _ _ => 1) u ∧
      IsDecaying intervalSlices (selfDualNorm fun _ _ => 1) u := by
  have key : ∀ s ∈ Ioo (0 : ℝ) 1, ‖(u s).1 1‖ ^ 2 + 2 * ∑ k : Fin 3, ‖(u s).2 k 1‖ ^ 2 ≤
      (3 * C) ^ 2 := fun s hs => by
    have h := hC s hs
    have h1 : ‖(u s).1 1‖ ≤ C := (norm_fst_le (pointValues u s)).trans h
    have h2 : ∀ k, ‖(u s).2 k 1‖ ≤ C := fun k =>
      ((norm_le_pi_norm (fun j => (u s).2 j 1) k).trans (norm_snd_le (pointValues u s))).trans h
    simp only [Fin.sum_univ_three]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) (h2 0) 2,
      pow_le_pow_left₀ (norm_nonneg _) (h2 1) 2, pow_le_pow_left₀ (norm_nonneg _) (h2 2) 2]
  have hexp : ∀ s ∈ Ioo (0 : ℝ) 1, 3 * C ≤ 3 * |C| * Real.exp 1 * Real.exp (-1 * |s|) :=
    fun s hs => by
    rw [mul_assoc, ← Real.exp_add]
    exact (mul_le_mul_of_nonneg_left (le_abs_self C) (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (by rw [abs_of_pos hs.1]; linarith [hs.2])))
  have hpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ 3 * C := fun s hs => by
    linarith [(norm_nonneg _).trans (hC s hs)]
  refine ⟨⟨1, one_pos, 3 * |C| * Real.exp 1, fun t x ⟨hx, ht⟩ => ?_⟩,
    ⟨1, one_pos, 3 * |C| * Real.exp 1, fun t x ⟨hx, ht⟩ => ?_⟩⟩ <;> subst hx <;>
    refine le_trans ?_ (hexp t ht) <;> refine (Real.sqrt_le_iff.2 ⟨hpos t ht, ?_⟩)
  · refine le_trans ?_ (key t ht)
    simp only [Matrix.one_apply, inv_one, Fin.sum_univ_three, Fin.succ_inj]
    simp
    nlinarith [sq_nonneg ‖(u t).2 0 1‖, sq_nonneg ‖(u t).2 1 1‖, sq_nonneg ‖(u t).2 2 1‖]
  · refine le_of_eq_of_le ?_ (key t ht)
    simp [Matrix.one_apply, Fin.succ_inj]

/-- The values of a section that decays in the norm of 1-forms, or in that of pairs of a function
and a self-dual form, are bounded. -/
theorem exists_bound_of_isDecaying {u : PairPath}
    (hu : IsDecaying intervalSlices (formNorm fun _ _ => 1) u ∨
      IsDecaying intervalSlices (selfDualNorm fun _ _ => 1) u) :
    ∃ C, ∀ s ∈ Ioo (0 : ℝ) 1, ‖pointValues u s‖ ≤ C := by
  have key : ∀ (s r : ℝ), Real.sqrt (‖(u s).1 1‖ ^ 2 + ∑ k : Fin 3, ‖(u s).2 k 1‖ ^ 2) ≤ r →
      ‖pointValues u s‖ ≤ r := fun s r h => by
    refine le_trans ?_ h
    refine max_le (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right
      (Finset.sum_nonneg fun k _ => sq_nonneg _))) ((pi_norm_le_iff_of_nonneg
        (Real.sqrt_nonneg _)).2 fun k => Real.le_sqrt_of_sq_le (le_trans
          (Finset.single_le_sum (f := fun j => ‖(u s).2 j 1‖ ^ 2) (fun j _ => sq_nonneg _)
            (Finset.mem_univ k)) (le_add_of_nonneg_left (sq_nonneg _))))
  have hexp : ∀ (δ C : ℝ), 0 < δ → ∀ s, C * Real.exp (-δ * |s|) ≤ |C| := fun δ C hδ s =>
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg C)
        (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg s])))
  rcases hu with ⟨δ, hδ, C, hC⟩ | ⟨δ, hδ, C, hC⟩ <;>
    refine ⟨|C|, fun s hs => key s _ (le_trans ?_
      ((hC s 1 (one_mem_intervalSlices hs)).trans (hexp δ C hδ s)))⟩
  · refine le_of_eq ?_
    simp [formNorm, Matrix.one_apply, (Fin.succ_ne_zero _).symm, Fin.succ_inj]
  · refine Real.sqrt_le_sqrt ?_
    simp [Matrix.one_apply, Fin.succ_inj, Fin.sum_univ_three]
    nlinarith [sq_nonneg ‖(u s).2 0 1‖, sq_nonneg ‖(u s).2 1 1‖, sq_nonneg ‖(u s).2 2 1‖]

/-- Over the interval the linearised operator at a connection `A` is `u′ + K(a) u`, with `a` the
values of `A`, plus the derivative of the perturbation. -/
theorem pointValues_cobordismOperator (P : ℝ → Form → Form) (A : PairPath) {u : PairPath}
    (hu : IsSmoothSection intervalSlices u) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    pointValues (cobordismOperator intervalSlices (fun _ _ => 1) P A u) t =
      deriv (pointValues u) t + pointOperator (pointValues A t) (pointValues u t) +
        (0, fun k => deriv (fun s : ℝ => P t ((A t).2 + s • (u t).2) k 1) 0) := by
  have hsupp : ∀ s x, x ≠ 1 → (u s).1 x = 0 ∧ ∀ a, (u s).2 a x = 0 := fun s x hx =>
    eq_zero_of_notMem hu fun h => hx h.1
  have hd : DifferentiableAt ℝ (pointValues u) t :=
    ((contDiffOn_pointValues hu).1.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
  have hd1 : deriv (fun s => (u s).1 1) t = (deriv (pointValues u) t).1 :=
    ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t
      hd.hasDerivAt).deriv
  have hd2 : ∀ k, deriv (fun s => (u s).2 k 1) t = (deriv (pointValues u) t).2 k := fun k =>
    (((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ]
      (Fin 3 → ℍ[ℝ]))).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
  have hf : ∀ k, frameDeriv k (raise (fun _ _ => 1) u k.succ t) (1 : ℍ[ℝ]) = 0 := fun k =>
    frameDeriv_eq_zero_of_singleton k fun x hx => by simp [raise, (hsupp t x hx).1, (hsupp t x hx).2]
  have hr : (fun s => raise (fun _ _ => 1) u 0 s (1 : ℍ[ℝ])) = fun s => (u s).1 1 :=
    funext fun s => by simp [raise, (Fin.succ_ne_zero _).symm]
  have h1 : ∀ a, frameDeriv a (u t).1 (1 : ℍ[ℝ]) = 0 := fun a =>
    frameDeriv_eq_zero_of_singleton a fun x hx => (hsupp t x hx).1
  have h2 : ∀ a b, frameDeriv a ((u t).2 b) (1 : ℍ[ℝ]) = 0 := fun a b =>
    frameDeriv_eq_zero_of_singleton a fun x hx => (hsupp t x hx).2 b
  have hrk : ∀ k : Fin 3, raise (fun _ _ => 1) u k.succ t (1 : ℍ[ℝ]) = (u t).2 k 1 := fun k => by
    simp [raise, Matrix.one_apply, Fin.succ_inj, Fin.succ_ne_zero]
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp only [pointValues, cobordismOperator, restrict, indicator_of_mem
      (one_mem_intervalSlices ht), divergence, hf, hr, hd1, hrk, Prod.fst_add, pointOperator_apply,
      congrFun hr t, Matrix.det_one, Real.sqrt_one, inv_one, one_smul, zero_add, add_zero]
    abel
  · simp only [pointValues, cobordismOperator, restrict, indicator_of_mem
      (one_mem_intervalSlices ht), selfDualPart_round, electric, covDeriv, covCurl, h1, h2, hd2,
      Prod.snd_add, Pi.add_apply, pointOperator_apply]
    simp only [zero_add, sub_self]
    abel

/-- Where the derivative of the perturbation at `A` vanishes, the operator does not see it. -/
theorem cobordismOperator_eq_zero_perturbation {P : ℝ → Form → Form} {A u : PairPath}
    (hP : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ b k, deriv (fun s : ℝ => P t ((A t).2 + s • b) k 1) 0 = 0) :
    cobordismOperator intervalSlices (fun _ _ => 1) P A u =
      cobordismOperator intervalSlices (fun _ _ => 1) 0 A u := by
  funext t
  refine Prod.ext rfl (funext fun k => funext fun x => ?_)
  by_cases hx : x ∈ intervalSlices t
  · obtain ⟨rfl, ht⟩ := hx
    simp [cobordismOperator, restrict, one_mem_intervalSlices ht, hP t ht]
  · simp [cobordismOperator, restrict, hx]

/-- The image of a smooth section with bounded values and derivative under the operator of a
constant connection, without perturbation, is a right-hand side. -/
theorem constant_mem_targets (a₀ : PointValue) {u : PairPath}
    (hu : IsSmoothSection intervalSlices u) {B : ℝ}
    (hB : ∀ s ∈ Ioo (0 : ℝ) 1, ‖pointValues u s‖ ≤ B ∧ ‖deriv (pointValues u) s‖ ≤ B) :
    cobordismOperator intervalSlices (fun _ _ => 1) 0 (constConnection a₀) u ∈
      cobordismTargets intervalSlices fun _ _ => 1 := by
  obtain ⟨hs, hi⟩ := contDiffOn_pointValues hu
  set g : ℝ → PointValue := fun s => deriv (pointValues u) s + pointOperator a₀ (pointValues u s)
  have he : cobordismOperator intervalSlices (fun _ _ => 1) 0 (constConnection a₀) u =
      intervalSection g := by
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
      by_cases hx : x ∈ intervalSlices t
    · obtain ⟨rfl, ht⟩ := hx
      simpa [g, pointValues, constConnection, intervalSection, restrict, one_mem_intervalSlices ht]
        using congrArg Prod.fst (pointValues_cobordismOperator 0 (constConnection a₀) hu ht)
    · simp [cobordismOperator, intervalSection, restrict, hx]
    · obtain ⟨rfl, ht⟩ := hx
      simpa [g, pointValues, constConnection, intervalSection, restrict, one_mem_intervalSlices ht]
        using congrFun (congrArg Prod.snd
          (pointValues_cobordismOperator 0 (constConnection a₀) hu ht)) k
    · simp [cobordismOperator, intervalSection, restrict, hx]
  have hg : ContDiffOn ℝ ∞ g (Ioo 0 1) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 hs).2.add
      ((pointOperator a₀).contDiff.comp_contDiffOn hs)
  have hgi : ∀ s ∈ Ioo (0 : ℝ) 1, imPart (g s) = g s := fun s hs' => by
    have hd : HasDerivAt (fun r => imPart (pointValues u r)) (imPart (deriv (pointValues u) s)) s :=
      imPart.hasFDerivAt.comp_hasDerivAt s
        ((hs.contDiffAt (isOpen_Ioo.mem_nhds hs')).differentiableAt (by simp)).hasDerivAt
    simp only [g, map_add, imPart_pointOperator, hi s]
    rw [← hd.deriv, funext hi]
  rw [he]
  refine ⟨isSmoothSection_intervalSection hg hgi,
    (isDecaying_of_bound (C := B + ‖pointOperator a₀‖ * B) fun s hs' => ?_).2⟩
  rw [pointValues_intervalSection g hs']
  exact (norm_add_le _ _).trans (add_le_add (hB s hs').2 (((pointOperator a₀).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hB s hs').1 (norm_nonneg _))))

/-- Over the interval, for a constant model connection at which the derivative of the
perturbation vanishes, the operator without that derivative is onto at every connection that
differs from the model by a section. -/
theorem surjOn_interval {P : ℝ → Form → Form} (a₀ : PointValue)
    (hP : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ b k,
      deriv (fun s : ℝ => P t ((constConnection a₀ t).2 + s • b) k 1) 0 = 0)
    {A : PairPath} (hA : (fun t => restrict (intervalSlices t)
        (A t - reference (constConnection a₀) 0 0 0 0 t)) ∈
      cobordismSections intervalSlices (fun _ _ => 1) P (constConnection a₀)) :
    SurjOn (cobordismOperator intervalSlices (fun _ _ => 1) 0 A)
      (cobordismSections intervalSlices (fun _ _ => 1) P (constConnection a₀))
      (cobordismTargets intervalSlices fun _ _ => 1) := by
  set u₀ : PairPath := fun t => restrict (intervalSlices t)
    (A t - reference (constConnection a₀) 0 0 0 0 t)
  obtain ⟨hd, hdec, hop⟩ := hA
  rw [cobordismOperator_eq_zero_perturbation hP] at hop
  set d := pointValues u₀
  have hval : ∀ t ∈ Ioo (0 : ℝ) 1, pointValues A t = a₀ + d t := fun t ht => by
    refine Prod.ext ?_ (funext fun k => ?_) <;>
      simp [d, u₀, pointValues, restrict, reference, constConnection, one_mem_intervalSlices ht]
  obtain ⟨C, hC⟩ := exists_bound_of_isDecaying (Or.inl hdec)
  obtain ⟨C', hC'⟩ := exists_bound_of_isDecaying (Or.inr hop.2)
  have hd' : ∀ s ∈ Ioo (0 : ℝ) 1, ‖deriv d s‖ ≤ C' + ‖pointOperator a₀‖ * C := fun s hs => by
    have h := pointValues_cobordismOperator 0 (constConnection a₀) hd hs
    have e : deriv d s = pointValues (cobordismOperator intervalSlices (fun _ _ => 1) 0
        (constConnection a₀) u₀) s - pointOperator a₀ (d s) := by
      rw [h]
      refine Prod.ext ?_ (funext fun k => ?_) <;> simp [d, pointValues, constConnection]
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add (hC' s hs) (((pointOperator a₀).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC s hs) (norm_nonneg _))))
  intro w ⟨hw, hwdec⟩
  obtain ⟨D, hD⟩ := exists_bound_of_isDecaying (Or.inr hwdec)
  have hdd : ∀ s ∈ Ioo (0 : ℝ) 1, deriv (fun r => a₀ + d r) s = deriv d s := fun s _ => by
    rw [deriv_const_add']
  obtain ⟨u, B, hu, hu'⟩ := exists_solution_interval
    (contDiffOn_const.add (contDiffOn_pointValues hd).1) (C := C' + ‖pointOperator a₀‖ * C)
    (fun s hs => by rw [hdd s hs]; exact hd' s hs) (contDiffOn_pointValues hw).1
    (fun s _ => (contDiffOn_pointValues hw).2 s) hD
  have hsec : IsSmoothSection intervalSlices (intervalSection u) :=
    isSmoothSection_intervalSection hu fun s hs => (hu' s hs).1
  have hev : ∀ s ∈ Ioo (0 : ℝ) 1, deriv (pointValues (intervalSection u)) s = deriv u s :=
    fun s hs => Filter.EventuallyEq.deriv_eq <| by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using pointValues_intervalSection u hr
  have hKc : Continuous fun a : PointValue => pointOperator a :=
    (bracketTerms.toContinuousBilinearMap).continuous.sub continuous_const
  obtain ⟨Ka, hKa⟩ := (isCompact_closedBall (0 : PointValue) (‖a₀‖ + C)).exists_bound_of_continuousOn
    (f := fun a : PointValue => (pointOperator a : PointValue →L[ℝ] PointValue)) hKc.continuousOn
  have hKa' : ∀ s ∈ Ioo (0 : ℝ) 1, ‖pointOperator (a₀ + d s)‖ ≤ Ka := fun s hs =>
    hKa _ (mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans (by linarith [hC s hs])))
  refine ⟨intervalSection u, ⟨hsec, (isDecaying_of_bound (C := B) fun s hs => ?_).1, ?_⟩, ?_⟩
  · rw [pointValues_intervalSection u hs]
    exact (hu' s hs).2.1
  · rw [cobordismOperator_eq_zero_perturbation hP]
    refine constant_mem_targets a₀ hsec (B := max B (D + Ka * B)) fun s hs => ⟨?_, ?_⟩
    · rw [pointValues_intervalSection u hs]
      exact (hu' s hs).2.1.trans (le_max_left _ _)
    · rw [hev s hs, eq_sub_of_add_eq (hu' s hs).2.2]
      refine le_max_of_le_right ((norm_sub_le _ _).trans (add_le_add (hD s hs)
        (((pointOperator _).le_opNorm _).trans ?_)))
      exact mul_le_mul (hKa' s hs) (hu' s hs).2.1 (norm_nonneg _)
        ((norm_nonneg (pointOperator (a₀ + d s))).trans (hKa' s hs))
  · funext t
    refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
      by_cases hx : x ∈ intervalSlices t
    · obtain ⟨rfl, ht⟩ := hx
      have h := pointValues_cobordismOperator 0 A hsec ht
      rw [hev t ht, pointValues_intervalSection u ht, hval t ht, (hu' t ht).2.2] at h
      simpa [pointValues] using congrArg Prod.fst h
    · rw [(eq_zero_of_notMem hw hx).1]
      simp [cobordismOperator, restrict, hx]
    · obtain ⟨rfl, ht⟩ := hx
      have h := pointValues_cobordismOperator 0 A hsec ht
      rw [hev t ht, pointValues_intervalSection u ht, hval t ht, (hu' t ht).2.2] at h
      simpa [pointValues] using congrFun (congrArg Prod.snd h) k
    · rw [(eq_zero_of_notMem hw hx).2 k]
      simp [cobordismOperator, restrict, hx]

/-- Switched on before the time `1/2`, the perturbation term that is the form itself where it is
small and zero elsewhere. -/
def jumpPerturbation : ℝ → Form → Form := fun t B k x =>
  if t < 1 / 2 ∧ ‖B k x‖ < 1 / 2 then B k x else 0

/-- The values of the connection with the components `imUnit k`. -/
def unitValue : PointValue := (0, fun k => imUnit k)

/-- The derivative of the switched perturbation vanishes at the connection with unit
components. -/
theorem deriv_jumpPerturbation_unit (t : ℝ) (b : Form) (k : Fin 3) :
    deriv (fun s : ℝ => jumpPerturbation t ((constConnection unitValue t).2 + s • b) k 1) 0 = 0 := by
  refine ((hasDerivAt_const (0 : ℝ) (0 : ℍ[ℝ])).congr_of_eventuallyEq ?_).deriv
  have hc : Continuous fun s : ℝ => ‖imUnit k + s • b k 1‖ := by fun_prop
  have : ∀ᶠ s in 𝓝 (0 : ℝ), 1 / 2 < ‖imUnit k + s • b k 1‖ :=
    hc.continuousAt.eventually_const_lt (by simp [norm_imUnit]; norm_num)
  filter_upwards [this] with s hs
  simp only [jumpPerturbation, constConnection, unitValue, Pi.add_apply, Pi.smul_apply]
  exact if_neg fun h => by linarith [h.2]

/-- The derivative of the switched perturbation at the zero connection is the direction before
the time `1/2` and zero after it. -/
theorem deriv_jumpPerturbation_zero (t : ℝ) (b : Form) (k : Fin 3) :
    deriv (fun s : ℝ => jumpPerturbation t ((0 : Form) + s • b) k 1) 0 =
      if t < 1 / 2 then b k 1 else 0 := by
  by_cases ht : t < 1 / 2
  · rw [if_pos ht]
    have h : HasDerivAt (fun s : ℝ => s • b k 1) (b k 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (b k 1)
    refine (h.congr_of_eventuallyEq ?_).deriv
    have hc : Continuous fun s : ℝ => ‖s • b k 1‖ := by fun_prop
    filter_upwards [hc.continuousAt.eventually_lt_const
      (show ‖(0 : ℝ) • b k 1‖ < 1 / 2 by simp)] with s hs
    simp only [jumpPerturbation, zero_add, Pi.smul_apply]
    exact if_pos ⟨ht, hs⟩
  · rw [if_neg ht]
    simp only [jumpPerturbation, ht, false_and, if_false, deriv_const]

/-- The zero connection solves the equations with the switched perturbation on the interval. -/
theorem isCobordismInstanton_jump :
    IsCobordismInstanton intervalSlices (fun _ _ => 1) jumpPerturbation
      (constConnection unitValue) 0 0 0 0 0 := by
  refine ⟨?_, fun t k x _ => ?_⟩
  · have he : (fun t => restrict (intervalSlices t)
        ((0 : PairPath) t - reference (constConnection unitValue) 0 0 0 0 t)) =
          intervalSection fun _ => -unitValue := by
      funext t
      refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
        simp [intervalSection, restrict, reference, constConnection, Set.indicator]
    have hsec : IsSmoothSection intervalSlices (intervalSection fun _ => -unitValue) :=
      isSmoothSection_intervalSection contDiffOn_const fun s _ => by
        refine Prod.ext ?_ (funext fun k => ?_) <;> ext <;> simp [imPart, unitValue, re_imUnit]
    rw [he]
    refine ⟨hsec, (isDecaying_of_bound (C := ‖unitValue‖) fun s hs => ?_).1, ?_⟩
    · rw [pointValues_intervalSection _ hs, norm_neg]
    rw [cobordismOperator_eq_zero_perturbation fun t _ b k => deriv_jumpPerturbation_unit t b k]
    refine constant_mem_targets unitValue hsec (B := ‖unitValue‖) fun s hs => ⟨?_, ?_⟩
    · rw [pointValues_intervalSection _ hs, norm_neg]
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => -unitValue) <| by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using pointValues_intervalSection _ hr,
        deriv_const, norm_zero]
      exact norm_nonneg _
  · simp [selfDualPart_round, curvatureElectric, curvatureForm, covDeriv, frameDeriv,
      jumpPerturbation]

/-- A constant right-hand side is not reached by the operator at the zero connection with the
switched perturbation: the solution would not be smooth at the time `1/2`. -/
theorem exists_target_jump :
    ∃ w ∈ cobordismTargets intervalSlices fun _ _ => 1, ∀ u, IsSmoothSection intervalSlices u →
      cobordismOperator intervalSlices (fun _ _ => 1) jumpPerturbation 0 u ≠ w := by
  set v : PointValue := (0, fun _ => imUnit 0)
  refine ⟨intervalSection fun _ => v, ⟨isSmoothSection_intervalSection contDiffOn_const
    fun s _ => by refine Prod.ext ?_ (funext fun k => ?_) <;> ext <;> simp [imPart, v, re_imUnit],
    (isDecaying_of_bound (C := ‖v‖) fun s hs => by rw [pointValues_intervalSection _ hs]).2⟩,
    fun u hu hw => ?_⟩
  set b : ℝ → ℍ[ℝ] := fun s => (pointValues u s).2 0
  have hb : ContDiffOn ℝ ∞ b (Ioo 0 1) :=
    (contDiffOn_pi.1 (contDiffOn_pointValues hu).1.snd) 0
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hb' := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 hb)
  set g : ℝ → ℍ[ℝ] := fun s => imUnit 0 - deriv b s + (2 : ℝ) • b s
  have heq : ∀ s ∈ Ioo (0 : ℝ) 1, g s = if s < 1 / 2 then b s else 0 := fun s hs => by
    have hd : DifferentiableAt ℝ (pointValues u) s :=
      ((contDiffOn_pointValues hu).1.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)
    have hbd : deriv b s = (deriv (pointValues u) s).2 0 :=
      (((ContinuousLinearMap.proj (0 : Fin 3)).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ]
        (Fin 3 → ℍ[ℝ]))).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt).deriv
    have h := congrFun (congrArg Prod.snd (pointValues_cobordismOperator jumpPerturbation 0 hu hs)) 0
    rw [hw, pointValues_intervalSection _ hs] at h
    simp only [Prod.snd_add, Pi.add_apply, pointOperator_apply, deriv_jumpPerturbation_zero,
      Pi.zero_apply, Prod.snd_zero, v, ← hbd] at h
    simp [Ring.lie_def, pointValues] at h
    simp only [g, h, b, pointValues, one_div]
    abel
  have hg : ∀ s ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ g s := fun s hs =>
    ((differentiableAt_const _).fun_sub
      ((hb'.2.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp))).fun_add
      (((hb.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).fun_const_smul _)
  have hbh : HasDerivAt b (deriv b (1 / 2)) (1 / 2) :=
    ((hb.contDiffAt (isOpen_Ioo.mem_nhds hh)).differentiableAt (by simp)).hasDerivAt
  have hg0 : g (1 / 2) = 0 := by simpa using heq _ hh
  have hb0 : b (1 / 2) = 0 := by
    have h1 : Tendsto g (𝓝[<] (1 / 2)) (𝓝 (g (1 / 2))) :=
      (hg _ hh).continuousAt.continuousWithinAt
    have h2 : Tendsto b (𝓝[<] (1 / 2)) (𝓝 (b (1 / 2))) := hbh.continuousAt.continuousWithinAt
    refine (tendsto_nhds_unique (h2.congr' ?_) h1).trans hg0
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hh)] with s hs hs'
    rw [heq s hs', if_pos (Set.mem_Iio.1 hs)]
  have hder : deriv b (1 / 2) = imUnit 0 := by
    have h : imUnit 0 - deriv b (1 / 2) + (2 : ℝ) • b (1 / 2) = 0 := hg0
    rw [hb0, smul_zero, add_zero, sub_eq_zero] at h
    exact h.symm
  have hleft : HasDerivWithinAt g (imUnit 0) (Iic (1 / 2)) (1 / 2) := by
    rw [← hder]
    refine hbh.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [hg0, hb0])
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hh)] with s hs hs'
    rcases lt_or_eq_of_le (mem_Iic.1 hs) with h | h
    · rw [heq s hs', if_pos h]
    · rw [h, hg0, hb0]
  have hright : HasDerivWithinAt g 0 (Ici (1 / 2)) (1 / 2) := by
    refine (hasDerivWithinAt_const (1 / 2 : ℝ) (Ici (1 / 2)) (0 : ℍ[ℝ])).congr_of_eventuallyEq ?_ hg0
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hh)] with s hs hs'
    rw [heq s hs', if_neg (not_lt.2 (mem_Ici.1 hs))]
  have hd := (hg _ hh).hasDerivAt
  have e1 := (uniqueDiffWithinAt_Iic (1 / 2 : ℝ)).eq_deriv _ hleft hd.hasDerivWithinAt
  have e2 := (uniqueDiffWithinAt_Ici (1 / 2 : ℝ)).eq_deriv _ hright hd.hasDerivWithinAt
  have := congrArg QuaternionAlgebra.imI (e1.trans e2.symm)
  rw [show (imUnit 0).imI = 1 from rfl] at this
  simp at this

/-- On the interval the operator at the zero connection has a kernel: the form `exp(2t)` in one
component. -/
theorem exists_kernel_interval :
    ∃ u ∈ cobordismSections intervalSlices (fun _ _ => 1) 0 0, u ≠ 0 ∧
      cobordismOperator intervalSlices (fun _ _ => 1) 0 0 u = 0 := by
  set f : ℝ → PointValue := fun s => (0, fun _ => Real.exp (2 * s) • imUnit 0)
  have hf : ContDiff ℝ ∞ f := contDiff_const.prodMk (contDiff_pi.2 fun _ =>
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).smul contDiff_const)
  have hsec := isSmoothSection_intervalSection (f := f) hf.contDiffOn fun s _ => by
    refine Prod.ext ?_ (funext fun k => ?_) <;> ext <;> simp [imPart, f, re_imUnit]
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1, deriv (pointValues (intervalSection f)) s = (2 : ℝ) • f s :=
    fun s hs => by
    have h1 : HasDerivAt (fun r : ℝ => Real.exp (2 * r)) (Real.exp (2 * s) * 2) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).exp
    have h2 : HasDerivAt f ((0 : ℍ[ℝ]), fun _ => (Real.exp (2 * s) * 2) • imUnit 0) s :=
      (hasDerivAt_const s _).prodMk (hasDerivAt_pi.2 fun _ => h1.smul_const _)
    rw [Filter.EventuallyEq.deriv_eq (f := f) <| by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using pointValues_intervalSection _ hr,
      h2.deriv]
    refine Prod.ext ?_ (funext fun k => ?_) <;> simp [f, smul_smul, mul_comm]
  have hop : cobordismOperator intervalSlices (fun _ _ => 1) 0 0 (intervalSection f) = 0 := by
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
      by_cases hx : x ∈ intervalSlices t
    · obtain ⟨rfl, ht⟩ := hx
      have h := congrArg Prod.fst (pointValues_cobordismOperator 0 0 hsec ht)
      rw [hd t ht, pointValues_intervalSection f ht] at h
      simpa [pointValues, pointOperator_apply, f, Ring.lie_def] using h
    · simp [cobordismOperator, restrict, hx]
    · obtain ⟨rfl, ht⟩ := hx
      have h := congrFun (congrArg Prod.snd (pointValues_cobordismOperator 0 0 hsec ht)) k
      rw [hd t ht, pointValues_intervalSection f ht] at h
      simpa [pointValues, pointOperator_apply, f, Ring.lie_def] using h
    · simp [cobordismOperator, restrict, hx]
  refine ⟨intervalSection f, ⟨hsec,
    (isDecaying_of_bound (C := Real.exp 2 * ‖imUnit 0‖) fun s hs => ?_).1, ?_⟩, fun h => ?_, hop⟩
  · rw [pointValues_intervalSection f hs]
    refine max_le (by simp [f]; positivity) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_)
    simp only [f, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [hs.2])) (norm_nonneg _)
  · rw [hop]
    exact ⟨⟨contDiffOn_const, fun a => contDiffOn_const, fun t x => by simp⟩, 1, one_pos, 0,
      fun t x _ => by simp [selfDualNorm]⟩
  · have := congrArg (fun q : ℍ[ℝ] => q.imI)
      (congrFun (congrArg Prod.snd (congrArg (fun u : PairPath => pointValues u (1 / 2)) h)) 0)
    rw [pointValues_intervalSection f (by norm_num)] at this
    simp [f, pointValues, imUnit] at this
    exact (mul_ne_zero (Real.exp_pos _).ne' one_ne_zero) this

end PointCylinder

end SingularInstanton

/-
Where two vector functions become dependent.
-/
import Canon.Lemmas.TopologicalTheories.Excision.FrameHolonomy
import Canon.Lemmas.GaugeAnalysis.Marking.GenericPair
import Canon.Lemmas.GaugeAnalysis.Marking.PlaneFrame
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# Where two vector functions become dependent

Near a point at which two functions with values in space become dependent in a generic way, they are
dependent along the zeros of a function onto the plane whose derivative is onto.  Around these zeros
the frame of the two functions makes a full turn, so it does not come from a function with values in
the unit quaternions.

## Main results

* `GaugeAnalysis.Marking.exists_hasStrictFDerivAt_planePart`: the function onto the plane.
* `GaugeAnalysis.Marking.not_forall_liftsRotation_pairFrame`: the full turn.
-/

open scoped Topology Quaternion ContDiff Real
open Set Filter InstantonWeb InstantonWeb.FlatModel FarTopology.Excision.ParallelFrame
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)
open FurtherProofs.InstantonKnot.Official (isRotation_of_lifts)

noncomputable section

namespace GaugeAnalysis.Marking

/-- The part of a vector normal to the image of the first axis under the rotation `T`, as a complex
number. -/
def planePart (T : End3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap ∘L
    (((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∘L star T).prod
      ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∘L star T))

theorem planePart_apply (T : End3) (v : EuclideanSpace ℝ (Fin 3)) :
    planePart T v = ⟨star T v 1, star T v 2⟩ := rfl

variable {T : End3}

/-- The normal part of the image of the axis is zero. -/
theorem planePart_smul_axis (hT : IsRotation T) (c : ℝ) :
    planePart T (c • T (EuclideanSpace.single 0 1)) = 0 := by
  rw [planePart_apply, ← map_smul, show star T (T _) = (star T * T) _ from rfl, hT.1]
  refine Complex.ext ?_ ?_ <;> simp

/-- Vectors with this property are multiples of the image of the axis. -/
theorem eq_smul_axis (hT : IsRotation T) {v : EuclideanSpace ℝ (Fin 3)} (h : planePart T v = 0) :
    v = star T v 0 • T (EuclideanSpace.single 0 1) := by
  have e : star T v = star T v 0 • EuclideanSpace.single 0 1 := by
    ext k
    fin_cases k
    · simp
    · simpa [planePart_apply] using congrArg Complex.re h
    · simpa [planePart_apply] using congrArg Complex.im h
  rw [← map_smul, ← e, show T (star T v) = (T * star T) v from rfl, mul_star_of_isRotation hT]
  rfl

/-- If two vectors are dependent, the first one is a multiple of the second unless this is zero. -/
theorem exists_add_smul_eq_zero {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (h2 : p.2 ≠ 0) (h : ¬ LinearIndependent ℝ ![p.1, p.2]) : ∃ t : ℝ, p.1 + t • p.2 = 0 := by
  rw [linearIndependent_iff_normalPart, not_and_not_right] at h
  exact ⟨-(inner ℝ p.2 p.1 / ‖p.2‖ ^ 2), by
    rw [neg_smul, ← sub_eq_add_neg]
    exact h h2⟩

/-- All complex numbers are normal parts. -/
theorem planePart_surjective (hT : IsRotation T) : Function.Surjective (planePart T) := fun z =>
  ⟨T (EuclideanSpace.single 1 z.re + EuclideanSpace.single 2 z.im), by
    rw [planePart_apply, show star T (T _) = (star T * T) _ from rfl, hT.1]
    refine Complex.ext ?_ ?_ <;> simp⟩

/-- If the second vector has a positive part along the axis, then the vectors are independent
exactly if the first one has a normal part outside the second. -/
theorem linearIndependent_iff_planePart (hT : IsRotation T)
    {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hp : 0 < star T p.2 0) :
    LinearIndependent ℝ ![p.1, p.2] ↔ planePart T (normalPart p) ≠ 0 := by
  have h2 : p.2 ≠ 0 := fun h => by simp [h] at hp
  rw [linearIndependent_iff_normalPart, and_iff_right h2]
  refine not_congr ⟨fun h => by rw [h, map_zero], fun h => ?_⟩
  have h1 := eq_smul_axis hT h
  have h3 := inner_normalPart h2
  rw [h1, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left] at h3
  rw [h1, (mul_eq_zero.1 h3).resolve_right fun h => hp.ne' ?_, zero_smul]
  simpa [ContinuousLinearMap.star_eq_adjoint, EuclideanSpace.inner_single_right] using h

/-- The rotation of a quaternion, applied to the first two axes. -/
theorem apply_axes_of_lifts {q : ℍ[ℝ]} {R : End3} (h : LiftsRotation q R) :
    R (EuclideanSpace.single 0 1) 0 = q.re ^ 2 + q.imI ^ 2 - (q.imJ ^ 2 + q.imK ^ 2) ∧
      R (EuclideanSpace.single 1 1) 1 = q.re ^ 2 - q.imI ^ 2 + (q.imJ ^ 2 - q.imK ^ 2) ∧
        R (EuclideanSpace.single 1 1) 2 = 2 * (q.re * q.imI + q.imJ * q.imK) := by
  have e0 := h.2 (EuclideanSpace.single 0 1)
  have e1 := h.2 (EuclideanSpace.single 1 1)
  refine ⟨(congrArg (·.imI) e0).trans ?_, (congrArg (·.imJ) e1).trans ?_,
    (congrArg (·.imK) e1).trans ?_⟩
  all_goals
    simp [im_re, im_imI, im_imJ, im_imK]
    ring

/-- **No double cover.**  Let rotations turn the second axis once around the first one, and move the
first axis by less than a right angle.  Then quaternions over them do not close up. -/
theorem false_of_turn {q : ℝ → ℍ[ℝ]} (hq : Continuous q) (hper : q.Periodic (2 * π)) {R : ℝ → End3}
    (hR : ∀ θ, LiftsRotation (q θ) (R θ)) (h0 : ∀ θ, 0 < R θ (EuclideanSpace.single 0 1) 0)
    (h1 : ∀ θ, ∃ ρ > 0, R θ (EuclideanSpace.single 1 1) 1 = ρ * Real.cos θ ∧
      R θ (EuclideanSpace.single 1 1) 2 = ρ * Real.sin θ) : False := by
  let φ : ℝ → ℝ := fun θ => (q (θ + π)).imI * (q θ).re - (q (θ + π)).re * (q θ).imI
  have hq' : Continuous fun θ => q (θ + π) := hq.comp (continuous_add_const π)
  have hφ : Continuous φ := ((Quaternion.continuous_imI.comp hq').mul
    (Quaternion.continuous_re.comp hq)).sub ((Quaternion.continuous_re.comp hq').mul
      (Quaternion.continuous_imI.comp hq))
  have hφ' : φ π = -φ 0 := by
    have := hper 0
    simp only [φ, ← two_mul, zero_add] at this ⊢
    rw [this]
    ring
  obtain ⟨θ, -, hθ⟩ := intermediate_value_uIcc (f := φ) (a := 0) (b := π) hφ.continuousOn
    (show (0 : ℝ) ∈ _ by
      rw [hφ', mem_uIcc]
      rcases le_total (φ 0) 0 with h | h
      · exact Or.inl ⟨h, by linarith⟩
      · exact Or.inr ⟨by linarith, h⟩)
  obtain ⟨a1, a2, a3⟩ := apply_axes_of_lifts (hR θ)
  obtain ⟨b1, b2, b3⟩ := apply_axes_of_lifts (hR (θ + π))
  obtain ⟨ρ, hρ, r1, r2⟩ := h1 θ
  obtain ⟨ρ', hρ', r1', r2'⟩ := h1 (θ + π)
  rw [Real.cos_add_pi] at r1'
  rw [Real.sin_add_pi] at r2'
  have p := a1 ▸ h0 θ
  have p' := b1 ▸ h0 (θ + π)
  rw [a2] at r1
  rw [a3] at r2
  rw [b2] at r1'
  rw [b3] at r2'
  simp only [φ] at hθ
  generalize (q θ).re = a at *
  generalize (q θ).imI = b at *
  generalize (q θ).imJ = c at *
  generalize (q θ).imK = d at *
  generalize (q (θ + π)).re = a' at *
  generalize (q (θ + π)).imI = b' at *
  generalize (q (θ + π)).imJ = c' at *
  generalize (q (θ + π)).imK = d' at *
  have hn : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg c, sq_nonneg d]
  have hn' : 0 < a' ^ 2 + b' ^ 2 := by nlinarith [sq_nonneg c', sq_nonneg d']
  obtain ⟨l, rfl, rfl⟩ : ∃ l, a' = l * a ∧ b' = l * b := by
    refine ⟨(a * a' + b * b') / (a ^ 2 + b ^ 2), ?_, ?_⟩
    · field_simp
      linear_combination -b * hθ
    · field_simp
      linear_combination a * hθ
  have k : 0 < ρ * (Real.cos θ * (a ^ 2 - b ^ 2) + Real.sin θ * (2 * a * b)) := by
    have : ρ * (Real.cos θ * (a ^ 2 - b ^ 2) + Real.sin θ * (2 * a * b)) =
        (a ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2 - (c ^ 2 + d ^ 2)) + 2 * (a * c + b * d) ^ 2 := by
      linear_combination -(a ^ 2 - b ^ 2) * r1 - (2 * a * b) * r2
    rw [this]
    positivity
  have k' : 0 < -(ρ' * l ^ 2 * (Real.cos θ * (a ^ 2 - b ^ 2) + Real.sin θ * (2 * a * b))) := by
    have : -(ρ' * l ^ 2 * (Real.cos θ * (a ^ 2 - b ^ 2) + Real.sin θ * (2 * a * b))) =
        ((l * a) ^ 2 + (l * b) ^ 2) * ((l * a) ^ 2 + (l * b) ^ 2 - (c' ^ 2 + d' ^ 2)) +
          2 * (l * a * c' + l * b * d') ^ 2 := by
      linear_combination -(l ^ 2 * (a ^ 2 - b ^ 2)) * r1' - (2 * l ^ 2 * a * b) * r2'
    rw [this]
    positivity
  have := mul_nonneg (mul_nonneg hρ'.le (sq_nonneg l)) ((mul_pos_iff_of_pos_left hρ).1 k).le
  linarith

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : F → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} {x : F}

/-- **The function onto the plane.**  Let a combination of two functions be zero at a point, and its
derivative onto modulo the second value there. -/
theorem exists_hasStrictFDerivAt_planePart (hs : ContDiffAt ℝ ∞ s x) (h2 : (s x).2 ≠ 0) {t : ℝ}
    (h0 : (s x).1 + t • (s x).2 = 0) (h : ∀ v, ∃ h, ∃ c : ℝ,
      (fderiv ℝ s x h).1 + t • (fderiv ℝ s x h).2 + c • (s x).2 = v) :
    ∃ (T : End3) (G : F →L[ℝ] ℂ), IsRotation T ∧ (∀ᶠ y in 𝓝 x, 0 < star T (s y).2 0) ∧
      HasStrictFDerivAt (fun y => planePart T (normalPart (s y))) G x ∧ G.range = ⊤ := by
  obtain ⟨T, hT, hTx⟩ := exists_isRotation_eq (norm_smul_inv_norm (𝕜 := ℝ) h2)
  have hv : (s x).2 = ‖(s x).2‖ • T (EuclideanSpace.single 0 1) := by
    rw [hTx]
    exact (smul_inv_smul₀ (norm_ne_zero_iff.2 h2) _).symm
  have hs' := hs.hasStrictFDerivAt (by simp)
  have hℓ : ContDiffAt ℝ ∞ (fun y => inner ℝ (s y).2 (s y).1 / ‖(s y).2‖ ^ 2) x :=
    (hs.snd.inner ℝ hs.fst).div (hs.snd.norm_sq ℝ) (by simpa using h2)
  have hℓx : inner ℝ (s x).2 (s x).1 / ‖(s x).2‖ ^ 2 = -t := by
    rw [eq_neg_of_add_eq_zero_left h0, inner_neg_right, inner_smul_right,
      real_inner_self_eq_norm_sq, neg_div, mul_div_cancel_right₀ _ (by simpa using h2)]
  have h3 := ((planePart T).hasStrictFDerivAt.comp x hs'.fst).sub ((hℓ.hasStrictFDerivAt
    (by simp)).smul ((planePart T).hasStrictFDerivAt.comp x hs'.snd))
  refine ⟨T, _, hT, ?_, h3.congr_of_eventuallyEq ?_, ?_⟩
  · refine (((EuclideanSpace.proj 0 ∘L star T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
      |>.continuousAt.comp hs.continuousAt.snd)).eventually (lt_mem_nhds ?_)
    show 0 < star T (s x).2 0
    rw [hv, ← map_smul, show star T (T _) = (star T * T) _ from rfl, hT.1]
    simpa using h2
  · filter_upwards with y
    simp [normalPart]
  · refine LinearMap.range_eq_top.2 fun z => ?_
    obtain ⟨v, rfl⟩ := planePart_surjective hT z
    obtain ⟨y, c, rfl⟩ := h v
    have h4 : planePart T (s x).2 = 0 := hv ▸ planePart_smul_axis hT _
    refine ⟨y, ?_⟩
    simp [h4, hℓx]

/-- **The points at which two functions are dependent** are, near such a point, the level set of a
function to the plane whose derivative is onto, if the functions are generic. -/
theorem exists_submersion (hs : ContDiffAt ℝ ∞ s x) (h : IsGenericPair (s x) (fderiv ℝ s x))
    (hx : ¬ LinearIndependent ℝ ![(s x).1, (s x).2]) :
    ∃ (f : F → ℂ) (f' : F →L[ℝ] ℂ), HasStrictFDerivAt f f' x ∧ f'.range = ⊤ ∧
      ∀ᶠ y in 𝓝 x, ¬ LinearIndependent ℝ ![(s y).1, (s y).2] ↔ f y = f x := by
  by_cases h2 : (s x).2 = 0
  · have h1 : (s x).1 ≠ 0 := fun h1 => h.ne_zero (Prod.ext h1 h2)
    have hs' := (hs.differentiableAt (by simp)).hasFDerivAt
    obtain ⟨T, G, hT, hpos, hG, hGr⟩ := exists_hasStrictFDerivAt_planePart
      (s := fun y => ((s y).2, (s y).1)) (hs.snd.prodMk hs.fst) h1 (t := 0) (by simp [h2])
      fun v => by
        obtain ⟨y, hy⟩ := h.exists_snd h2 v
        exact ⟨y, 0, by simp [(hs'.snd.prodMk hs'.fst).fderiv, hy]⟩
    refine ⟨_, G, hG, hGr, ?_⟩
    have hx' := hpos.self_of_nhds
    rw [LinearIndependent.pair_symm_iff,
      linearIndependent_iff_planePart hT (p := ((s x).2, (s x).1)) hx', not_not] at hx
    filter_upwards [hpos] with y hy
    rw [LinearIndependent.pair_symm_iff,
      linearIndependent_iff_planePart hT (p := ((s y).2, (s y).1)) hy, not_not, hx]
  · obtain ⟨t, ht⟩ := exists_add_smul_eq_zero h2 hx
    obtain ⟨T, G, hT, hpos, hG, hGr⟩ :=
      exists_hasStrictFDerivAt_planePart hs h2 ht (h.exists_fst t ht)
    refine ⟨_, G, hG, hGr, ?_⟩
    have hx' := hpos.self_of_nhds
    rw [linearIndependent_iff_planePart hT hx', not_not] at hx
    filter_upwards [hpos] with y hy
    rw [linearIndependent_iff_planePart hT hy, not_not, hx]

/-- The frame of two vectors, applied to the first two axes. -/
theorem pairFrame_axes (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    pairFrame p (EuclideanSpace.single 0 1) = ‖p.2‖⁻¹ • p.2 ∧
      pairFrame p (EuclideanSpace.single 1 1) = ‖normalPart p‖⁻¹ • normalPart p := by
  constructor <;> simp [pairFrame, columns_apply]

/-- **The full turn.**  Around a point at which two functions become dependent in a generic way,
their frame does not come from unit quaternions. -/
theorem not_forall_liftsRotation_pairFrame [CompleteSpace F] (hs : ContDiffAt ℝ ∞ s x)
    (h : IsGenericPair (s x) (fderiv ℝ s x)) (h2 : (s x).2 ≠ 0)
    (hx : ¬ LinearIndependent ℝ ![(s x).1, (s x).2]) {N : Set F} (hN : N ∈ 𝓝 x) {g : F → ℍ[ℝ]}
    (hg : ContinuousOn g {y ∈ N | LinearIndependent ℝ ![(s y).1, (s y).2]}) :
    ¬ ∀ y ∈ N, LinearIndependent ℝ ![(s y).1, (s y).2] →
      LiftsRotation (g y) (pairFrame (s y)) := fun hgl => by
  obtain ⟨t, ht⟩ := exists_add_smul_eq_zero h2 hx
  obtain ⟨T, G, hT, hpos, hG, hGr⟩ :=
    exists_hasStrictFDerivAt_planePart hs h2 ht (h.exists_fst t ht)
  rw [linearIndependent_iff_planePart hT hpos.self_of_nhds, not_not] at hx
  -- a disk across the zeros
  let Φ := hG.implicitToOpenPartialHomeomorph _ _ hGr
  have hΦx : Φ x = 0 := by
    rw [hG.implicitToOpenPartialHomeomorph_self hGr, hx]
    rfl
  have hxΦ : x ∈ Φ.source := hG.mem_implicitToOpenPartialHomeomorph_source hGr
  have h0Φ : (0 : ℂ × G.ker) ∈ Φ.target := hΦx ▸ Φ.map_source hxΦ
  have hc : ContinuousAt (fun z : ℂ => Φ.symm (z, 0)) 0 :=
    ContinuousAt.comp (g := Φ.symm) (Φ.continuousAt_symm h0Φ) (by fun_prop)
  have hc0 : Φ.symm ((0 : ℂ), 0) = x := (congrArg Φ.symm hΦx.symm).trans (Φ.left_inv hxΦ)
  have h1 : ∀ᶠ z : ℂ in 𝓝 0, (z, (0 : G.ker)) ∈ Φ.target :=
    (Continuous.prodMk_left (0 : G.ker)).continuousAt.preimage_mem_nhds
      (Φ.open_target.mem_nhds h0Φ)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (h1.and (hc.eventually (hc0.symm ▸ inter_mem hN hpos)))
  let c : ℝ → F := fun θ => Φ.symm (circleMap 0 r θ, 0)
  have hcb : ∀ θ, circleMap 0 r θ ∈ Metric.closedBall (0 : ℂ) r := circleMap_mem_closedBall 0 hr.le
  have hcG : ∀ θ, planePart T (normalPart (s (c θ))) = circleMap 0 r θ := fun θ =>
    (hG.implicitToOpenPartialHomeomorph_fst hGr _).symm.trans
      (congrArg Prod.fst (Φ.right_inv (hball (hcb θ)).1))
  have hci : ∀ θ, LinearIndependent ℝ ![(s (c θ)).1, (s (c θ)).2] := fun θ => by
    rw [linearIndependent_iff_planePart hT (hball (hcb θ)).2.2, hcG]
    exact circleMap_ne_center hr.ne'
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun θ =>
    ContinuousAt.comp (g := Φ.symm) (Φ.continuousAt_symm (hball (hcb θ)).1)
      (by unfold circleMap; fun_prop)
  obtain ⟨k, hk⟩ := exists_lifts hT
  refine false_of_turn (q := fun θ => star k * g (c θ))
    (R := fun θ => star T * pairFrame (s (c θ))) ?_ ?_ ?_ ?_ ?_
  · exact continuous_const.mul (hg.comp_continuous hcc fun θ => ⟨(hball (hcb θ)).2.1, hci θ⟩)
  · intro θ
    simp only [c, periodic_circleMap 0 r θ]
  · exact fun θ => lifts_mul (lifts_star hk).1 (hgl _ (hball (hcb θ)).2.1 (hci θ))
  · intro θ
    have h3 : 0 < star T (s (c θ)).2 0 := (hball (hcb θ)).2.2
    show 0 < star T (pairFrame (s (c θ)) _) 0
    rw [(pairFrame_axes _).1, map_smul]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 fun h => by simp [h] at h3)) h3
  · intro θ
    have h3 := linearIndependent_iff_normalPart.1 (hci θ)
    have h4 := hcG θ
    rw [circleMap_zero, planePart_apply, Complex.ext_iff, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h4
    refine ⟨‖normalPart (s (c θ))‖⁻¹ * r, mul_pos (inv_pos.2 (norm_pos_iff.2 h3.2)) hr, ?_, ?_⟩
    · show star T (pairFrame (s (c θ)) _) 1 = _
      rw [(pairFrame_axes _).2, map_smul, mul_assoc, ← h4.1]
      rfl
    · show star T (pairFrame (s (c θ)) _) 2 = _
      rw [(pairFrame_axes _).2, map_smul, mul_assoc, ← h4.2]
      rfl

/-- Near a generic zero of the second function there are points which are not zeros, and at which
the functions are dependent. -/
theorem exists_mem_ne_zero [CompleteSpace F] (hs : ContDiffAt ℝ ∞ s x)
    (h : IsGenericPair (s x) (fderiv ℝ s x)) (h2 : (s x).2 = 0) {N : Set F} (hN : N ∈ 𝓝 x) :
    ∃ y ∈ N, (s y).2 ≠ 0 ∧ ¬ LinearIndependent ℝ ![(s y).1, (s y).2] := by
  have h1 : (s x).1 ≠ 0 := fun h1 => h.ne_zero (Prod.ext h1 h2)
  have hs' : HasStrictFDerivAt (fun q : F × ℝ => s q.1) _ (x, 0) :=
    HasStrictFDerivAt.comp (g := s) (x, (0 : ℝ)) (hs.hasStrictFDerivAt (by simp))
      hasStrictFDerivAt_fst
  have hf := (hs'.snd.sub (hasStrictFDerivAt_snd.smul hs'.fst)).prodMk
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (x, (0 : ℝ))))
  let f : F × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun q => ((s q.1).2 - q.2 • (s q.1).1, q.2)
  have hm : map f (𝓝 (x, 0)) = 𝓝 0 := by
    refine (hf.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v => ?_)).trans
      (congrArg 𝓝 (Prod.ext (by simp [h2]) rfl))
    obtain ⟨y, hy⟩ := h.exists_snd h2 (v.1 + v.2 • (s x).1)
    exact ⟨(y, v.2), Prod.ext (by simp [hy]) rfl⟩
  have hN' : N ∩ {y | (s y).1 ≠ 0} ∈ 𝓝 x :=
    inter_mem hN (hs.continuousAt.fst.eventually_ne h1)
  have himg := hm ▸ image_mem_map (m := f) (prod_mem_nhds hN' (univ_mem (f := 𝓝 (0 : ℝ))))
  have hev : ∀ᶠ τ : ℝ in 𝓝[≠] 0, ((0 : EuclideanSpace ℝ (Fin 3)), τ) ∈ _ :=
    mem_nhdsWithin_of_mem_nhds ((Continuous.prodMk_right _).continuousAt.preimage_mem_nhds himg)
  obtain ⟨τ, ⟨⟨y, τ'⟩, ⟨hy, -⟩, e⟩, hτ⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨e, rfl⟩ := Prod.ext_iff.1 e
  have e' : (s y).2 = τ' • (s y).1 := sub_eq_zero.1 e
  refine ⟨y, hy.1, e' ▸ smul_ne_zero hτ hy.2, fun hl => ?_⟩
  have := (LinearIndependent.pair_iff.1 hl τ' (-1) (by rw [e', neg_one_smul, add_neg_cancel])).2
  norm_num at this

end GaugeAnalysis.Marking

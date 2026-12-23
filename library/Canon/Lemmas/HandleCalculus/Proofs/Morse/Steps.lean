/-
Morse functions made of steps across the levels of cuts.
-/
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.PseudoGradient
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Morse functions from cuts

A cut of a field, moved along the flow and composed with a monotone step supported in a thin band
about zero, is a function which never falls along the field, is constant near every zero and
rises at the moved level.  So a function which is Morse at the zeros and rises near them becomes,
after enough of these steps are added, a Morse function with the field as a pseudo-gradient, as
soon as the orbit of every other point at which it does not rise crosses the level of one of
finitely many cuts.

## Main results

* `HandleCalculus.exists_cutStep`: the step of a cut moved by a time;
* `HandleCalculus.exists_isPseudoGradient_of_cuts`: the Morse function.
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}

/-- The smooth transition rises at the middle. -/
private theorem deriv_smoothTransition_half_pos : 0 < deriv Real.smoothTransition (1 / 2) := by
  have hg : ∀ y : ℝ, HasDerivAt expNegInvGlue (y⁻¹ ^ 2 * expNegInvGlue y) y := fun y => by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
  have h2 : HasDerivAt (fun y : ℝ => expNegInvGlue (1 - y))
      ((1 / 2 : ℝ)⁻¹ ^ 2 * expNegInvGlue (1 / 2) * -1) (1 / 2) := by
    have := (hg (1 - 1 / 2)).comp (1 / 2) ((hasDerivAt_id _).const_sub 1)
    norm_num [Function.comp_def] at this ⊢
    exact this
  have hd : HasDerivAt Real.smoothTransition _ (1 / 2) :=
    (hg (1 / 2)).div ((hg (1 / 2)).add h2) (Real.smoothTransition.pos_denom _).ne'
  rw [hd.deriv]
  have hp := expNegInvGlue.pos_of_pos (x := (1 / 2 : ℝ)) (by norm_num)
  norm_num
  positivity

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 n) ∞ M] in
/-- Adding a constant keeps non-degenerate critical points. -/
private theorem nondegenerateCriticalPoint_add_const {f : M → ℝ} {p : M}
    (h : IsNondegenerateCriticalPoint (𝓡 n) f p) (c : ℝ) :
    IsNondegenerateCriticalPoint (𝓡 n) (fun y => f y + c) p := by
  obtain ⟨h₁, h₂, ⟨h₃, h₃'⟩, h₄⟩ := h
  have hd : HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => f y + c) p (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
    have := h₃.hasMFDerivAt.add (hasMFDerivAt_const (I := 𝓡 n) c p)
    exact this.congr_mfderiv (by rw [h₃']; exact add_zero _)
  have hH : chartHessian (𝓡 n) (fun y => f y + c) p = chartHessian (𝓡 n) f p := by
    rw [chartHessian, chartHessian]
    exact congrArg (fun F => fderiv ℝ F (extChartAt (𝓡 n) p p))
      (funext fun z => fderiv_add_const c)
  exact ⟨h₁, h₂.add contMDiffAt_const, ⟨hd.mdifferentiableAt, hd.mfderiv⟩, hH ▸ h₄⟩

/-- A step of a cut: it never falls along the field, it is constant near every zero, and it rises
where the orbit is at the level of the cut after the time `a`. -/
theorem exists_cutStep
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hφ : IsFlowOf φ X) {h : M → ℝ} (hh : IsFlowCut X h) (a : ℝ) :
    ∃ s : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ s ∧
      (∀ x, 0 ≤ differential (𝓡 n) 𝓘(ℝ, ℝ) s x (X x)) ∧
      (∀ p, X p = 0 → s =ᶠ[𝓝 p] fun _ => s p) ∧
      ∀ x, h (φ a x) = 0 → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) s x (X x) := by
  -- the cut rises along the field throughout a band about its level
  obtain ⟨e, he, hband⟩ : ∃ e > (0 : ℝ), ∀ x,
      |h x| ≤ e → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) h x (X x) := by
    have hc : IsCompact {x | differential (𝓡 n) 𝓘(ℝ, ℝ) h x (X x) ≤ 0} :=
      (isClosed_le (continuous_differential_apply hX hh.contMDiff) continuous_const).isCompact
    rcases eq_empty_or_nonempty {x | differential (𝓡 n) 𝓘(ℝ, ℝ) h x (X x) ≤ 0} with h0 | hne
    · exact ⟨1, one_pos, fun x _ => not_le.1 fun hle => by
        simpa [h0] using (show x ∈ {x | differential (𝓡 n) 𝓘(ℝ, ℝ) h x (X x) ≤ 0} from hle)⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hc.exists_isMinOn hne hh.contMDiff.continuous.abs.continuousOn
    have h0 : 0 < |h x₀| := abs_pos.2 fun h0 => (hh.pos x₀ h0).not_ge hx₀
    refine ⟨|h x₀| / 2, half_pos h0, fun x hx => not_le.1 fun hle => ?_⟩
    have h1 : |h x₀| ≤ |h x| := isMinOn_iff.1 hmin x hle
    linarith
  set σ : ℝ → ℝ := fun u => Real.smoothTransition (u / (2 * e) + 1 / 2)
  have hσ : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.div_const _).add contDiff_const)
  have hmono : Monotone σ := fun u v huv =>
    Real.smoothTransition.monotone (by gcongr)
  have hσ0 : ∀ u, e ≤ u → σ u = 1 := fun u hu => Real.smoothTransition.one_of_one_le <| by
    have : 1 / 2 ≤ u / (2 * e) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hσ1 : ∀ u, u ≤ -e → σ u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos <| by
    have : u / (2 * e) ≤ -(1 / 2) := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hσd : 0 < deriv σ 0 := by
    have h1 : HasDerivAt (fun u : ℝ => u / (2 * e) + 1 / 2) (1 / (2 * e)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const _).add_const _
    have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (1 / 2)) (1 / 2) :=
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt
    have h3 : HasDerivAt σ (deriv Real.smoothTransition (1 / 2) * (1 / (2 * e))) 0 :=
      h2.comp_of_eq (0 : ℝ) h1 (by simp)
    rw [h3.deriv]
    exact mul_pos deriv_smoothTransition_half_pos (by positivity)
  have hH : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => h (φ a x) :=
    hh.contMDiff.comp (hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  have hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => σ (h (φ a x)) := hσ.contMDiff.comp hH
  have hrate : ∀ x, differential (𝓡 n) 𝓘(ℝ, ℝ) (fun y => σ (h (φ a y))) x (X x) =
      deriv σ (h (φ a x)) *
        differential (𝓡 n) 𝓘(ℝ, ℝ) h (φ a x) (X (φ a x)) := fun x => by
    refine hφ.differential_eq_of_hasDerivAt hs ?_
    have e0 : (fun t => h (φ a (φ t x))) = fun t => h (φ t (φ a x)) := funext fun t => by
      rw [← hφ.map_add, add_comm, hφ.map_add]
    have h1 := hφ.hasDerivAt_comp (hh.contMDiff.mdifferentiable (by simp)) (φ a x) 0
    rw [hφ.map_zero, ← e0] at h1
    have h2 : HasDerivAt σ (deriv σ (h (φ a x))) (h (φ a (φ 0 x))) := by
      rw [hφ.map_zero]
      exact ((hσ.differentiable (by simp)) _).hasDerivAt
    exact h2.comp 0 h1
  refine ⟨fun x => σ (h (φ a x)), hs, fun x => ?_, fun p hp => ?_, fun x hx => ?_⟩
  · rw [hrate]
    by_cases hb : |h (φ a x)| ≤ e
    · exact mul_nonneg (hmono.deriv_nonneg) (hband _ hb).le
    · refine le_of_eq (Eq.symm (mul_eq_zero_of_left ?_ _))
      rcases lt_or_ge (h (φ a x)) 0 with hneg | hnn
      · rw [abs_of_neg hneg, not_le] at hb
        refine ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
        filter_upwards [eventually_lt_nhds (show h (φ a x) < -e by linarith)] with u hu
        exact hσ1 u hu.le
      · rw [abs_of_nonneg hnn, not_le] at hb
        refine ((hasDerivAt_const _ (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
        filter_upwards [eventually_gt_nhds hb] with u hu
        exact hσ0 u hu.le
  · have hfix : φ a p = p := hφ.eq_self_of_field_eq_zero hX hp a
    have hout : e < |h p| := not_le.1 fun hle => by
      have := hband p hle
      rw [hp, map_zero] at this
      exact lt_irrefl _ this
    rw [← hfix] at hout
    show ∀ᶠ y in 𝓝 p, σ (h (φ a y)) = σ (h (φ a p))
    rcases lt_or_ge (h (φ a p)) 0 with hneg | hnn
    · rw [abs_of_neg hneg] at hout
      filter_upwards [hH.continuous.continuousAt.eventually_lt continuousAt_const
        (show h (φ a p) < -e by linarith)] with y hy
      rw [hσ1 _ hy.le, hσ1 _ (by linarith)]
    · rw [abs_of_nonneg hnn] at hout
      filter_upwards [continuousAt_const.eventually_lt hH.continuous.continuousAt hout] with y hy
      rw [hσ0 _ hy.le, hσ0 _ hout.le]
  · rw [hrate, hx]
    exact mul_pos hσd (hh.pos _ hx)

/-- A function which is Morse at the zeros of a field and rises near them gives, with steps
across the levels of cuts, a Morse function with the field as a pseudo-gradient, if the orbits of
all other points where it does not rise cross these levels. -/
theorem exists_isPseudoGradient_of_cuts
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hφ : IsFlowOf φ X) {ι : Type*} {h : ι → M → ℝ} (hh : ∀ l, IsFlowCut X (h l))
    {f₀ : M → ℝ} (hf₀ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f₀)
    (hzero : ∀ p, X p = 0 → IsNondegenerateCriticalPoint (𝓡 n) f₀ p ∧
      ∀ᶠ x in 𝓝[≠] p, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f₀ x (X x))
    (hcross : ∀ x, X x ≠ 0 → differential (𝓡 n) 𝓘(ℝ, ℝ) f₀ x (X x) ≤ 0 →
      ∃ l t, h l (φ t x) = 0) :
    ∃ f : M → ℝ, IsMorseFunction (𝓡 n) f ∧ IsPseudoGradient f X := by
  set D : M → ℝ := fun x => differential (𝓡 n) 𝓘(ℝ, ℝ) f₀ x (X x) with hD
  have hDc : Continuous D := continuous_differential_apply hX hf₀
  -- the points at which the function must be raised form a compact set
  set K : Set M := {x | X x ≠ 0 ∧ D x ≤ 0} with hKdef
  have hK : IsCompact K := by
    refine IsClosed.isCompact (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_))
    rcases eq_or_ne (X x) 0 with h0 | h0
    · filter_upwards [eventually_nhdsWithin_iff.1 (hzero x h0).2] with y hy
      rintro ⟨hy0, hy1⟩
      exact (hy fun hyx => hy0 (hyx ▸ h0)).not_ge hy1
    · have hpos : 0 < D x := not_le.1 fun hle => hx ⟨h0, hle⟩
      filter_upwards [continuousAt_const.eventually_lt hDc.continuousAt hpos] with y hy
      exact fun hyK => hy.not_ge hyK.2
  -- one step for every crossing, and finitely many of them suffice
  have hstep : ∀ x : K, ∃ s : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ s ∧
      (∀ y, 0 ≤ differential (𝓡 n) 𝓘(ℝ, ℝ) s y (X y)) ∧
      (∀ p, X p = 0 → s =ᶠ[𝓝 p] fun _ => s p) ∧
      0 < differential (𝓡 n) 𝓘(ℝ, ℝ) s x (X x) := fun x => by
    obtain ⟨l, t, hlt⟩ := hcross x x.2.1 x.2.2
    obtain ⟨s, hs, hs0, hsz, hsp⟩ := exists_cutStep hX hφ (hh l) t
    exact ⟨s, hs, hs0, hsz, hsp x hlt⟩
  choose s hs hs0 hsz hsp using hstep
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover
    (fun x : K => {y | 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (s x) y (X y)})
    (fun x => isOpen_lt continuous_const (continuous_differential_apply hX (hs x)))
    fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hsp ⟨y, hy⟩⟩
  set G : M → ℝ := fun y => ∑ x ∈ T, s x y with hGdef
  have hG : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ G := contMDiff_finsetSum fun x _ => hs x
  have hGd : ∀ y, differential (𝓡 n) 𝓘(ℝ, ℝ) G y (X y) =
      ∑ x ∈ T, differential (𝓡 n) 𝓘(ℝ, ℝ) (s x) y (X y) := fun y => by
    refine hφ.differential_eq_of_hasDerivAt hG ?_
    have := HasDerivAt.fun_sum (u := T) fun x _ =>
      hφ.hasDerivAt_comp ((hs x).mdifferentiable (by simp)) y 0
    rwa [hφ.map_zero] at this
  have hG0 : ∀ y, 0 ≤ differential (𝓡 n) 𝓘(ℝ, ℝ) G y (X y) := fun y =>
    hGd y ▸ Finset.sum_nonneg fun x _ => hs0 x y
  have hGpos : ∀ y ∈ K, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) G y (X y) := fun y hy => by
    obtain ⟨x, hx⟩ := mem_iUnion.1 (hT hy)
    obtain ⟨hxT, hxy⟩ := mem_iUnion.1 hx
    exact hGd y ▸ Finset.sum_pos' (fun z _ => hs0 z y) ⟨x, hxT, hxy⟩
  -- a multiple of the steps outweighs the fall of the function
  obtain ⟨A, hA, hAK⟩ : ∃ A : ℝ, 0 ≤ A ∧
      ∀ y ∈ K, 0 < D y + A * differential (𝓡 n) 𝓘(ℝ, ℝ) G y (X y) := by
    rcases eq_empty_or_nonempty K with hK0 | hne
    · exact ⟨0, le_rfl, fun y hy => by simp [hK0] at hy⟩
    obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne hDc.continuousOn
    obtain ⟨y₁, hy₁, hmin'⟩ :=
      hK.exists_isMinOn hne (continuous_differential_apply hX hG).continuousOn
    have hm := hGpos y₁ hy₁
    refine ⟨(1 - D y₀) / differential (𝓡 n) 𝓘(ℝ, ℝ) G y₁ (X y₁),
      div_nonneg (sub_nonneg.2 (hy₀.2.trans zero_le_one)) hm.le, fun y hy => ?_⟩
    have h0 : D y₀ ≤ D y := isMinOn_iff.1 hmin y hy
    have h1 := isMinOn_iff.1 hmin' y hy
    have hd : (0 : ℝ) ≤ (1 - D y₀) / differential (𝓡 n) 𝓘(ℝ, ℝ) G y₁ (X y₁) :=
      div_nonneg (sub_nonneg.2 (hy₀.2.trans zero_le_one)) hm.le
    have h2 := mul_le_mul_of_nonneg_left h1 hd
    rw [div_mul_cancel₀ _ hm.ne'] at h2
    linarith
  set f : M → ℝ := fun y => f₀ y + A * G y with hf
  have hfs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f := hf₀.add (contMDiff_const.mul hG)
  have hfd : ∀ y, differential (𝓡 n) 𝓘(ℝ, ℝ) f y (X y) =
      D y + A * differential (𝓡 n) 𝓘(ℝ, ℝ) G y (X y) := fun y => by
    refine hφ.differential_eq_of_hasDerivAt hfs ?_
    have h1 := hφ.hasDerivAt_comp (hf₀.mdifferentiable (by simp)) y 0
    have h2 := (hφ.hasDerivAt_comp (hG.mdifferentiable (by simp)) y 0).const_mul A
    simpa [hf, hD, hφ.map_zero] using h1.fun_add h2
  have hpos : ∀ y, X y ≠ 0 → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f y (X y) := fun y hy => by
    rw [hfd]
    by_cases hyK : D y ≤ 0
    · exact hAK y ⟨hy, hyK⟩
    · exact add_pos_of_pos_of_nonneg (not_le.1 hyK) (mul_nonneg hA (hG0 y))
  have hcz : ∀ y, IsCriticalPoint (𝓡 n) f y → X y = 0 := fun y hy => by
    by_contra h0
    refine (hpos y h0).ne' ?_
    show mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f y (X y) = 0
    rw [hy.2]
    rfl
  have hloc : ∀ p, X p = 0 → IsNondegenerateCriticalPoint (𝓡 n) f p := fun p hp => by
    have hGp : ∀ᶠ y in 𝓝 p, G y = G p := by
      filter_upwards [(T.eventually_all).2 fun x _ => hsz x p hp] with y hy
      exact Finset.sum_congr rfl hy
    have e1 : f =ᶠ[𝓝 p] fun y => f₀ y + A * G p := hGp.mono fun y hy => by simp [hf, hy]
    exact (nondegenerateCriticalPoint_add_const (hzero p hp).1 (A * G p)).congr_of_eventuallyEq e1
  exact ⟨f, ⟨hfs, fun y hy => hloc y (hcz y hy)⟩, hX, hcz,
    fun y hy => hpos y fun h0 => hy (hloc y h0).2.2.1⟩

end HandleCalculus

end

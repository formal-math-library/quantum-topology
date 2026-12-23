/-
Isotopies between front faces of different heights.
-/
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Carry
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The height of the front face

The height of the front face of a relative 2-handlebody may be changed by an isotopy, the face may
be stretched across the picture at the same time, and isotopies of the front face compose.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsFaceIsotopy.exists_trans`: composition.
* `FurtherNotions.RelativeHandlebody.Handlebody.exists_isFaceIsotopy`: change of the height.
* `FurtherNotions.RelativeHandlebody.Handlebody.exists_isFaceIsotopy_stretch`: the same with prescribed
  factors.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A surjective function with positive derivative has a smooth inverse. -/
theorem exists_contDiff_inverse {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ∀ x, 0 < deriv f x)
    (hs : Surjective f) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ LeftInverse g f ∧ RightInverse g f := by
  have hi : Injective f := (strictMono_of_deriv_pos hd).injective
  obtain ⟨-, hg⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ hf.contDiffOn
    hi.injOn fun x _ => by
      have e : fderiv ℝ f x = (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (hd x).ne') :
          ℝ →L[ℝ] ℝ) := by
        ext
        simp
      rw [e]
      exact ContinuousLinearEquiv.bijective _
  rw [image_univ, hs.range_eq, contDiffOn_univ] at hg
  exact ⟨_, hg, fun x => hi (invFunOn_eq ⟨x, mem_univ x, rfl⟩), fun y => invFunOn_eq
    (by simpa using hs y)⟩

/-- A continuous function that is a translation near both ends of the line is surjective. -/
theorem surjective_of_ends {f : ℝ → ℝ} (hf : Continuous f) {a b c : ℝ} (h1 : ∀ z ≤ a, f z = z)
    (h2 : ∀ z, b ≤ z → f z = z + c) : Surjective f := by
  refine hf.surjective ?_ ?_
  · exact (Filter.tendsto_atTop_add_const_right _ c Filter.tendsto_id).congr'
      (Filter.eventually_atTop.2 ⟨b, fun z hz => (h2 z hz).symm⟩)
  · exact Filter.tendsto_id.congr' (Filter.eventually_atBot.2 ⟨a, fun z hz => (h1 z hz).symm⟩)

/-- There is an increasing function which is the identity near the floor and a translation near the
ceiling of the slab of height `h`, and carries this height to `h'`. -/
theorem exists_stretch {h h' : ℝ} (hh : 1 ≤ h) (hh' : 1 ≤ h') :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ z, 0 < deriv σ z) ∧ (∀ z ≤ 1 / 4, σ z = z) ∧
      ∀ z, h - 1 / 4 ≤ z → σ z = z + (h' - h) := by
  have key : ∀ {h h' : ℝ}, 1 ≤ h → h ≤ h' → ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ z, 0 < deriv σ z) ∧
      (∀ z ≤ 1 / 4, σ z = z) ∧ ∀ z, h - 1 / 4 ≤ z → σ z = z + (h' - h) := fun {h h'} hh hle => by
    have h0 : 0 < h - 1 / 2 := by linarith
    have hm : Monotone fun z => (h' - h) * Real.smoothTransition ((z - 1 / 4) / (h - 1 / 2)) :=
      fun x y hxy => mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (by linarith) h0.le)) (sub_nonneg.2 hle)
    have hc : ContDiff ℝ ∞ fun z =>
        (h' - h) * Real.smoothTransition ((z - 1 / 4) / (h - 1 / 2)) :=
      contDiff_const.mul (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const _))
    refine ⟨fun z => z + (h' - h) * Real.smoothTransition ((z - 1 / 4) / (h - 1 / 2)),
      contDiff_id.add hc, fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · rw [((hasDerivAt_id' z).fun_add (hc.differentiable (by simp) z).hasDerivAt).deriv]
      linarith [hm.deriv_nonneg (x := z)]
    · beta_reduce
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le),
        mul_zero, add_zero]
    · beta_reduce
      rw [Real.smoothTransition.one_of_one_le ((one_le_div h0).2 (by linarith)), mul_one]
  rcases le_total h h' with hle | hle
  · exact key hh hle
  obtain ⟨σ, h1, h2, h3, h4⟩ := key hh' hle
  obtain ⟨g, hg, hl, hr⟩ := exists_contDiff_inverse h1 h2 (surjective_of_ends h1.continuous h3 h4)
  refine ⟨g, hg, fun y => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hd := ((h1.differentiable (by simp) (g y)).hasDerivAt).comp y
      (hg.differentiable (by simp) y).hasDerivAt
    rw [show σ ∘ g = id from funext hr] at hd
    have e := hd.unique (hasDerivAt_id y)
    exact (pos_iff_pos_of_mul_pos (by rw [e]; exact one_pos)).1 (h2 (g y))
  · rw [← h3 z hz, hl, h3 z hz]
  · have e := h4 (z + (h' - h)) (by linarith)
    rw [show z + (h' - h) + (h - h') = z by ring] at e
    rw [← e, hl, e]

namespace Handlebody

variable {s t : ℕ} {h h' h'' : ℝ}

/-- The front face may be stretched in height and, at the same time, across the picture. -/
theorem exists_isFaceIsotopy_stretch (s t : ℕ) {σ m : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσd : ∀ z, 0 < deriv σ z) (hσ0 : ∀ z ≤ 1 / 4, σ z = z)
    (hσ1 : ∀ z, h - 1 / 4 ≤ z → σ z = z + (h' - h)) (hm : ContDiff ℝ ∞ m) (hm0 : ∀ z, 0 < m z)
    (hm1 : ∀ z, z ≤ 1 / 4 ∨ h - 1 / 4 ≤ z → m z = 1) :
    ∃ F, IsFaceIsotopy s t h h' F ∧ ∀ p, F 1 p = !₂[p 0, p 1 * m (p 2), σ (p 2)] := by
  have hτ : ContDiff ℝ ∞ fun q : ℝ × Space => Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hp : ∀ i, ContDiff ℝ ∞ fun p : Space => p i := contDiff_euclidean.1 contDiff_id
  have hq : ∀ i, ContDiff ℝ ∞ fun q : ℝ × Space => q.2 i := fun i => (hp i).comp contDiff_snd
  refine ⟨fun u p => !₂[p 0, p 1 * (1 + Real.smoothTransition u * (m (p 2) - 1)),
    p 2 + Real.smoothTransition u * (σ (p 2) - p 2)], ⟨?_, ?_, fun u => ?_, fun u p hp => ?_,
      fun u => Real.smoothTransition u * (h' - h), ?_, fun u p hp => ?_⟩, fun p => ?_⟩
  · refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact hq 0
    · exact (hq 1).mul (contDiff_const.add (hτ.mul ((hm.comp (hq 2)).sub contDiff_const)))
    · exact (hq 2).add (hτ.mul ((hσ.comp (hq 2)).sub (hq 2)))
  · ext p i
    fin_cases i <;> simp
  · set τ := Real.smoothTransition u
    have h0 : 0 ≤ τ := Real.smoothTransition.nonneg u
    have h1 : τ ≤ 1 := Real.smoothTransition.le_one u
    have hk : ContDiff ℝ ∞ fun z => z + τ * (σ z - z) :=
      contDiff_id.add (contDiff_const.mul (hσ.sub contDiff_id))
    have hw : ∀ z, 0 < 1 + τ * (m z - 1) := fun z => by
      rcases h0.eq_or_lt with h0 | h0
      · rw [← h0]
        norm_num
      · linarith [mul_pos h0 (hm0 z)]
    obtain ⟨g, hg, hl, hr⟩ := exists_contDiff_inverse hk (fun z => by
        have hd := (hasDerivAt_id' z).fun_add
          (((hσ.differentiable (by simp) z).hasDerivAt.fun_sub (hasDerivAt_id' z)).const_mul τ)
        rw [hd.deriv]
        rcases h0.eq_or_lt with h0 | h0
        · rw [← h0]
          norm_num
        · linarith [mul_pos h0 (hσd z)])
      (surjective_of_ends hk.continuous (a := 1 / 4) (b := h - 1 / 4) (c := τ * (h' - h))
        (fun z hz => by rw [hσ0 z hz, sub_self, mul_zero, add_zero])
        fun z hz => by rw [hσ1 z hz, add_sub_cancel_left])
    refine ⟨fun q => !₂[q 0, q 1 / (1 + τ * (m (g (q 2)) - 1)), g (q 2)], ?_, fun p => ?_,
      fun p => ?_⟩
    · refine contDiff_euclidean.2 fun i => ?_
      fin_cases i
      · exact hp 0
      · exact (hp 1).div (contDiff_const.add (contDiff_const.mul ((hm.comp (hg.comp (hp 2))).sub
          contDiff_const))) fun q => (hw _).ne'
      · exact hg.comp (hp 2)
    · have e := hl (p 2)
      beta_reduce at e
      ext i
      fin_cases i
      · rfl
      · simp [e, (hw _).ne']
      · exact e
    · have e := hr (p 2)
      beta_reduce at e
      ext i
      fin_cases i
      · rfl
      · simp [(hw _).ne']
      · exact e
  · have hp2 : p 2 ≤ 1 / 4 := by
      rcases hp with hp | ⟨φ, hφ, b, v, hv, rfl⟩
      · exact (show p 2 ≤ 0 from hp).trans (by norm_num)
      · linarith [abs_le.1 (abs_sub_le_of_mem_standardFeet hφ b hv)]
    ext i
    fin_cases i <;> simp [hσ0 _ hp2, hm1 _ (Or.inl hp2)]
  · simp
  · have hp2 : h - 1 / 4 ≤ p 2 := by
      rcases hp with hp | ⟨φ, hφ, b, v, hv, rfl⟩
      · linarith [show h ≤ p 2 from hp]
      · linarith [abs_le.1 (abs_sub_le_of_mem_standardFeet hφ b hv)]
    ext i
    fin_cases i <;> simp [hσ1 _ hp2, hm1 _ (Or.inr hp2)]
  · simp

/-- The height of the front face may be changed. -/
theorem exists_isFaceIsotopy (s t : ℕ) (hh : 1 ≤ h) (hh' : 1 ≤ h') :
    ∃ F, IsFaceIsotopy s t h h' F := by
  obtain ⟨σ, hσ, hσd, hσ0, hσ1⟩ := exists_stretch hh hh'
  obtain ⟨F, hF, -⟩ := exists_isFaceIsotopy_stretch s t hσ hσd hσ0 hσ1 (contDiff_const (c := 1))
    (fun _ => one_pos) fun _ _ => rfl
  exact ⟨F, hF⟩

/-- An isotopy of the front face ends with the translation to the new height, above the ceiling and
on the feet there. -/
theorem IsFaceIsotopy.apply_eq_raise {F : ℝ → Space → Space} (hF : IsFaceIsotopy s t h h' F)
    {p : Space} (hp : p ∈ {p : Space | h ≤ p 2} ∪ balls (standardFeet t h)) :
    F 1 p = raise (h' - h) p := by
  obtain ⟨c, hc, hcp⟩ := hF.ceiling
  rw [hcp 1 p hp, hc]

/-- The maps of an isotopy of the front face have invertible differentials. -/
theorem IsFaceIsotopy.bijective_fderiv {F : ℝ → Space → Space} (hF : IsFaceIsotopy s t h h' F)
    (u : ℝ) (p : Space) : Bijective (fderiv ℝ (F u) p) :=
  ⟨hF.injective_fderiv u p, LinearMap.surjective_of_injective (f := (fderiv ℝ (F u) p).toLinearMap)
    (hF.injective_fderiv u p)⟩

/-- Isotopies of the front face compose. -/
theorem IsFaceIsotopy.exists_trans {F G : ℝ → Space → Space} (hF : IsFaceIsotopy s t h h' F)
    (hG : IsFaceIsotopy s t h' h'' G) :
    ∃ H, IsFaceIsotopy s t h h'' H ∧ H 1 = G 1 ∘ F 1 := by
  have hτ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨c, hc, hcF⟩ := hF.ceiling
  obtain ⟨c', hc', hcG⟩ := hG.ceiling
  refine ⟨fun u => G (Real.smoothTransition (2 * u - 1)) ∘ F (Real.smoothTransition (2 * u)),
    ⟨?_, ?_, fun u => ?_, fun u p hp => ?_, fun u => if u ≤ 1 / 2 then
      c (Real.smoothTransition (2 * u)) else c' (Real.smoothTransition (2 * u - 1)) + (h' - h), ?_,
      fun u p hp => ?_⟩, ?_⟩
  · exact hG.contDiff.comp ((hτ.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk
      (hF.contDiff.comp ((hτ.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)))
  · simp [hF.zero, hG.zero, Real.smoothTransition.zero_of_nonpos]
  · obtain ⟨F', h1, h2, h3⟩ := hF.exists_inverse (Real.smoothTransition (2 * u))
    obtain ⟨G', h1', h2', h3'⟩ := hG.exists_inverse (Real.smoothTransition (2 * u - 1))
    exact ⟨F' ∘ G', h1.comp h1', h2'.comp h2, h3'.comp h3⟩
  · rw [comp_apply, hF.floor _ p hp, hG.floor _ p hp]
  · beta_reduce
    rw [if_neg (by norm_num), Real.smoothTransition.one_of_one_le (by norm_num), hc']
    ring
  · beta_reduce
    split_ifs with hu
    · rw [comp_apply, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * u - 1 ≤ 0), hG.zero,
        id, hcF _ p hp]
    · have hp' : raise (h' - h) p ∈ {p : Space | h' ≤ p 2} ∪ balls (standardFeet t h') := by
        rcases hp with hp | ⟨_, ⟨i, hi, rfl⟩, b, v, hv, rfl⟩
        · refine Or.inl (show h' ≤ raise (h' - h) p 2 from ?_)
          rw [raise_apply_two]
          linarith [show h ≤ p 2 from hp]
        · refine Or.inr ⟨_, ⟨i, hi, rfl⟩, b, v, hv, ?_⟩
          rw [congrFun (congrFun (raise_standardFoot (h' - h) i h) b) v, add_sub_cancel]
      rw [comp_apply, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * u),
        hF.apply_eq_raise hp, hcG _ _ hp', raise_raise, add_comm]
  · beta_reduce
    rw [Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num)]

end Handlebody

end FurtherNotions.RelativeHandlebody

end

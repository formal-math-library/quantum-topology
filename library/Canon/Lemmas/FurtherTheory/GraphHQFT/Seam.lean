/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.FurtherTheory.GraphHQFT.Strand

/-!
# A coupon at half the height of a cylinder

The cylinder over a surface with a marked point contains the ribbon graph with two arcs over this
point and a small coupon between them, at half the height.  Up to half their length the arcs are
those of the two halves of the cylinder.

## Main definitions

* `FurtherTheory.GraphHQFT.shorten`: the change of height along a shortened arc.
* `FurtherTheory.GraphHQFT.seam`: the graph with a coupon at half the height.
-/

open Set RibbonGraphB
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)

theorem exists_shorten : ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ t, 0 < deriv τ t) ∧
    (∀ t ≤ 1 / 2, τ t = t) ∧ ∀ t, 11 / 12 ≤ t → τ t = t - 1 / 6 := by
  have hd : ∀ c t : ℝ, deriv (fun t => t + c) t = 1 := fun c t => by simp
  obtain ⟨φ, hφ, hφ', h₀, h₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 1 / 2) (b := 3 / 4) (by norm_num) (f₀ := fun t => t + 0) (f₁ := fun t => t + 1 / 6)
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _) (by fun_prop) (by fun_prop)
    (fun t _ => by rw [hd]; exact one_pos) (fun t _ => by rw [hd]; exact one_pos)
    (fun t _ => by norm_num)
  have hs : Function.Surjective φ := fun s => by
    have hc := hφ.continuous
    have h₂ : φ (min s (1 / 2)) ≤ s := by
      rw [h₀ _ (min_le_right _ _), add_zero]
      exact min_le_left _ _
    have h₃ : s ≤ φ (max s (3 / 4)) := by
      rw [h₁ _ (le_max_right _ _)]
      linarith [le_max_left s (3 / 4)]
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc ((min_le_left s (1 / 2)).trans (le_max_left s _))
      hc.continuousOn ⟨h₂, h₃⟩
    exact ⟨t, ht⟩
  refine ⟨Function.invFun φ, contDiff_iff_contDiffAt.2 fun s =>
      MonotoneInterpolation.contDiffAt_invFun hφ hφ' (hs s),
    fun s => MonotoneInterpolation.deriv_invFun_pos hφ hφ' (hs s), fun t ht => ?_, fun t ht => ?_⟩
  · conv_lhs => rw [← add_zero t, ← h₀ t ht]
    exact MonotoneInterpolation.invFun_apply hφ' t
  · conv_lhs => rw [show t = (t - 1 / 6) + 1 / 6 by ring, ← h₁ (t - 1 / 6) (by linarith)]
    exact MonotoneInterpolation.invFun_apply hφ' _

/-- The height on an arc in terms of that on the arc shortened by a sixth at its upper end. -/
def shorten : ℝ → ℝ :=
  exists_shorten.choose

theorem contDiff_shorten : ContDiff ℝ ∞ shorten := exists_shorten.choose_spec.1

theorem deriv_shorten_pos (t : ℝ) : 0 < deriv shorten t := exists_shorten.choose_spec.2.1 t

theorem shorten_of_le {t : ℝ} (ht : t ≤ 1 / 2) : shorten t = t :=
  exists_shorten.choose_spec.2.2.1 t ht

theorem shorten_of_ge {t : ℝ} (ht : 11 / 12 ≤ t) : shorten t = t - 1 / 6 :=
  exists_shorten.choose_spec.2.2.2 t ht

theorem strictMono_shorten : StrictMono shorten :=
  strictMono_of_deriv_pos deriv_shorten_pos

theorem shorten_zero : shorten 0 = 0 :=
  shorten_of_le (by norm_num)

theorem shorten_one : shorten 1 = 5 / 6 :=
  (shorten_of_ge (by norm_num)).trans (by norm_num)

theorem shorten_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : shorten t ∈ Icc (0 : ℝ) (5 / 6) :=
  ⟨shorten_zero.symm.trans_le (strictMono_shorten.monotone ht.1),
    (strictMono_shorten.monotone ht.2).trans_eq shorten_one⟩

/-- The height of a point of the lower or upper arc. -/
def seamHeight (top : Bool) (t : ℝ) : ℝ :=
  if top then 1 - shorten (1 - t) / 2 else shorten t / 2

theorem contDiff_seamHeight (top : Bool) : ContDiff ℝ ∞ (seamHeight top) := by
  have := contDiff_shorten
  cases top with
  | false => exact contDiff_shorten.div_const 2
  | true => exact contDiff_const.sub ((contDiff_shorten.comp (by fun_prop)).div_const 2)

theorem deriv_seamHeight_pos (top : Bool) (t : ℝ) : 0 < deriv (seamHeight top) t := by
  have h : ∀ t, HasDerivAt shorten (deriv shorten t) t := fun t =>
    (contDiff_shorten.differentiable (by simp)).differentiableAt.hasDerivAt
  cases top with
  | false =>
    have h' : HasDerivAt (seamHeight false) _ t := (h t).div_const 2
    rw [h'.deriv]
    exact half_pos (deriv_shorten_pos t)
  | true =>
    have h' : HasDerivAt (seamHeight true) _ t :=
      (((h (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)).div_const 2).const_sub 1
    rw [h'.deriv]
    linarith [deriv_shorten_pos (1 - t)]

/-- The middle third of a box with changed heights. -/
def middleThird (τ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 3 + 1 / 3 * p.1, τ p.2.1, p.2.2)

theorem det_fderiv_middleThird {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (p : ℝ × ℝ × ℝ) :
    (fderiv ℝ (middleThird τ) p).det = 1 / 3 * deriv τ p.2.1 := by
  have h : HasFDerivAt (middleThird τ) (((1 / 3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((deriv τ p.2.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
    ((hasFDerivAt_fst.const_mul _).const_add _).prodMk
      (((hτ.differentiable (by simp)).differentiableAt.hasDerivAt.comp_hasFDerivAt p
        (hasFDerivAt_fst.comp p hasFDerivAt_snd)).prodMk
        (hasFDerivAt_snd.comp p hasFDerivAt_snd))
  rw [h.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix
    (Module.Basis.ofEquivFun spaceCoord), Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, spaceCoord]

theorem seamHeight_mem (top : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    seamHeight top t ∈ Icc (7 / 12 * level top) (5 / 12 + 7 / 12 * level top) := by
  cases top with
  | false =>
    obtain ⟨h₁, h₂⟩ := shorten_mem ht
    constructor <;> simp [seamHeight, level] <;> linarith
  | true =>
    obtain ⟨h₁, h₂⟩ := shorten_mem (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    constructor <;> simp [seamHeight, level] <;> linarith

theorem mapsTo_middleThird (top : Bool) : MapsTo (middleThird (seamHeight top)) box box := by
  rintro p ⟨⟨h₁, h₂⟩, h₃, h₄⟩
  obtain ⟨h₅, h₆⟩ := seamHeight_mem top h₃
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, h₄⟩ <;> cases top <;> simp [middleThird, level] at * <;> linarith

variable {W : HQFT.Cobordism.{0} 2} {f : ℝ × ℝ × ℝ → W.W}

/-- The box of the lower or upper arc. -/
theorem isThick_middleThird (hf : IsThick W univ f) (top : Bool) :
    IsThick W {top} (f ∘ middleThird (seamHeight top)) := by
  have hc := contDiff_seamHeight top
  refine hf.comp_of_det_pos (ContDiff.prodMk (by fun_prop) (ContDiff.prodMk
    (hc.comp (by fun_prop)) (by fun_prop))) ?_ (fun p => ?_) (mapsTo_middleThird top)
    (isOpen_univ.prod ((isOpen_Ioo (a := -1 / 4) (b := 5 / 4)).prod isOpen_univ))
    (fun p hp => ⟨trivial, ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩, trivial⟩) ?_
  · rintro ⟨s, t, z⟩ ⟨s', t', z'⟩ h
    simp only [middleThird, Prod.mk.injEq] at h
    have ht := (strictMono_of_deriv_pos (deriv_seamHeight_pos top)).injective h.2.1
    exact Prod.ext (by linarith [h.1]) (Prod.ext ht h.2.2)
  · rw [det_fderiv_middleThird hc]
    linarith [deriv_seamHeight_pos top p.2.1]
  · have h : ∀ t, 0 ≤ t → t < 5 / 4 → 0 ≤ shorten t ∧ shorten t < 13 / 12 ∧
        (shorten t = 0 ↔ t = 0) := fun t h₀ h₁ =>
      ⟨shorten_zero.symm.trans_le (strictMono_shorten.monotone h₀),
        (strictMono_shorten h₁).trans_eq ((shorten_of_ge (by norm_num)).trans (by norm_num)),
        (Eq.congr_right shorten_zero.symm).trans strictMono_shorten.injective.eq_iff⟩
    rintro p ⟨⟨-, ⟨h₁, h₂⟩, -⟩, h₃, h₄⟩
    cases top with
    | false =>
      obtain ⟨h₅, h₆, h₇⟩ := h p.2.1 (h₃ rfl) h₂
      refine ⟨⟨fun _ => ?_, fun _ => ?_⟩, ?_⟩ <;> simp [middleThird, seamHeight, level]
      · linarith
      · linarith
      · exact ⟨fun h => h.elim h₇.1 fun h => by linarith, fun h => .inl (h₇.2 h)⟩
    | true =>
      obtain ⟨h₅, h₆, h₇⟩ := h (1 - p.2.1) (by linarith [h₄ rfl]) (by linarith)
      refine ⟨⟨fun _ => ?_, fun _ => ?_⟩, ?_⟩ <;> simp [middleThird, seamHeight, level]
      · linarith
      · linarith
      · exact ⟨fun h => h.elim (fun h => by linarith) fun h => by linarith [h₇.1 h],
          fun h => .inr (h₇.2 (by linarith))⟩

/-- The graph with a coupon in the middle of a column and two arcs that run to it. -/
def seam (hf : IsThick W univ f) (h : ∀ e, f (1 / 2, level e, 0) ∉ boundaryPoints W) :
    RibbonGraph W where
  arcs := 2
  coupons := 1
  legs _ top := [(if top then 1 else 0, !top)]
  arc r := f ∘ middleThird (seamHeight (r = 1))
  coupon _ := f ∘ subBox 0 1 (5 / 12) (1 / 6)
  isThick_arc r := by
    convert isThick_middleThird hf (r = 1) using 1
    ext e
    fin_cases r <;> cases e <;> simp
  isThick_coupon _ := by
    refine hf.comp_subBox (by norm_num) ?_ isOpen_tall box_subset_tall ?_
    · rintro p ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, h₅⟩ <;> simp only [subBox] <;> linarith
    · rintro p ⟨hp, -⟩
      obtain ⟨hp₁, hp₂⟩ := abs_lt.1 (mem_ofPred.1 hp)
      simp only [within, subBox, level_false, level_true, mem_univ, true_and, true_imp_iff,
        mem_ofPred, Bool.exists_bool, mem_empty_iff_false, false_and, exists_false, iff_false,
        not_or]
      exact ⟨⟨by linarith, by linarith⟩, fun h => by linarith, fun h => by linarith⟩
  arc_eq_coupon c top i := by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    refine ⟨1 / 12, by norm_num, fun s _ z _ t ht => congrArg f ?_⟩
    obtain ⟨h₁, h₂⟩ := abs_lt.1 ht
    cases top
    · have := shorten_of_ge (t := 1 + t) (by linarith)
      simp [middleThird, seamHeight, joint, portPlace, subBox, level_false, level_true, this]
      constructor <;> ring
    · have := shorten_of_ge (t := 1 - t) (by linarith)
      simp [middleThird, seamHeight, joint, portPlace, subBox, level_false, level_true, this]
      constructor <;> ring
  coupon_disjoint c c' h := absurd (Subsingleton.elim c c') h
  arc_disjoint r r' h := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h'⟩
    have hpq := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
      (hf.injOn_box (mapsTo_middleThird _ hq) (mapsTo_middleThird _ hp) h')
    have h₁ := seamHeight_mem (r = 1) hp.2.1
    have h₂ := seamHeight_mem (r' = 1) hq.2.1
    fin_cases r <;> fin_cases r' <;> simp [middleThird, level_false, level_true] at h h₁ h₂ hpq <;>
      linarith
  arc_coupon r c p hp q hq h := by
    have hq' : subBox 0 1 (5 / 12) (1 / 6) q ∈ box := by
      obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := hq
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, h₅⟩ <;> simp only [subBox] <;> linarith
    have hpq := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
      (hf.injOn_box (mapsTo_middleThird _ hp) hq' h)
    have h₁ := (strictMono_of_deriv_pos (deriv_seamHeight_pos (r = 1))).injective
      (a₁ := p.2.1) (a₂ := level !(r = 1))
    refine ⟨!(r = 1), r = 1, ?_, h₁ ?_⟩
    · fin_cases r <;> simp
    · have h₂ := seamHeight_mem (r = 1) hp.2.1
      have h₃ := hq.2.1
      fin_cases r <;> simp [middleThird, subBox, seamHeight, level, shorten_one] at hpq h₂ h₃ ⊢ <;>
        linarith
  end_notMem r e he := by
    have he' : e = decide (r = 1) := by
      have h₁ := he 0 (r = 1)
      fin_cases r <;> simpa [Bool.eq_not] using h₁
    subst he'
    have h₁ := h (r = 1)
    fin_cases r <;>
      simp [middleThird, seamHeight, level_false, level_true, shorten_zero] at h₁ ⊢ <;>
      norm_num at h₁ ⊢ <;> exact h₁

end FurtherTheory.GraphHQFT

import Canon.Lemmas.HigherFusion.Ribbon.CurveProduct
import Canon.Lemmas.HigherFusion.Ribbon.EndsClass

/-!
# Composing families with straightened ends

A family that does not depend on the parameter and is, around the middle height, the vertical
lines over a configuration splits into two halves.  Scaled to the whole box these have classes,
and the class of the family is their composite: the lines are pushed to the middle line around
the middle height, and the box is cut there.

## Main results

* `HigherFusion.Ribbon.IsEndsClass.eq_comp`
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

variable {m n p : ℕ} {P₀ : PointConfig m} {P₁ : PointConfig n} {P₂ : PointConfig p}
  {M M₁ M₂ : Set (EuclideanThree × ℝ)} {v ν v₁ ν₁ v₂ ν₂ : EuclideanThree × ℝ → EuclideanThree}

/-- A tangent field of a scaled curve. -/
theorem IsTangentField.boxScale {S : Set EuclideanThree} {v : EuclideanThree → EuclideanThree}
    (hv : IsTangentField S v) {α γ : ℝ} (hα : α ≠ 0) (hγ : γ ≠ 0) :
    IsTangentField (Ribbon.boxScale α⁻¹ γ⁻¹ ⁻¹' S)
      fun x => Ribbon.boxScale α γ (v (Ribbon.boxScale α⁻¹ γ⁻¹ x)) := by
  set L := Ribbon.boxScale α⁻¹ γ⁻¹
  have hr : ∀ x, L (Ribbon.boxScale α γ x) = x := fun x => by
    simp only [L]
    rw [boxScale_boxScale, inv_mul_cancel₀ hα, inv_mul_cancel₀ hγ, boxScale_one_one]
  refine ⟨(Ribbon.boxScale α γ).continuous.comp_continuousOn
    (hv.1.comp L.continuous.continuousOn fun _ h => h), fun x hx => ?_⟩
  obtain ⟨hv0, k, F, hk, ⟨hFs, hsurj, U, hU, hxU, hMU⟩, hFv⟩ := hv.2 _ hx
  have hd : fderiv ℝ (fun y => F (L y)) x = (fderiv ℝ F (L x)).comp L :=
    ((hFs.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  refine ⟨fun h => hv0 (by rw [← hr (v _), show Ribbon.boxScale α γ (v (L x)) = 0 from h,
      map_zero]), k, fun y => F (L y), hk, ⟨hFs.comp L.contDiff, ?_, L ⁻¹' U,
      hU.preimage L.continuous, hxU, ?_⟩, ?_⟩
  · rw [hd]
    exact hsurj.comp fun y => ⟨_, hr y⟩
  · rw [← preimage_inter, hMU]
    rfl
  · rw [hd, ContinuousLinearMap.comp_apply, hr]
    exact hFv

namespace Straightening

variable (S : Straightening P₀)

/-- Two collars whose functions of the height correspond near a height, or stay below zero there,
agree up to the change of the speed. -/
theorem comap_local {τ τ' : ℝ × ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτ' : ContDiff ℝ ∞ τ')
    {c b u u' h : ℝ}
    (he : ∀ᶠ t in 𝓝 h, τ (t, u) = τ' (c * t + b, u') ∨
      (τ (t, u) ≤ 0 ∧ τ' (c * t + b, u') ≤ 0)) (i : Fin m) :
    (S.moves.comap τ hτ).point i (h, u) = (S.moves.comap τ' hτ').point i (c * h + b, u') ∧
      boxScale 1 c ((S.moves.comap τ hτ).velocity i (h, u)) =
        c • (S.moves.comap τ' hτ').velocity i (c * h + b, u') ∧
      (S.moves.comap τ hτ).normalVector i (h, u) =
        (S.moves.comap τ' hτ').normalVector i (c * h + b, u') := by
  set Γ := S.moves.comap τ hτ
  set Γ' := S.moves.comap τ' hτ'
  have hp : ∀ᶠ t in 𝓝 h, Γ.point i (t, u) = Γ'.point i (c * t + b, u') ∧
      Γ.frame i (t, u) = Γ'.frame i (c * t + b, u') := by
    filter_upwards [he] with t ht
    rcases ht with e | ⟨e, e'⟩
    · show S.moves.point i (τ (t, u), u) = S.moves.point i (τ' (c * t + b, u'), u') ∧
        S.moves.frame i (τ (t, u), u) = S.moves.frame i (τ' (c * t + b, u'), u')
      rw [e]
      exact S.still i _ u u'
    · exact ⟨(S.comap_standard hτ i e).1.trans (S.comap_standard hτ' i e').1.symm,
        (S.comap_standard hτ i e).2.trans (S.comap_standard hτ' i e').2.symm⟩
  have h1 : HasDerivAt (fun t => Γ.point i (t, u)) (fderiv ℝ (Γ.point i) (h, u) (1, 0)) h :=
    (((Γ.point_contDiff i).differentiable (by simp) (h, u)).hasFDerivAt).comp_hasDerivAt h
      ((hasDerivAt_id h).prodMk (hasDerivAt_const h u))
  have h2 : HasDerivAt (fun t => Γ'.point i (c * t + b, u'))
      (c • fderiv ℝ (Γ'.point i) (c * h + b, u') (1, 0)) h := by
    have := (((Γ'.point_contDiff i).differentiable (by simp) (c * h + b, u')).hasFDerivAt
      ).comp_hasDerivAt h ((((hasDerivAt_id h).const_mul c).add_const b).prodMk
        (hasDerivAt_const h u'))
    rw [← map_smul]
    simpa [comp_def] using this
  have hd := h1.unique (h2.congr_of_eventuallyEq (hp.mono fun t ht => ht.1))
  refine ⟨hp.self_of_nhds.1, toBox.injective ?_, ?_⟩
  · simp only [EndMoves.velocity, hd, show Γ.speed = S.moves.speed from rfl,
      show Γ'.speed = S.moves.speed from rfl, S.speed_eq]
    simp [toBox_boxScale, mul_left_comm, mul_comm]
  · simp only [EndMoves.normalVector, hp.self_of_nhds.2]

end Straightening

/-- A point above a height is on the lift of a moving point when its horizontal coordinates are
the moving point's. -/
theorem EndMoves.eq_lift_iff {Γ : EndMoves m} {i : Fin m} {x : EuclideanThree} {b u : ℝ} :
    (x + toBox.symm (0, 0, b), u) = Γ.lift i (height x + b, u) ↔
      ((toBox x).1, (toBox x).2.1) = Γ.point i (height x + b, u) := by
  constructor
  · intro h
    have := congrArg (fun y : EuclideanThree × ℝ => toBox y.1) h
    simp only [EndMoves.lift, map_add, ContinuousLinearEquiv.apply_symm_apply] at this
    obtain ⟨h1, h2, -⟩ : (toBox x).1 = _ ∧ (toBox x).2.1 = _ ∧ _ := by
      simpa [Prod.ext_iff] using this
    exact Prod.ext h1 h2
  · intro h
    refine Prod.ext (toBox.injective ?_) rfl
    simp only [EndMoves.lift, map_add, ContinuousLinearEquiv.apply_symm_apply, ← h]
    simp [Prod.ext_iff, ← toBox_snd_snd]

namespace IsEndsClass

variable {S₀ : Straightening P₀} {S₁ : Straightening P₁} {S₂ : Straightening P₂}

/-- The class of a member is that of a half of a curve that is the member scaled in the middle and
the same collars, read along corresponding functions of the height, at the ends. -/
theorem half {u₁ : ℝ} {f : FramedHom S₀.word S₁.word}
    (h₁ : IsEndsClass M₁ v₁ ν₁ S₀ S₁ u₁ f) (b : ℝ) {C : Set EuclideanThree}
    {V N : EuclideanThree → EuclideanThree}
    {τ₀ τ₁ : ℝ × ℝ → ℝ} (hτ₀ : ContDiff ℝ ∞ τ₀) (hτ₁ : ContDiff ℝ ∞ τ₁)
    (e₀ : ∀ h ∈ Icc (0 : ℝ) (1 / 12), ∀ᶠ t in 𝓝 (h + b),
      τ₀ (t, 1) = 18 * (2 * t + -(2 * b)) - 1 ∨
        (τ₀ (t, 1) ≤ 0 ∧ 18 * (2 * t + -(2 * b)) - 1 ≤ 0))
    (e₁ : ∀ h ∈ Icc (5 / 12 : ℝ) (1 / 2), ∀ᶠ t in 𝓝 (h + b),
      τ₁ (t, 1) = 18 * (1 - (2 * t + -(2 * b))) - 1 ∨
        (τ₁ (t, 1) ≤ 0 ∧ 18 * (1 - (2 * t + -(2 * b))) - 1 ≤ 0))
    (hbot : ∀ x, height x ∈ Icc (0 : ℝ) (1 / 12) →
      let z := x + toBox.symm (0, 0, b)
      let Γ := S₀.moves.comap τ₀ hτ₀
      (z ∈ C ↔ ∃ i, (z, (1 : ℝ)) = Γ.lift i (height x + b, 1)) ∧
        ∀ i, (z, (1 : ℝ)) = Γ.lift i (height x + b, 1) →
          V z = Γ.velocity i (height x + b, 1) ∧ N z = Γ.normalVector i (height x + b, 1))
    (htop : ∀ x, height x ∈ Icc (5 / 12 : ℝ) (1 / 2) →
      let z := x + toBox.symm (0, 0, b)
      let Γ := S₁.moves.comap τ₁ hτ₁
      (z ∈ C ↔ ∃ i, (z, (1 : ℝ)) = Γ.lift i (height x + b, 1)) ∧
        ∀ i, (z, (1 : ℝ)) = Γ.lift i (height x + b, 1) →
          V z = Γ.velocity i (height x + b, 1) ∧ N z = Γ.normalVector i (height x + b, 1))
    (hmid : ∀ x, height x ∈ Ioo (1 / 18 : ℝ) (4 / 9) →
      let z := x + toBox.symm (0, 0, b)
      let y := (boxScale 1 2 x, u₁)
      (z ∈ C ↔ y ∈ M₁) ∧ (y ∈ M₁ →
        (∃ c : ℝ, 0 < c ∧ V z = c • boxScale 1 (1 / 2) (v₁ y)) ∧
        ∃ s : ℝ, N z = boxScale 1 (1 / 2) (ν₁ y) + s • boxScale 1 (1 / 2) (v₁ y))) :
    IsCurveClass ((· + toBox.symm (0, 0, b)) ⁻¹' C) 1 (1 / 2)
      (fun x => V (x + toBox.symm (0, 0, b))) (fun x => N (x + toBox.symm (0, 0, b))) f := by
  have hC : IsCollared M₁ v₁ ν₁ S₀.bottom S₁.top :=
    h₁.1.isCollared _ isBottomFn_standard _ isTopFn_standard S₀ S₁
  have hv := hC.isBoxFamily.toIsCurveFamily.isTangentField_slice hC.isFibreField u₁
  have hr := h₁.2.rescale hv (one_pos : (0 : ℝ) < 1) (one_half_pos : (0 : ℝ) < 1 / 2)
  have hv' := IsTangentField.boxScale hv (one_ne_zero : (1 : ℝ) ≠ 0)
    (one_half_pos : (0 : ℝ) < 1 / 2).ne'
  simp only [inv_one, one_div, inv_inv, mul_one] at hr hv'
  rw [one_div]
  -- the coordinates of a scaled point
  have hs : ∀ x, height (boxScale 1 2 x) = 2 * height x ∧
      (toBox (boxScale 1 2 x)).1 = (toBox x).1 ∧
      (toBox (boxScale 1 2 x)).2.1 = (toBox x).2.1 := fun x => by
    refine ⟨?_, ?_⟩
    · rw [← toBox_snd_snd, toBox_boxScale, toBox_snd_snd]
    · simp [toBox_boxScale]
  -- the parts near the faces
  have key : ∀ {k : ℕ} {P : PointConfig k} (S : Straightening P) {τ σ : ℝ × ℝ → ℝ}
      (hτ : ContDiff ℝ ∞ τ) (hσ : ContDiff ℝ ∞ σ) (x : EuclideanThree) (i : Fin k),
      (∀ᶠ t in 𝓝 (height x + b), τ (t, 1) = σ (2 * t + -(2 * b), u₁) ∨
        (τ (t, 1) ≤ 0 ∧ σ (2 * t + -(2 * b), u₁) ≤ 0)) →
      let z := x + toBox.symm (0, 0, b)
      let y := boxScale 1 2 x
      ((y, u₁) = (S.moves.comap σ hσ).lift i (height y, u₁) ↔
          (z, (1 : ℝ)) = (S.moves.comap τ hτ).lift i (height x + b, 1)) ∧
        (S.moves.comap τ hτ).velocity i (height x + b, 1) =
          (2 : ℝ) • boxScale 1 (1 / 2) ((S.moves.comap σ hσ).velocity i (height y, u₁)) ∧
        (S.moves.comap τ hτ).normalVector i (height x + b, 1) =
          boxScale 1 (1 / 2) ((S.moves.comap σ hσ).normalVector i (height y, u₁)) := by
    intro k P S τ σ hτ hσ x i he z y
    obtain ⟨hp, hvel, hn⟩ := S.comap_local hτ hσ he i
    have e2 : 2 * (height x + b) + -(2 * b) = height y := by rw [(hs x).1]; ring
    rw [e2] at hp hvel hn
    refine ⟨?_, ?_, ?_⟩
    · have h0 := EndMoves.eq_lift_iff (Γ := S.moves.comap σ hσ) (i := i) (x := y) (b := 0)
        (u := u₁)
      simp only [show toBox.symm ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = (0 : EuclideanThree) from
        map_zero toBox.symm, add_zero] at h0
      rw [h0, EndMoves.eq_lift_iff, (hs x).2.1, (hs x).2.2, hp]
    · rw [← map_smul, ← hvel, boxScale_boxScale]
      norm_num [boxScale_one_one]
    · rw [hn]
      refine toBox.injective ?_
      simp [EndMoves.normalVector, toBox_boxScale]
  have mem : ∀ y : EuclideanThree, height y ∈ Icc (0 : ℝ) 1 →
      (height y ≤ 1 / 6 → ((y, u₁) ∈ collared M₁ S₀.bottom S₁.top ↔
        ∃ i, (y, u₁) = S₀.bottom.lift i (height y, u₁))) ∧
      (5 / 6 ≤ height y → ((y, u₁) ∈ collared M₁ S₀.bottom S₁.top ↔
        ∃ i, (y, u₁) = S₁.top.lift i (height y, u₁))) ∧
      (height y ∈ Ioo (1 / 6 : ℝ) (5 / 6) →
        ((y, u₁) ∈ collared M₁ S₀.bottom S₁.top ↔ (y, u₁) ∈ M₁)) := by
    intro y hy
    refine ⟨fun h => ⟨fun hm => ?_, fun hi => ?_⟩, fun h => ⟨fun hm => ?_, fun hi => ?_⟩,
      fun h => ⟨fun hm => ?_, fun hi => ?_⟩⟩
    · rcases hC.local_part hm with ⟨⟨-, hi⟩, -, -⟩ | ⟨-, hh, -⟩ | ⟨-, hh, -⟩
      exacts [hi, absurd hh.1 (by simp only; linarith), absurd hh.1 (by simp only; linarith)]
    · exact .inr (.inl ⟨⟨by simp only; linarith [hy.1], by simp only; linarith⟩, hi⟩)
    · rcases hC.local_part hm with ⟨-, hh, -⟩ | ⟨⟨-, hi⟩, -, -⟩ | ⟨-, hh, -⟩
      exacts [absurd hh.2 (by simp only; linarith), hi, absurd hh.2 (by simp only; linarith)]
    · exact .inr (.inr ⟨⟨by simp only; linarith, by simp only; linarith [hy.2]⟩, hi⟩)
    · rcases hm with hm | hm | hm
      · exact hm.1
      · exact (hC.agree₀.symm.subset ⟨⟨by simp only; linarith [h.1], hm.1.2⟩, hm.2⟩).1
      · exact (hC.agree₁.symm.subset ⟨⟨hm.1.1, by simp only; linarith [h.2]⟩, hm.2⟩).1
    · exact .inl ⟨hi, by simp only; linarith [h.1], by simp only; linarith [h.2]⟩
  -- in each zone the halved curve is the given one
  have zone : ∀ x, height x ∈ Icc (0 : ℝ) 2⁻¹ →
      ((boxScale 1 2 x, u₁) ∈ collared M₁ S₀.bottom S₁.top ↔ x + toBox.symm (0, 0, b) ∈ C) ∧
      ((boxScale 1 2 x, u₁) ∈ collared M₁ S₀.bottom S₁.top →
        (∃ c : ℝ, 0 < c ∧ V (x + toBox.symm (0, 0, b)) = c • boxScale 1 (1 / 2)
          (collaredField S₀.bottom S₁.top v₁ S₀.bottom.velocity S₁.top.velocity
            (boxScale 1 2 x, u₁))) ∧
        ∃ s : ℝ, N (x + toBox.symm (0, 0, b)) = boxScale 1 (1 / 2)
          (collaredField S₀.bottom S₁.top ν₁ S₀.bottom.normalVector S₁.top.normalVector
            (boxScale 1 2 x, u₁)) + s • boxScale 1 (1 / 2)
          (collaredField S₀.bottom S₁.top v₁ S₀.bottom.velocity S₁.top.velocity
            (boxScale 1 2 x, u₁))) := by
    intro x hx
    obtain ⟨hy, -, -⟩ := hs x
    have hy01 : height (boxScale 1 2 x) ∈ Icc (0 : ℝ) 1 := by
      rw [hy]; constructor <;> norm_num at hx ⊢ <;> linarith [hx.1, hx.2]
    obtain ⟨mb, mt, mm⟩ := mem _ hy01
    simp only [collaredField]
    rcases le_or_gt (height (boxScale 1 2 x)) (1 / 6) with h | h
    · have hx' : height x ∈ Icc (0 : ℝ) (1 / 12) := ⟨hx.1, by rw [hy] at h; linarith⟩
      obtain ⟨hm, hf⟩ := hbot x hx'
      have k := fun i => key S₀ hτ₀ (σ := fun q => 18 * q.1 - 1)
        ((contDiff_const.mul contDiff_fst).sub contDiff_const) x i (e₀ _ hx')
      refine ⟨(mb h).trans ((exists_congr fun i => (k i).1).trans hm.symm), fun hin => ?_⟩
      obtain ⟨i, hi⟩ := (mb h).1 hin
      obtain ⟨f1, f2⟩ := hf i ((k i).1.1 hi)
      have g : ∀ F, S₀.bottom.field F (boxScale 1 2 x, u₁) =
          F i (height (boxScale 1 2 x), u₁) := fun F => by
        conv_lhs => rw [hi]
        exact S₀.bottom.field_lift F i _
      rw [if_pos h, if_pos h, g, g]
      exact ⟨⟨2, two_pos, f1.trans (k i).2.1⟩, 0,
        by rw [zero_smul, add_zero]; exact f2.trans (k i).2.2⟩
    rcases le_or_gt (5 / 6) (height (boxScale 1 2 x)) with h' | h'
    · have hx' : height x ∈ Icc (5 / 12 : ℝ) (1 / 2) := by
        rw [hy] at h'; exact ⟨by linarith, by rw [one_div]; exact hx.2⟩
      obtain ⟨hm, hf⟩ := htop x hx'
      have k := fun i => key S₁ hτ₁ (σ := fun q => 18 * (1 - q.1) - 1)
        ((contDiff_const.mul (contDiff_const.sub contDiff_fst)).sub contDiff_const) x i
        (e₁ _ hx')
      refine ⟨(mt h').trans ((exists_congr fun i => (k i).1).trans hm.symm), fun hin => ?_⟩
      obtain ⟨i, hi⟩ := (mt h').1 hin
      obtain ⟨f1, f2⟩ := hf i ((k i).1.1 hi)
      have g : ∀ F, S₁.top.field F (boxScale 1 2 x, u₁) =
          F i (height (boxScale 1 2 x), u₁) := fun F => by
        conv_lhs => rw [hi]
        exact S₁.top.field_lift F i _
      rw [if_neg h.not_ge, if_neg h.not_ge, if_pos h', if_pos h', g, g]
      exact ⟨⟨2, two_pos, f1.trans (k i).2.1⟩, 0,
        by rw [zero_smul, add_zero]; exact f2.trans (k i).2.2⟩
    · have hx' : height x ∈ Ioo (1 / 18 : ℝ) (4 / 9) := by
        rw [hy] at h h'; exact ⟨by linarith, by linarith⟩
      obtain ⟨hm, hf⟩ := hmid x hx'
      refine ⟨(mm ⟨h, h'⟩).trans hm.symm, fun hin => ?_⟩
      simp only [if_neg h.not_ge, if_neg h'.not_ge]
      exact hf ((mm ⟨h, h'⟩).1 hin)
  refine hr.congr_mod hv' ?_ (fun x hx hh => ?_) fun x hx hh => ?_
  · ext x
    exact and_congr_left fun hh => (zone x hh).1
  · simpa using ((zone x hh).2 hx).1
  · simpa using ((zone x hh).2 hx).2

/-- A bend at zero: it is the distance away from the interval `(-1/80, 1/80)`. -/
theorem exists_bend : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ σ 0 = 0 ∧ (∀ d, σ d ≤ |d|) ∧
    ∀ d, 1 / 80 ≤ |d| → σ d = |d| := by
  refine ⟨fun d => d * (2 * Real.smoothTransition (40 * d + 1 / 2) - 1), contDiff_id.mul
    ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const))).sub contDiff_const), by simp,
    fun d => ?_, fun d hd => ?_⟩
  · have h1 := Real.smoothTransition.nonneg (40 * d + 1 / 2)
    have h2 := Real.smoothTransition.le_one (40 * d + 1 / 2)
    rcases abs_cases d with ⟨e, hs⟩ | ⟨e, hs⟩ <;> rw [e] <;> nlinarith
  · rcases abs_cases d with ⟨e, -⟩ | ⟨e, -⟩ <;> simp only <;> rw [e] at hd ⊢
    · rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

/-- **Composition.**  A still family that is the vertical lines over a configuration around the
middle height has as class the composite of the classes of families that are its two halves
scaled to the whole box. -/
theorem eq_comp {u u₁ u₂ : ℝ} {f : FramedHom S₀.word S₂.word}
    (hf : IsEndsClass M v ν S₀ S₂ u f) (hst : IsStill M v ν)
    (hm : P₁.IsAlong (Ioo (11 / 32) (21 / 32)) M v ν) {f₁ : FramedHom S₀.word S₁.word}
    (h₁ : IsEndsClass M₁ v₁ ν₁ S₀ S₁ u₁ f₁) {f₂ : FramedHom S₁.word S₂.word}
    (h₂ : IsEndsClass M₂ v₂ ν₂ S₁ S₂ u₂ f₂)
    (hlow : ∀ x, height x ∈ Ioo (1 / 9 : ℝ) (8 / 9) →
      let z := (boxScale 1 (1 / 2) x, u)
      ((x, u₁) ∈ M₁ ↔ z ∈ M) ∧ ((x, u₁) ∈ M₁ →
        (∃ c : ℝ, 0 < c ∧ v z = c • boxScale 1 (1 / 2) (v₁ (x, u₁))) ∧
        ∃ s : ℝ, ν z = boxScale 1 (1 / 2) (ν₁ (x, u₁)) + s • boxScale 1 (1 / 2) (v₁ (x, u₁))))
    (hupp : ∀ x, height x ∈ Ioo (1 / 9 : ℝ) (8 / 9) →
      let z := (boxScale 1 (1 / 2) x + toBox.symm (0, 0, 1 / 2), u)
      ((x, u₂) ∈ M₂ ↔ z ∈ M) ∧ ((x, u₂) ∈ M₂ →
        (∃ c : ℝ, 0 < c ∧ v z = c • boxScale 1 (1 / 2) (v₂ (x, u₂))) ∧
        ∃ s : ℝ, ν z = boxScale 1 (1 / 2) (ν₂ (x, u₂)) + s • boxScale 1 (1 / 2) (v₂ (x, u₂)))) :
    f = FramedHom.comp f₁ f₂ := by
  obtain ⟨σ, hσ, hσ0, hσle, hσeq⟩ := exists_bend
  set st := Real.smoothTransition
  have hst' : ContDiff ℝ ∞ st := Real.smoothTransition.contDiff
  let κ : ℝ → ℝ := fun h => 36 * σ (h - 1 / 2) - 1
  let τm : ℝ × ℝ → ℝ := fun q => (1 - st q.2) + st q.2 * κ q.1
  have hκ : ContDiff ℝ ∞ κ :=
    (contDiff_const.mul (hσ.comp (contDiff_id.sub contDiff_const))).sub contDiff_const
  have hτm : ContDiff ℝ ∞ τm := (contDiff_const.sub (hst'.comp contDiff_snd)).add
    ((hst'.comp contDiff_snd).mul (hκ.comp contDiff_fst))
  have hτm1 : ∀ h, (h < 4 / 9 ∨ 5 / 9 < h) → ∀ w, 1 ≤ τm (h, w) := fun h hh w => by
    have h1 : 1 ≤ κ h := by
      have : 1 / 18 ≤ |h - 1 / 2| := by
        rcases hh with hh | hh
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      simp only [κ, hσeq _ (by linarith : 1 / 80 ≤ |h - 1 / 2|)]
      linarith
    have h2 := Real.smoothTransition.nonneg w
    simp only [τm, st]
    nlinarith
  let τ₀ : ℝ × ℝ → ℝ := fun q => 36 * q.1 - 1
  let τ₂ : ℝ × ℝ → ℝ := fun q => 36 * (1 - q.1) - 1
  have hτ₀ : ContDiff ℝ ∞ τ₀ := (contDiff_const.mul contDiff_fst).sub contDiff_const
  have hτ₂ : ContDiff ℝ ∞ τ₂ :=
    (contDiff_const.mul (contDiff_const.sub contDiff_fst)).sub contDiff_const
  have hb : IsBottomFn τ₀ := ⟨fun h hh _ => by simp only [τ₀]; linarith [hh.1],
    fun _ => by norm_num [τ₀]⟩
  have ht : IsTopFn τ₂ := ⟨fun h hh _ => by simp only [τ₂]; linarith [hh.2],
    fun _ => by norm_num [τ₂]⟩
  set G := (S₁.moves.comap τm hτm) with hG
  -- the lines agree with the bend away from the middle height
  obtain ⟨aL, bL⟩ := hm.agree S₁ hτm (a := 11 / 32) (b := 4 / 9)
    (Ioo_subset_Ioo le_rfl (by norm_num)) fun h hh => hτm1 h (.inl hh.2)
  obtain ⟨aR, bR⟩ := hm.agree S₁ hτm (a := 5 / 9) (b := 21 / 32)
    (Ioo_subset_Ioo (by norm_num) le_rfl) fun h hh => hτm1 h (.inr hh.1)
  have band : ∀ {a c : ℝ}, (11 / 32 ≤ a ∧ c ≤ 4 / 9) ∨ (5 / 9 ≤ a ∧ c ≤ 21 / 32) →
      M ∩ {y | height y.1 ∈ Ioo a c} = G.graphSet (Ioo (-1) 2) ∩ {y | height y.1 ∈ Ioo a c} := by
    intro a c hac
    ext y
    refine and_congr_left fun hy => ?_
    rcases hac with h | h
    · have hy' : height y.1 ∈ Ioo (11 / 32 : ℝ) (4 / 9) := Ioo_subset_Ioo h.1 h.2 hy
      refine ⟨fun hM => ?_, fun hg => (aL.symm.subset ⟨hy', hg.2⟩).1⟩
      exact ⟨⟨by linarith [hy'.1], by linarith [hy'.2]⟩, (aL.subset ⟨hM, hy'⟩).2⟩
    · have hy' : height y.1 ∈ Ioo (5 / 9 : ℝ) (21 / 32) := Ioo_subset_Ioo h.1 h.2 hy
      refine ⟨fun hM => ?_, fun hg => (aR.symm.subset ⟨hy', hg.2⟩).1⟩
      exact ⟨⟨by linarith [hy'.1], by linarith [hy'.2]⟩, (aR.subset ⟨hM, hy'⟩).2⟩
  -- the family with the bend
  set M' := glueSet (glueSet M (G.graphSet (Ioo (-1) 2)) (11 / 32) (13 / 32)) M (19 / 32) (21 / 32)
  set v' := glueField (glueField v (G.field G.velocity) (11 / 32) (13 / 32)) v (19 / 32) (21 / 32)
  set ν' := glueField (glueField ν (G.field G.normalVector) (11 / 32) (13 / 32)) ν
    (19 / 32) (21 / 32)
  have hb1 := band (a := 11 / 32) (c := 13 / 32) (.inl ⟨le_rfl, by norm_num⟩)
  have hb2 : glueSet M (G.graphSet (Ioo (-1) 2)) (11 / 32) (13 / 32) ∩
      {y | height y.1 ∈ Ioo (19 / 32 : ℝ) (21 / 32)} =
      M ∩ {y | height y.1 ∈ Ioo (19 / 32 : ℝ) (21 / 32)} := by
    rw [band (.inr ⟨by norm_num, le_rfl⟩)]
    ext y
    refine and_congr_left fun hy => ?_
    have h := Set.ext_iff.1 (glueSet_inter_gt hb1) y
    have hy' : (11 / 32 : ℝ) < height y.1 := by linarith [hy.1]
    exact ⟨fun hg => (h.1 ⟨hg, hy'⟩).1, fun hg => (h.2 ⟨hg, hy'⟩).1⟩
  have hraw : IsRawFamily M' v' ν' := by
    refine (hf.1.toIsRawFamily.glue (by norm_num) hb1 G.isRawFamily
      (fun y hy hh => (bL y hy ⟨hh.1, hh.2.trans (by norm_num)⟩).1.symm)
      (fun y hy hh => (bL y hy ⟨hh.1, hh.2.trans (by norm_num)⟩).2.symm)).glue (by norm_num) hb2
      hf.1.toIsRawFamily (fun y hy hh => ?_) fun y hy hh => ?_
    · have hM : y ∈ M := (hb2.subset ⟨hy, hh⟩).1
      rw [glueField, if_neg (by linarith [hh.1])]
      exact (bR y hM ⟨by linarith [hh.1], hh.2⟩).1
    · have hM : y ∈ M := (hb2.subset ⟨hy, hh⟩).1
      rw [glueField, if_neg (by linarith [hh.1])]
      exact (bR y hM ⟨by linarith [hh.1], hh.2⟩).2
  -- outside the middle it is the given family, in the middle the bend
  have outside : ∀ y : EuclideanThree × ℝ,
      (height y.1 < 4 / 9 ∨ 5 / 9 < height y.1) →
      (y ∈ M' ↔ y ∈ M) ∧ (y ∈ M → v' y = v y ∧ ν' y = ν y) := by
    intro y hy
    rcases le_or_gt (height y.1) (12 / 32) with h | h
    · have h2 : height y.1 < 21 / 32 := by linarith
      have h1 : height y.1 < 13 / 32 := by linarith
      refine ⟨⟨fun hm' => ?_, fun hM => ?_⟩, fun _ => ?_⟩
      · have := ((glueSet_inter_lt hb2).subset ⟨hm', h2⟩).1
        exact ((glueSet_inter_lt hb1).subset ⟨this, h1⟩).1
      · exact .inl ⟨.inl ⟨hM, h1⟩, h2⟩
      · simp only [v', ν', glueField]
        rw [if_pos (by linarith), if_pos (by linarith), if_pos (by linarith), if_pos (by linarith)]
        exact ⟨rfl, rfl⟩
    rcases le_or_gt (height y.1) (20 / 32) with h' | h'
    · have h2 : height y.1 < 21 / 32 := by linarith
      have h1 : (11 / 32 : ℝ) < height y.1 := by linarith
      have hMG : y ∈ M ↔ y ∈ G.graphSet (Ioo (-1) 2) := by
        rcases hy with hy | hy
        · have := Set.ext_iff.1 (band (.inl ⟨le_rfl, le_rfl⟩)) y
          exact ⟨fun hM => (this.1 ⟨hM, h1, hy⟩).1, fun hg => (this.2 ⟨hg, h1, hy⟩).1⟩
        · have := Set.ext_iff.1 (band (.inr ⟨le_rfl, le_rfl⟩)) y
          exact ⟨fun hM => (this.1 ⟨hM, hy, h2⟩).1, fun hg => (this.2 ⟨hg, hy, h2⟩).1⟩
      refine ⟨⟨fun hm' => ?_, fun hM => ?_⟩, fun hM => ?_⟩
      · have := ((glueSet_inter_lt hb2).subset ⟨hm', h2⟩).1
        exact hMG.2 ((glueSet_inter_gt hb1).subset ⟨this, h1⟩).1
      · exact .inl ⟨.inr ⟨hMG.1 hM, h1⟩, h2⟩
      · simp only [v', ν', glueField]
        rw [if_pos (show height y.1 ≤ (19 / 32 + 21 / 32) / 2 by linarith),
          if_neg (show ¬ height y.1 ≤ (11 / 32 + 13 / 32) / 2 by linarith),
          if_pos (show height y.1 ≤ (19 / 32 + 21 / 32) / 2 by linarith),
          if_neg (show ¬ height y.1 ≤ (11 / 32 + 13 / 32) / 2 by linarith)]
        rcases hy with hy | hy
        · exact bL y hM ⟨h1, hy⟩
        · exact bR y hM ⟨hy, h2⟩
    · have h1 : (19 / 32 : ℝ) < height y.1 := by linarith
      refine ⟨⟨fun hm' => ((glueSet_inter_gt hb2).subset ⟨hm', h1⟩).1,
        fun hM => .inr ⟨hM, h1⟩⟩, fun _ => ?_⟩
      simp only [v', ν', glueField]
      rw [if_neg (by linarith), if_neg (by linarith)]
      exact ⟨rfl, rfl⟩
  have middle : ∀ y : EuclideanThree × ℝ, height y.1 ∈ Ioc (12 / 32 : ℝ) (20 / 32) →
      (y ∈ M' ↔ y ∈ G.graphSet (Ioo (-1) 2)) ∧
        v' y = G.field G.velocity y ∧ ν' y = G.field G.normalVector y := by
    intro y hy
    have h2 : height y.1 < 21 / 32 := by linarith [hy.2]
    have h1 : (11 / 32 : ℝ) < height y.1 := by linarith [hy.1]
    refine ⟨⟨fun hm' => ?_, fun hg => .inl ⟨.inr ⟨hg, h1⟩, h2⟩⟩, ?_⟩
    · exact ((glueSet_inter_gt hb1).subset ⟨((glueSet_inter_lt hb2).subset ⟨hm', h2⟩).1, h1⟩).1
    · simp only [v', ν', glueField]
      rw [if_pos (show height y.1 ≤ (19 / 32 + 21 / 32) / 2 by linarith [hy.2]),
        if_neg (show ¬ height y.1 ≤ (11 / 32 + 13 / 32) / 2 by linarith [hy.1]),
        if_pos (show height y.1 ≤ (19 / 32 + 21 / 32) / 2 by linarith [hy.2]),
        if_neg (show ¬ height y.1 ≤ (11 / 32 + 13 / 32) / 2 by linarith [hy.1])]
      exact ⟨rfl, rfl⟩
  have hM' : IsEnded M' v' ν' P₀ P₂ := by
    refine ⟨hraw, ⟨fun y hy => ?_, fun y hy hh i hi => ?_⟩,
      ⟨fun y hy => ?_, fun y hy hh i hi => ?_⟩⟩
    · exact (outside y (.inl (hy.2.trans (by norm_num)))).1.trans (hf.1.along₀.1 y hy)
    · obtain ⟨e, e'⟩ := outside y (.inl (hh.2.trans (by norm_num)))
      obtain ⟨e1, e2⟩ := e' (e.1 hy)
      rw [e1, e2]
      exact hf.1.along₀.2 y (e.1 hy) hh i hi
    · exact (outside y (.inr (by linarith [hy.1]))).1.trans (hf.1.along₁.1 y hy)
    · obtain ⟨e, e'⟩ := outside y (.inr (by linarith [hh.1]))
      obtain ⟨e1, e2⟩ := e' (e.1 hy)
      rw [e1, e2]
      exact hf.1.along₁.2 y (e.1 hy) hh i hi
  set Γ₀ := S₀.moves.comap τ₀ hτ₀
  set Γ₂ := S₂.moves.comap τ₂ hτ₂
  have hC := hf.1.isCollared hτ₀ hb hτ₂ ht S₀ S₂
  have hC' := hM'.isCollared hτ₀ hb hτ₂ ht S₀ S₂
  -- over the parameter zero the bend is straight
  have zero : ∀ x, height x ∈ Ioc (12 / 32 : ℝ) (20 / 32) →
      ((x, (0 : ℝ)) ∈ M' ↔ (x, (0 : ℝ)) ∈ M) ∧
      ((x, (0 : ℝ)) ∈ M → v' (x, 0) = v (x, 0) ∧ ν' (x, 0) = ν (x, 0)) := by
    intro x hx
    obtain ⟨e, e1, e2⟩ := middle (x, 0) hx
    obtain ⟨a1, b1⟩ := hm.agree S₁ (τ := fun _ => (1 : ℝ)) contDiff_const (a := 11 / 32)
      (b := 21 / 32) subset_rfl fun _ _ _ => le_rfl
    have hx' : height x ∈ Ioo (11 / 32 : ℝ) (21 / 32) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hc := fun i => S₁.comap_congr (τ := τm) (τ' := fun _ => (1 : ℝ)) hτm contDiff_const
      (u := 0) (u' := 0) (fun h => by simp [τm, st]) i (height x)
    have hl : ∀ i, G.lift i (height x, 0) =
        (S₁.moves.comap (fun _ => (1 : ℝ)) contDiff_const).lift i (height x, 0) := fun i => by
      simp only [EndMoves.lift, hG, (hc i).1]
    have key : (x, (0 : ℝ)) ∈ M ↔ ∃ i, (x, (0 : ℝ)) = G.lift i (height x, 0) :=
      ⟨fun h => (a1.subset ⟨h, hx'⟩).2.imp fun i hi => hi.trans (hl i).symm,
        fun ⟨i, hi⟩ => (a1.symm.subset ⟨hx', i, hi.trans (hl i)⟩).1⟩
    refine ⟨e.trans ⟨fun h => key.2 h.2, fun h => ⟨⟨by simp only; linarith [hx'.1],
      by simp only; linarith [hx'.2]⟩, key.1 h⟩⟩, fun h => ?_⟩
    obtain ⟨i, hi⟩ := key.1 h
    obtain ⟨f1, f2⟩ := b1 _ h hx'
    rw [e1, e2, ← f1, ← f2]
    constructor
    · conv_lhs => rw [hi, EndMoves.field_lift]
      conv_rhs => rw [hi, hl i, EndMoves.field_lift]
      exact (hc i).2.1
    · conv_lhs => rw [hi, EndMoves.field_lift]
      conv_rhs => rw [hi, hl i, EndMoves.field_lift]
      exact (hc i).2.2
  have agree0 : ∀ x, ((x, (0 : ℝ)) ∈ M ↔ (x, (0 : ℝ)) ∈ M') ∧
      ((x, (0 : ℝ)) ∈ M → v' (x, 0) = v (x, 0) ∧ ν' (x, 0) = ν (x, 0)) := fun x => by
    by_cases h : height x ∈ Ioc (12 / 32 : ℝ) (20 / 32)
    · exact ⟨(zero x h).1.symm, (zero x h).2⟩
    · have h' : height x < 4 / 9 ∨ 5 / 9 < height x := by
        rcases not_and_or.1 h with h | h
        · exact .inl (by linarith)
        · exact .inr (by linarith)
      exact ⟨(outside (x, 0) h').1.symm, (outside (x, 0) h').2⟩
  have hf0 := hC.class_congr_mod (Γ₀' := Γ₀) (Γ₁' := Γ₂) (M' := M') (v' := v') (ν' := ν')
    (u := 0) (u' := 0) (hf.change_collars (u' := 0) hst hτ₀ hb hτ₂ ht)
    (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun x _ => (agree0 x).1)
    (fun x hx _ => ⟨1, one_pos, by rw [one_smul]; exact ((agree0 x).2 hx).1⟩)
    (fun x hx _ => ⟨0, by rw [zero_smul, add_zero]; exact ((agree0 x).2 hx).2⟩)
  have hf1 := IsCurveClass.of_family hC'.isBoxFamily hC'.isFibreField hC'.isFramingField hf0
  set C := slice (collared M' Γ₀ Γ₂) 1
  set V := fun x => collaredField Γ₀ Γ₂ v' Γ₀.velocity Γ₂.velocity (x, (1 : ℝ))
  set N := fun x => collaredField Γ₀ Γ₂ ν' Γ₀.normalVector Γ₂.normalVector (x, (1 : ℝ))
  have hCf : IsFramedCurve C 1 V N :=
    hC'.isBoxFamily.isFramedCurve hC'.isFibreField hC'.isFramingField 1
  -- the zones of the cut curve
  have low : ∀ x, height x ∈ Icc (0 : ℝ) (1 / 12) →
      (x ∈ C ↔ ∃ i, (x, (1 : ℝ)) = Γ₀.lift i (height x, 1)) ∧
      ∀ i, (x, (1 : ℝ)) = Γ₀.lift i (height x, 1) →
        V x = Γ₀.velocity i (height x, 1) ∧ N x = Γ₀.normalVector i (height x, 1) := by
    intro x hx
    refine ⟨⟨fun h => ?_, fun h => .inr (.inl ⟨⟨by simp only; linarith [hx.1],
      by simp only; linarith [hx.2]⟩, h⟩)⟩, fun i hi => ?_⟩
    · rcases hC'.local_part h with ⟨⟨-, hi⟩, -, -⟩ | ⟨-, hh, -⟩ | ⟨-, hh, -⟩
      exacts [hi, absurd hh.1 (by simp only; linarith [hx.2]),
        absurd hh.1 (by simp only; linarith [hx.2])]
    · have hh : height x ≤ 1 / 6 := by linarith [hx.2]
      constructor <;> simp only [V, N, collaredField, hh, if_true] <;>
        (conv_lhs => rw [hi]) <;> exact Γ₀.field_lift _ i _
  have high : ∀ x, height x ∈ Icc (11 / 12 : ℝ) 1 →
      (x ∈ C ↔ ∃ i, (x, (1 : ℝ)) = Γ₂.lift i (height x, 1)) ∧
      ∀ i, (x, (1 : ℝ)) = Γ₂.lift i (height x, 1) →
        V x = Γ₂.velocity i (height x, 1) ∧ N x = Γ₂.normalVector i (height x, 1) := by
    intro x hx
    refine ⟨⟨fun h => ?_, fun h => .inr (.inr ⟨⟨by simp only; linarith [hx.1],
      by simp only; linarith [hx.2]⟩, h⟩)⟩, fun i hi => ?_⟩
    · rcases hC'.local_part h with ⟨-, hh, -⟩ | ⟨⟨-, hi⟩, -, -⟩ | ⟨-, hh, -⟩
      exacts [absurd hh.2 (by simp only; linarith [hx.1]), hi,
        absurd hh.2 (by simp only; linarith [hx.1])]
    · have hh : 5 / 6 ≤ height x := by linarith [hx.1]
      have hh' : ¬ height x ≤ 1 / 6 := by linarith
      constructor <;> simp only [V, N, collaredField, hh, hh', if_true, if_false] <;>
        (conv_lhs => rw [hi]) <;> exact Γ₂.field_lift _ i _
  have cen : ∀ x, height x ∈ Icc (5 / 12 : ℝ) (7 / 12) →
      (x ∈ C ↔ ∃ i, (x, (1 : ℝ)) = G.lift i (height x, 1)) ∧
      ∀ i, (x, (1 : ℝ)) = G.lift i (height x, 1) →
        V x = G.velocity i (height x, 1) ∧ N x = G.normalVector i (height x, 1) := by
    intro x hx
    have hx' : height x ∈ Ioc (12 / 32 : ℝ) (20 / 32) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨e, e1, e2⟩ := middle (x, 1) hx'
    refine ⟨⟨fun h => ?_, fun h => .inl ⟨e.2 ⟨⟨by simp only; linarith [hx.1],
      by simp only; linarith [hx.2]⟩, h⟩, by simp only; linarith [hx.1],
      by simp only; linarith [hx.2]⟩⟩, fun i hi => ?_⟩
    · rcases hC'.local_part h with ⟨-, hh, -⟩ | ⟨-, hh, -⟩ | ⟨hh, -, -⟩
      exacts [absurd hh.2 (by simp only; linarith [hx.1]),
        absurd hh.1 (by simp only; linarith [hx.2]), (e.1 hh).2]
    · have hh : ¬ height x ≤ 1 / 6 := by linarith [hx.1]
      have hh' : ¬ 5 / 6 ≤ height x := by linarith [hx.2]
      constructor <;> simp only [V, N, collaredField, hh, hh', if_false, e1, e2] <;>
        (conv_lhs => rw [hi]) <;> exact G.field_lift _ i _
  have given : ∀ x, height x ∈ Ioo (1 / 18 : ℝ) (4 / 9) ∪ Ioo (5 / 9) (17 / 18) →
      (x ∈ C ↔ (x, u) ∈ M) ∧ ((x, u) ∈ M → V x = v (x, u) ∧ N x = ν (x, u)) := by
    intro x hx
    have ho : height x < 4 / 9 ∨ 5 / 9 < height x := hx.imp (·.2) (·.1)
    obtain ⟨e, e'⟩ := outside (x, 1) ho
    have hxM : (x, (1 : ℝ)) ∈ M ↔ (x, u) ∈ M := hst.mem_iff x 1 u
    obtain ⟨a₀, b₀⟩ := hf.1.along₀.agree S₀ hτ₀ (a := 1 / 18) (b := 1 / 4)
      (Ioo_subset_Ioo (by norm_num) le_rfl) fun h hh _ => by simp only [τ₀]; linarith [hh.1]
    obtain ⟨a₂, b₂⟩ := hf.1.along₁.agree S₂ hτ₂ (a := 3 / 4) (b := 17 / 18)
      (Ioo_subset_Ioo le_rfl (by norm_num)) fun h hh _ => by simp only [τ₂]; linarith [hh.2]
    have hr : 1 / 18 < height x ∧ height x < 17 / 18 := by
      rcases hx with h | h <;> constructor <;> linarith [h.1, h.2]
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
    · rcases h with h | h | h
      · exact hxM.1 (e.1 h.1)
      · exact hxM.1 (a₀.symm.subset ⟨⟨hr.1, h.1.2⟩, h.2⟩).1
      · exact hxM.1 (a₂.symm.subset ⟨⟨h.1.1, hr.2⟩, h.2⟩).1
    · by_cases h9 : height x ∈ Ioo (1 / 9 : ℝ) (8 / 9)
      · exact .inl ⟨e.2 (hxM.2 h), h9⟩
      rcases not_and_or.1 h9 with h' | h'
      · have hh : height x ∈ Ioo (1 / 18 : ℝ) (1 / 4) := ⟨hr.1, by linarith⟩
        exact .inr (.inl ⟨⟨by simp only; linarith, hh.2⟩, (a₀.subset ⟨hxM.2 h, hh⟩).2⟩)
      · have hh : height x ∈ Ioo (3 / 4 : ℝ) (17 / 18) := ⟨by linarith, hr.2⟩
        exact .inr (.inr ⟨⟨hh.1, by simp only; linarith⟩, (a₂.subset ⟨hxM.2 h, hh⟩).2⟩)
    · have h1 : (x, (1 : ℝ)) ∈ M := hxM.2 h
      rw [hst.tangent_eq x u 1 h, hst.framing_eq x u 1 h]
      simp only [V, N, collaredField]
      split_ifs with c₀ c₂
      · exact b₀ _ h1 ⟨hr.1, by simp only; linarith⟩
      · exact b₂ _ h1 ⟨by simp only; linarith, hr.2⟩
      · exact e' h1
  -- the classes of the halves
  have hlift : ∀ (x : EuclideanThree) (b : ℝ),
      height (x + toBox.symm (0, 0, b)) = height x + b := fun x b => by
    simp [← toBox_snd_snd]
  have hzero : toBox.symm ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = (0 : EuclideanThree) :=
    map_zero toBox.symm
  have half₁ : IsCurveClass C 1 (1 / 2) V N f₁ := by
    have := h₁.half 0 (C := C) (V := V) (N := N) hτ₀ hτm
      (fun h _ => .of_forall fun t => .inl (by simp only [τ₀]; ring)) (fun h hh => ?_)
      (fun x hx => by simpa [hzero] using low x hx) (fun x hx => ?_) (fun x hx => ?_)
    · simpa [hzero] using this
    · filter_upwards [Iio_mem_nhds (show h + 0 < 1 / 2 + 1 / 40 by linarith [hh.2])] with t ht₀
      rcases lt_or_ge t (1 / 2 - 1 / 80) with ht | ht
      · left
        simp only [τm, κ, st, Real.smoothTransition.one]
        rw [hσeq _ (by rw [abs_of_nonpos (by linarith)]; linarith), abs_of_nonpos (by linarith)]
        ring
      · right
        refine ⟨?_, by linarith⟩
        have := hσle (t - 1 / 2)
        have : |t - 1 / 2| ≤ 1 / 40 :=
          abs_le.2 ⟨by linarith, by linarith [mem_Iio.1 ht₀]⟩
        simp only [τm, κ, st, Real.smoothTransition.one]
        linarith
    · simpa [hzero] using cen x ⟨hx.1, by linarith [hx.2]⟩
    · obtain ⟨g, g'⟩ := given x (.inl hx)
      have hy : height (boxScale 1 2 x) ∈ Ioo (1 / 9 : ℝ) (8 / 9) := by
        rw [← toBox_snd_snd, toBox_boxScale, toBox_snd_snd]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hback : boxScale 1 (1 / 2) (boxScale 1 2 x) = x := by
        rw [boxScale_boxScale]; norm_num [boxScale_one_one]
      have hl := hlow (boxScale 1 2 x) hy
      simp only [hback] at hl
      simp only [show toBox.symm ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = (0 : EuclideanThree) from
        map_zero toBox.symm, add_zero]
      refine ⟨g.trans hl.1.symm, fun h => ?_⟩
      rw [(g' (hl.1.1 h)).1, (g' (hl.1.1 h)).2]
      exact hl.2 h
  have half₂ : IsCurveClass ((· + toBox.symm (0, 0, 1 / 2)) ⁻¹' C) 1 (1 / 2)
      (fun x => V (x + toBox.symm (0, 0, 1 / 2))) (fun x => N (x + toBox.symm (0, 0, 1 / 2)))
      f₂ := by
    refine h₂.half (1 / 2) (C := C) (V := V) (N := N) hτm hτ₂ (fun h hh => ?_)
      (fun h _ => .of_forall fun t => .inl (by simp only [τ₂]; ring)) (fun x hx => ?_)
      (fun x hx => ?_) (fun x hx => ?_)
    · filter_upwards [Ioi_mem_nhds (show 1 / 2 - 1 / 40 < h + 1 / 2 by linarith [hh.1])]
        with t ht₀
      rcases lt_or_ge (1 / 2 + 1 / 80) t with ht | ht
      · left
        simp only [τm, κ, st, Real.smoothTransition.one]
        rw [hσeq _ (by rw [abs_of_nonneg (by linarith)]; linarith), abs_of_nonneg (by linarith)]
        ring
      · right
        refine ⟨?_, by linarith⟩
        have := hσle (t - 1 / 2)
        have : |t - 1 / 2| ≤ 1 / 40 :=
          abs_le.2 ⟨by linarith [mem_Ioi.1 ht₀], by linarith⟩
        simp only [τm, κ, st, Real.smoothTransition.one]
        linarith
    · simpa [hlift] using cen (x + toBox.symm (0, 0, 1 / 2))
        (by rw [hlift]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    · simpa [hlift] using high (x + toBox.symm (0, 0, 1 / 2))
        (by rw [hlift]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    · obtain ⟨g, g'⟩ := given (x + toBox.symm (0, 0, 1 / 2))
        (.inr (by rw [hlift]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩))
      have hy : height (boxScale 1 2 x) ∈ Ioo (1 / 9 : ℝ) (8 / 9) := by
        rw [← toBox_snd_snd, toBox_boxScale, toBox_snd_snd]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hback : boxScale 1 (1 / 2) (boxScale 1 2 x) = x := by
        rw [boxScale_boxScale]; norm_num [boxScale_one_one]
      have hl := hupp (boxScale 1 2 x) hy
      simp only [hback] at hl
      refine ⟨g.trans hl.1.symm, fun h => ?_⟩
      rw [(g' (hl.1.1 h)).1, (g' (hl.1.1 h)).2]
      exact hl.2 h
  refine IsCurveClass.eq_comp (C := C) (W := 1) (H₁ := 1 / 2) (H₂ := 1 / 2) (v := V) (ν := N)
    (by rw [add_halves]; exact hCf) (fun x hx hh => ?_) (by rw [add_halves]; exact hf1) half₁ half₂
  obtain ⟨e, e'⟩ := cen x (by rw [hh]; constructor <;> norm_num)
  obtain ⟨i, hi⟩ := e.1 hx
  obtain ⟨e1, e2⟩ := e' i hi
  have hle : τm (height x, 1) ≤ 0 := by
    simp [τm, κ, st, hh, hσ0]
  constructor
  · rw [e2, EndMoves.normalVector, (S₁.comap_standard hτm i hle).2, ← toBox_endVector,
      toBox.symm_apply_apply]
  · rw [e1, S₁.height_velocity hτm]
    exact P₁.speed_ne i

end IsEndsClass

end HigherFusion.Ribbon

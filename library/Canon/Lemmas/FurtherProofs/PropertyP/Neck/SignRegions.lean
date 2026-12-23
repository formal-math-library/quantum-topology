/-
Where the flat connections with given signs turn about one axis.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.TripleProduct

/-!
# The regions of the model

The flat connection with given signs turns about one axis, but for the part of the lower sheet where
the lower turn takes place.

## Main results

* `FurtherProofs.PropertyP.exists_smul_low_eq`: where the triple product vanishes.
-/

open scoped ContDiff Manifold Quaternion Topology RealInnerProductSpace
open Set Manifold Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

section Form

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → ℍ[ℝ]} {W : Set F} {x : F}
  {T : ℍ[ℝ]}

/-- The form of a parallel frame. -/
theorem IsFrameAlong.eq_frameForm {α : F → F →L[ℝ] ℍ[ℝ]}
    (h : IsFrameAlong (ContinuousLinearMap.id ℝ F) α W g) (hx : x ∈ W) : α x = frameForm g x := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := h.fderiv_eq x v hx
  rw [ContinuousLinearMap.id_apply] at h1
  rw [frameForm_apply, h1, neg_mul, neg_neg, mul_assoc, Quaternion.self_mul_star,
    Quaternion.normSq_eq_norm_mul_self, h.norm_eq_one x hx]
  simp

/-- Where a frame turns about one axis, the triple products of its form vanish. -/
theorem inner_frameForm_eq_zero (hT : T.re = 0) (h1 : ‖T‖ = 1) (hd : DifferentiableAt ℝ g x)
    (hg : ∀ᶠ y in 𝓝 x, g y * T = T * g y) (hr : ∀ v, (frameForm g x v).re = 0) (u v w : F) :
    ⟪frameForm g x u, frameForm g x v * frameForm g x w⟫ = 0 := by
  have h2 : ∀ v, fderiv ℝ g x v * T = T * fderiv ℝ g x v := fun v => by
    have h3 := ((hd.hasFDerivAt.mul_const' T).congr_of_eventuallyEq
      (hg.mono fun y hy => hy.symm)).unique (hd.hasFDerivAt.const_mul T)
    exact DFunLike.congr_fun h3 v
  have h3 : star (g x) * T = T * star (g x) := by
    have h4 := congrArg star hg.self_of_nhds
    rw [star_mul, star_mul, Quaternion.star_eq_neg.2 hT, neg_mul, mul_neg, neg_inj] at h4
    exact h4.symm
  have h4 : ∀ v, frameForm g x v = ⟪frameForm g x v, T⟫ • T := fun v =>
    eq_smul_of_mul_comm hT h1 (hr v) (by
      rw [frameForm_apply, neg_mul, mul_neg, mul_assoc, h3, ← mul_assoc, h2, mul_assoc])
  refine inner_mul_eq_zero (hr u) (hr v) (hr w) ?_
  rw [h4 v, h4 w, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm]

end Form

section Model

variable {T V : ℍ[ℝ]} {s : Fin 3 → ℤˣ} {x : ℝ × ℂ}

theorem upperTurn_mul_comm (x : ℝ × ℂ) : upperTurn T s x * T = T * upperTurn T s x := by
  simp [upperTurn, turnTowards, add_mul, mul_add]

/-- Off the turn the function on the lower sheet is a sign. -/
theorem lowerTurn_mul_comm {m : ℤ} (hx : |x.2.re - m| ≤ 3 / 8) :
    lowerTurn T V s x * T = T * lowerTurn T V s x := by
  have h1 : turns x.2.re = m := by
    have h2 := turns_add_int (x.2.re - m) m
    rwa [turns_eq_zero hx, sub_add_cancel, zero_add] at h2
  have h3 : sin (π * (signAngle (s 2) * m)) = 0 := by
    rcases Int.units_eq_one_or (s 2) with h | h
    · simp [signAngle, h]
    · rw [signAngle, if_neg (by rw [h]; decide), one_mul, mul_comm, sin_int_mul_pi]
  simp [lowerTurn, turnTowards, h1, h3]

end Model

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {G : Type*} [CommGroup G] [MulAction G N] {d d' : Fin 3 → G} {up low p : ℝ × ℂ → N}
  {e : Fin 3 → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 3 → N → ℍ[ℝ]} {s : Fin 3 → ℤˣ} {g : ℝ × ℂ → ℍ[ℝ]}
  {x : ℝ × ℂ}

/-- The triple product of a connection. -/
def tripleProduct (A : Fin 3 → N → ℍ[ℝ]) (y : N) : ℝ := ⟪A 0 y, A 1 y * A 2 y⟫

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] in
theorem tripleProduct_smul (ht : IsTwist e q) (hA : IsConnection I q A) (γ : G) (y : N) :
    tripleProduct A (γ • y) = tripleProduct A y := by
  have h1 := ht.ne_zero γ
  have h2 := inner_conj (u := (q γ)⁻¹) (by simp [ht.norm_eq_one]) (A 0 y) (A 1 y * A 2 y)
  rw [inv_inv] at h2
  rw [tripleProduct, tripleProduct, ← h2, (hA 0).2.2, (hA 1).2.2, (hA 2).2.2]
  simp [mul_assoc, h1]

/-- The triple product vanishes where a parallel frame turns about one axis. -/
theorem IsSheet.tripleProduct_eq_zero (hp : IsSheet I d p) (hA : ∀ i x, (A i x).re = 0)
    {h : Fin 3 → ℍ[ℝ]} (hg : IsGlobalFrame (q ∘ d) (formPullback he p A) h g) {T : ℍ[ℝ]}
    (hT : T.re = 0) (h1 : ‖T‖ = 1) (hx : x ∈ sheet) (hgT : ∀ᶠ y in 𝓝 x, g y * T = T * g y) :
    tripleProduct A (p x) = 0 := by
  have h2 := hg.isFrameAlong.eq_frameForm hx
  have h3 := inner_frameForm_eq_zero hT h1
    ((hg.isFrameAlong.contDiffOn.contDiffAt (isOpen_sheet.mem_nhds hx)).differentiableAt (by simp))
    hgT (fun v => by
      rw [← h2, formPullback_apply, Fin.sum_univ_three]
      simp [hA]) (sheetField I p e 0 x) (sheetField I p e 1 x) (sheetField I p e 2 x)
  rwa [← h2, hp.formPullback_sheetField hx, hp.formPullback_sheetField hx,
    hp.formPullback_sheetField hx] at h3

variable (ht : IsTwist e q) (h : IsNeckFrame he q d d' up low A s
  (fun x => upperTurn (q (d 0)) s x *
    ringTransfer (conjAction ht) d 1 (lowerTurn (q (d' 0)) (q (d' 2)) s) x)
  (fun x => ringTransfer (conjAction ht) d' 1 (upperTurn (q (d 0)) s) x *
    lowerTurn (q (d' 0)) (q (d' 2)) s x))
include ht h

/-- Where the lower turn takes place the connection is that of the turn. -/
theorem formPullback_eq_lowerTurn (hx : x ∈ sheet) (hx1 : ∀ m : ℤ, 3 / 8 ≤ |x.2.re - m|) :
    formPullback he low A x = frameForm (lowerTurn (q (d' 0)) (q (d' 2)) s) x := by
  refine (h.low.isFrameAlong.eq_frameForm hx).trans (frameForm_congr ?_)
  filter_upwards [ringTransfer_eventuallyEq (d := d') (conjAction_one ht)
    (fun _ hx => upperTurn_eq_one (T := q (d 0)) (s := s) hx)
    (le_max_of_le_left ((by norm_num : (1 : ℝ) / 4 ≤ 3 / 8).trans (hx1 (round x.2.re))))] with y hy
  rw [hy, one_mul]

variable (hN : IsGenusTwoNeck I d d' up low) (hq : IsNeckTwist q d d') (hA : IsConnection I q A)
include hN hq hA

/-- On the lower sheet the triple product vanishes off the lower turn. -/
theorem le_abs_of_tripleProduct_ne_zero (hx : x ∈ sheet) (h0 : tripleProduct A (low x) ≠ 0)
    (m : ℤ) : 3 / 8 ≤ |x.2.re - m| := by
  by_contra! hm
  refine h0 (hN.isSheet_low.tripleProduct_eq_zero (fun i => (hA i).2.1) h.low (T := q (d' 0)) ?_
    (ht.norm_eq_one _) hx ?_)
  · exact re_eq_zero_of_norm_of_mul_self (ht.norm_eq_one _)
      (mul_self_eq_neg_one_of_anticommute (ht.norm_eq_one _) (ht.ne_zero _) hq.anticommute)
  · have h1 : ∀ᶠ y : ℝ × ℂ in 𝓝 x, |y.2.re - m| < 3 / 8 :=
      (((Complex.continuous_re.comp continuous_snd).sub continuous_const).abs.tendsto x).eventually
        (gt_mem_nhds hm)
    have h2 : ∀ v, conjAction ht (d' 0) v = v ↔ v * q (d' 0) = q (d' 0) * v := fun v => by
      rw [conjAction_apply, mul_inv_eq_iff_eq_mul₀ (ht.ne_zero _), eq_comm]
    have h4 : ∀ a b v, conjAction ht (a * b) v = conjAction ht a (conjAction ht b v) :=
      fun a b v => by
        rw [map_mul]
        rfl
    filter_upwards [h1] with y hy
    have h3 := (h2 _).1 (ringTransfer_mem (ρ := conjAction ht) (d := d') (c := 1)
      (F := upperTurn (q (d 0)) s) (P := {v | conjAction ht (d' 0) v = v}) (conjAction_one ht _)
      (fun g v (hv : conjAction ht (d' 0) v = v) => by
        rw [mem_ofPred_eq, ← h4, mul_comm, h4, hv]) (fun y _ => (h2 _).2 (by
          rw [← hN.time_eq fun g x => ht.eq_one_of_smul_eq g x, upperTurn_mul_comm])) y)
    rw [mul_assoc, lowerTurn_mul_comm hy.le, ← mul_assoc, h3, mul_assoc]

/-- On the upper sheet the triple product vanishes off the ring. -/
theorem exists_low_eq_up (hx : x ∈ sheet) (h0 : tripleProduct A (up x) ≠ 0) :
    ∃ (γ : G) (x' : ℝ × ℂ), x' ∈ sheet ∧ γ • low x' = up x := by
  have hd := hN.time_eq fun g x => ht.eq_one_of_smul_eq g x
  rcases le_or_gt (1 / 4) (max |x.2.re - round x.2.re| |x.2.im - round x.2.im|) with h1 | h1
  · refine absurd (hN.isSheet_up.tripleProduct_eq_zero (fun i => (hA i).2.1) h.up (T := q (d 0)) ?_
      (ht.norm_eq_one _) hx ?_) h0
    · rw [hd]
      exact re_eq_zero_of_norm_of_mul_self (ht.norm_eq_one _)
        (mul_self_eq_neg_one_of_anticommute (ht.norm_eq_one _) (ht.ne_zero _) hq.anticommute)
    · filter_upwards [ringTransfer_eventuallyEq (d := d) (conjAction_one ht)
        (fun _ hx => lowerTurn_eq_one (T := q (d' 0)) (V := q (d' 2)) (s := s) hx) h1] with y hy
      rw [hy, mul_one, upperTurn_mul_comm]
  · generalize round x.2.re = m at h1
    generalize round x.2.im = n at h1
    have h2 : (x - latticeVector 0 m n).2 ∈ gluingRing := by
      refine mem_gluingRing_of_max_lt ?_ ?_
      · simpa [latticeVector] using hx m n
      · simpa [latticeVector] using h1
    have h3 := mem_sheet_of_mem_gluingRing h2 (x - latticeVector 0 m n).1
    refine ⟨deckElement d 0 m n, ringMap (x - latticeVector 0 m n),
      mem_sheet_of_mem_gluingRing (ringInversion_mem h2) _, ?_⟩
    have h4 := hN.isSheet_up.add_latticeVector h3 0 m n
    rw [Prod.mk.eta, sub_add_cancel] at h4
    rw [h4]
    exact congrArg _ (hN.up_eq _ _ h2).symm

/-- **The triple product vanishes** off the translates of a box of the lower sheet. -/
theorem exists_smul_low_eq {y : N} (h0 : tripleProduct A y ≠ 0) :
    ∃ (γ : G) (x : ℝ × ℂ), γ • low x = y ∧ x.1 ∈ Icc (0 : ℝ) 1 ∧
      x.2.re ∈ Icc (3 / 8 : ℝ) (5 / 8) ∧ x.2.im ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨γ, x, hx, rfl⟩ : ∃ (γ : G) (x : ℝ × ℂ), x ∈ sheet ∧ γ • low x = y := by
    obtain ⟨γ, x, hx, rfl | rfl⟩ := hN.exists_eq y
    · rw [tripleProduct_smul ht hA] at h0
      obtain ⟨γ', x', hx', h1⟩ := exists_low_eq_up ht h hN hq hA hx h0
      exact ⟨γ * γ', x', hx', by rw [mul_smul, h1]⟩
    · exact ⟨γ, x, hx, rfl⟩
  rw [tripleProduct_smul ht hA] at h0
  have h1 := le_abs_of_tripleProduct_ne_zero ht h hN hq hA hx h0
  have h2 := h1 ⌊x.2.re⌋
  have h3 := h1 (⌊x.2.re⌋ + 1)
  have h4 : ∀ r : ℝ, 0 ≤ r - ⌊r⌋ ∧ r - ⌊r⌋ ≤ 1 := fun r =>
    ⟨by linarith [Int.floor_le r], by linarith [Int.lt_floor_add_one r]⟩
  rw [abs_of_nonneg (h4 _).1] at h2
  rw [Int.cast_add, Int.cast_one, ← sub_sub, abs_of_nonpos (by linarith [(h4 x.2.re).2])] at h3
  refine ⟨γ * (deckElement d' (-⌊x.1⌋) (-⌊x.2.re⌋) (-⌊x.2.im⌋))⁻¹,
    x + latticeVector (-⌊x.1⌋) (-⌊x.2.re⌋) (-⌊x.2.im⌋), ?_, ?_, ?_, ?_⟩
  · rw [hN.isSheet_low.add_latticeVector hx, mul_smul, inv_smul_smul]
  · simpa [latticeVector, ← sub_eq_add_neg] using h4 x.1
  · have h5 : (x + latticeVector (-⌊x.1⌋) (-⌊x.2.re⌋) (-⌊x.2.im⌋)).2.re = x.2.re - ⌊x.2.re⌋ := by
      simp [latticeVector, sub_eq_add_neg]
    rw [h5]
    exact ⟨h2, by linarith⟩
  · simpa [latticeVector, ← sub_eq_add_neg] using h4 x.2.im

end FurtherProofs.PropertyP

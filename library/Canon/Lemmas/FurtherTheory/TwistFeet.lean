/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.Teichmuller.GeodesicLength
import Canon.Lemmas.FurtherTheory.PositiveCharts
import Canon.Lemmas.Teichmuller.Penner.MetricClass
import Canon.Lemmas.Teichmuller.Penner.RegionSign
import Canon.Lemmas.Teichmuller.Penner.SignedLengthUnique
import Canon.Lemmas.Teichmuller.Penner.TwistValues

/-!
# The twist of given auxiliary loops has one value

Two metrics of one point of the Teichmüller space of a punctured surface differ by an isometry
over a homeomorphism isotopic to the identity, whose lift commutes with the deck group.  In the
coordinates along the two axes it is a dilation, possibly after the reflection in the axis.  So
the deck transformations of two loops with a twist have feet on opposite sides in every metric of
the point, and the difference of their heights is that twist.  Hence a function is the twist angle
as soon as its length is one of the values at every point.  Since the length of the curve is
positive wherever there is a twist, every choice of values is the length of one angle.

## Main statements

* `Teichmuller.FurtherTheory.exists_feet_of_deck`: the feet in another metric of the point.
* `Teichmuller.FurtherTheory.auxiliaryTwists_eq`: one point, one value.
* `Teichmuller.FurtherTheory.lengthFunction_pos`, `Teichmuller.FurtherTheory.exists_twistLength_eq`:
  where there is a twist, the curve has positive length, so twists are lengths of angles.
* `Teichmuller.FurtherTheory.IsTwistAngle.of_mem`,
  `Teichmuller.FurtherTheory.IsOrientedTwistFunction.of_mem`: one value at
  each point is enough.
* `Teichmuller.FurtherTheory.IsTwistAngle.unique`: at most one twist of given loops.
-/

open UpperHalfPlane Topology Filter Set
open scoped MatrixGroups

noncomputable section

namespace Teichmuller.FurtherTheory

/-- A matrix that acts as a dilation is diagonal, with entries in the ratio of the factor. -/
theorem entries_of_smul_eq_mul {δ : SL(2, ℝ)} {L : ℝ}
    (h : ∀ w : ℍ, ((δ • w : ℍ) : ℂ) = (Real.exp L : ℂ) * w) :
    δ 0 1 = 0 ∧ δ 1 0 = 0 ∧ δ 0 0 = Real.exp L * δ 1 1 := by
  have hd : ∀ w : ℍ, δ • w = dil (L / 2) • w := fun w => UpperHalfPlane.ext (by
    rw [h, dil_smul_coe, mul_div_cancel₀ _ two_ne_zero]
    try simp)
  have e : Real.exp L * Real.exp (-(L / 2)) = Real.exp (L / 2) := by
    rw [← Real.exp_add]; ring_nf
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ∀ i j, δ i j = s * dil (L / 2) i j := by
    rcases eq_or_eq_neg_of_forall_smul hd with e | e
    exacts [⟨1, fun i j => by rw [e, one_mul]⟩, ⟨-1, fun i j => by rw [e, neg_one_mul]; simp⟩]
  refine ⟨by simp [hs, dil], by simp [hs, dil], ?_⟩
  rw [hs, hs]
  simp only [dil, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [← e]
  ring

/-- A matrix that carries one dilation to another is diagonal. -/
theorem diagonal_of_intertwine {A δ δ' : SL(2, ℝ)} {e e' : ℝ} (he : 1 < e) (he' : 1 < e')
    (hδ : δ 0 1 = 0 ∧ δ 1 0 = 0 ∧ δ 0 0 = e * δ 1 1)
    (hδ' : δ' 0 1 = 0 ∧ δ' 1 0 = 0 ∧ δ' 0 0 = e' * δ' 1 1)
    (h : ∀ w : ℍ, (A * δ') • w = (δ * A) • w) : A 0 1 = 0 ∧ A 1 0 = 0 := by
  obtain ⟨h01, h10, h00⟩ := hδ
  obtain ⟨h01', h10', h00'⟩ := hδ'
  have hd : δ 1 1 ≠ 0 := fun hz => by
    have := sl2_det δ
    rw [h00, h10, hz] at this
    simp at this
  obtain ⟨s, hs, hA⟩ : ∃ s : ℝ, s ≠ 0 ∧ ∀ i j, (A * δ') i j = s * (δ * A) i j := by
    rcases eq_or_eq_neg_of_forall_smul h with e | e
    exacts [⟨1, one_ne_zero, fun i j => by rw [e, one_mul]⟩,
      ⟨-1, by norm_num, fun i j => by rw [e, neg_one_mul]; simp⟩]
  have h0 := hA 0 0
  have h1 := hA 0 1
  have h2 := hA 1 0
  have h3 := hA 1 1
  simp [Matrix.mul_apply, h01, h10, h01', h10', h00, h00'] at h0 h1 h2 h3
  have hdet := sl2_det A
  by_cases ha : A 0 0 = 0
  · exfalso
    rw [ha] at hdet
    have hb : A 0 1 ≠ 0 := fun hz => by rw [hz] at hdet; simp at hdet
    have hc : A 1 0 ≠ 0 := fun hz => by rw [hz] at hdet; simp at hdet
    have k1 : δ' 1 1 = s * (e * δ 1 1) := mul_left_cancel₀ hb (by linear_combination h1)
    have k2 : e' * δ' 1 1 = s * δ 1 1 := mul_left_cancel₀ hc (by linear_combination h2)
    rw [k1] at k2
    have : e' * e = 1 := mul_left_cancel₀ (mul_ne_zero hs hd) (by linear_combination k2)
    nlinarith
  · have k0 : e' * δ' 1 1 = s * (e * δ 1 1) := mul_left_cancel₀ ha (by linear_combination h0)
    have hc : A 1 0 = 0 := by
      by_contra hc
      have k2 : e' * δ' 1 1 = s * δ 1 1 := mul_left_cancel₀ hc (by linear_combination h2)
      have : e = 1 := mul_left_cancel₀ (mul_ne_zero hs hd) (by linear_combination k2 - k0)
      linarith
    refine ⟨?_, hc⟩
    by_contra hb
    have hd' : A 1 1 ≠ 0 := fun hz => by rw [hc, hz] at hdet; simp at hdet
    have k1 : δ' 1 1 = s * (e * δ 1 1) := mul_left_cancel₀ hb (by linear_combination h1)
    have k3 : δ' 1 1 = s * δ 1 1 := mul_left_cancel₀ hd' (by linear_combination h3)
    have : e = 1 := mul_left_cancel₀ (mul_ne_zero hs hd) (by linear_combination k3 - k1)
    linarith

/-- A diagonal matrix moves the foot by the square of its entry and keeps the side; after the
reflection in the axis the side is the other one. -/
theorem foot_of_intertwine {A δ N : SL(2, ℝ)} (hA : A 0 1 = 0 ∧ A 1 0 = 0)
    (h : ∀ w : ℍ, (A * N) • w = (δ * A) • w) {ε : ℝ} {R : {R : ℝ // 0 < R}}
    (hδ : IsFootOf δ ε R) :
    0 < ε * (N 1 0 * (N 0 0 - N 1 1)) ∧
      N 1 0 * ((R : ℝ) * A 1 1 ^ 2) ^ 2 = -N 0 1 := by
  obtain ⟨hf, hsign⟩ := hδ
  have had : A 0 0 * A 1 1 = 1 := by
    have := sl2_det A
    rw [hA.1, hA.2] at this
    simpa using this
  have hd : A 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one had
  obtain ⟨s, hs, hA'⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ i j, (δ * A) i j = s * (A * N) i j := by
    rcases eq_or_eq_neg_of_forall_smul h with e | e
    exacts [⟨1, one_pow 2, fun i j => by rw [e, one_mul]⟩,
      ⟨-1, by norm_num, fun i j => by rw [e, neg_one_mul]; simp⟩]
  have h0 := hA' 0 0
  have h1 := hA' 0 1
  have h2 := hA' 1 0
  have h3 := hA' 1 1
  simp [Matrix.mul_apply, hA.1, hA.2] at h0 h1 h2 h3
  have e0 : δ 0 0 = s * N 0 0 := by linear_combination A 1 1 * h0 + (s * N 0 0 - δ 0 0) * had
  have e3 : δ 1 1 = s * N 1 1 := by linear_combination A 0 0 * h3 + (s * N 1 1 - δ 1 1) * had
  have e2 : δ 1 0 = s * A 1 1 ^ 2 * N 1 0 := by linear_combination A 1 1 * h2 - δ 1 0 * had
  have e1 : A 1 1 ^ 2 * δ 0 1 = s * N 0 1 := by
    linear_combination A 1 1 * h1 + s * N 0 1 * had
  refine ⟨?_, ?_⟩
  · rw [e0, e2, e3] at hsign
    have he : ε * (s * A 1 1 ^ 2 * N 1 0 * (s * N 0 0 - s * N 1 1)) =
        A 1 1 ^ 2 * (ε * (N 1 0 * (N 0 0 - N 1 1))) * s ^ 2 := by ring
    rw [he, hs, mul_one] at hsign
    exact pos_of_mul_pos_right hsign (sq_nonneg _)
  · rw [e2] at hf
    have hs0 : s ≠ 0 := fun hz => by simp [hz] at hs
    exact mul_left_cancel₀ hs0 (by linear_combination A 1 1 ^ 2 * hf - e1)

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {κ : Type*}
  {c : κ → C(Circle, S)} {i : κ} {aR aL : C(Circle, S)}

/-- **The feet in another metric of the point**: if loops have the twist `t` in one metric, then in
any coordinate along a lift of the curve in another metric their deck transformations have feet on
opposite sides, displaced by `t`; they keep their sides unless `φ` is a reflection. -/
theorem exists_feet_of_deck {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) {p p' : ℍ → S}
    (hp : IsFiniteAreaUniformization p) {h : S ≃ₜ S} {φ : ℍ ≃ᵢ ℍ}
    (hφ : h.IsotopicB (Homeomorph.refl S) ∧ h ∘ p = p' ∘ φ) {t : ℝ}
    (ht : t ∈ auxiliaryTwists ι p c i aR aL) {a' : SL(2, ℝ)} {z' : ℍ} {δ₀' δr' δl' : SL(2, ℝ)}
    {L' : ℝ} (hL' : 0 < L') (hδ₀' : IsDeckOfLoop (fun w => p' (a' • w)) (c i) z' δ₀')
    (hdil' : ∀ w : ℍ, ((δ₀' • w : ℍ) : ℂ) = (Real.exp L' : ℂ) * w)
    (hr' : IsDeckOfLoop (fun w => p' (a' • w)) aR z' δr')
    (hl' : IsDeckOfLoop (fun w => p' (a' • w)) aL z' δl') :
    ∃ (ε : ℝ) (Rr' Rl' : {R : ℝ // 0 < R}),
      (ε = 1 ∨ ε = -1 ∧ ∃ B : SL(2, ℝ), ∀ w, φ.symm (a' • w) = B • mirror w) ∧
        IsFootOf δr' ε Rr' ∧ IsFootOf δl' (-ε) Rl' ∧ t = Real.log Rl' - Real.log Rr' := by
  obtain ⟨Δ, hΔ⟩ := hp.1
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hΔ.2.1 hΔ.2.2.1 hΔ.2.2.2
  obtain ⟨F, hF, hFcomm, -⟩ := hΔ.exists_lift_of_isotopicB hS hφ.1
  obtain ⟨γ, -, a, z, -, ⟨δ₀, L, hL, hδ₀, hdil⟩, δr, δl, Rr, Rl, hr, hrf, hl, hlf, -, -, rfl⟩ := ht
  set u : ℍ → ℍ := fun w => φ.symm (a' • w) with hu
  have hq : ∀ w, p' (a' • w) = h (p (u w)) := fun w => by
    have e := congrFun hφ.2 (u w)
    simp only [Function.comp_apply, hu, φ.apply_symm_apply] at e
    exact e.symm
  have huc : Continuous u := φ.symm.continuous.comp (continuous_const_smul a')
  -- the lifts of the base point of the curve
  obtain ⟨l₀, hl₀, -, hl₀'⟩ := hδ₀.2
  obtain ⟨m₀, hm₀, -, hm₀'⟩ := hδ₀'.2
  have hz : p (a • z) = c i 1 := by
    have e := hl₀' 0
    rwa [hl₀, mul_zero, Circle.exp_zero] at e
  have hz' : p (F (u z')) = c i 1 := by
    have e := hm₀' 0
    rw [hm₀, mul_zero, Circle.exp_zero] at e
    rwa [hF, ← hq]
  obtain ⟨σ, hσ, hσz⟩ := (hΔ.2.2.2 _ _).1 (hz.trans hz'.symm)
  set K : ℍ → ℍ := fun w => (σ * a)⁻¹ • u w with hK
  have hKiso : Isometry K :=
    (isometry_smul ℍ (σ * a)⁻¹).comp (φ.symm.isometry.comp (isometry_smul ℍ a'))
  -- the deck elements of one loop correspond
  have key : ∀ {d : C(Circle, S)} {δ δ' : SL(2, ℝ)},
      IsDeckOfLoop (fun w => p (a • w)) d z δ → IsDeckOfLoop (fun w => p' (a' • w)) d z' δ' →
      ∀ w, K (δ' • w) = δ • K w := by
    rintro d δ δ' ⟨hδ, l, hl0, hl1, hld⟩ ⟨hδ', m, hm0, hm1, hmd⟩
    have hlift : (fun s => (σ * a) • l s) = fun s => F (u (m s)) := by
      refine cov.eq_of_comp_eq ((continuous_const_smul _).comp l.continuous)
        (F.continuous.comp (huc.comp m.continuous)) (funext fun s => ?_) 0 ?_
      · simp only [Function.comp_apply, hF, mul_smul, hΔ.apply_smul hσ]
        rw [← hq]
        exact (hld s).trans (hmd s).symm
      · simp only [hl0, hm0, mul_smul, hσz]
    have h1 := congrFun hlift 1
    simp only [hl1, hm1] at h1
    set D : ℍ → ℍ := fun x => u (δ' • a'⁻¹ • φ x) with hD
    have hDp : ∀ x, p (D x) = p x := fun x => h.injective (by
      rw [hD, ← hq]
      exact (hδ' _).trans ((hq _).trans (by simp [hu])))
    obtain ⟨ε, hε, hεx⟩ := (hΔ.2.2.2 (u z') (D (u z'))).1 (hDp _).symm
    have hDε : D = fun x : ℍ => ε • x := cov.eq_of_comp_eq
      (huc.comp ((continuous_const_smul δ').comp ((continuous_const_smul a'⁻¹).comp φ.continuous)))
      (continuous_const_smul ε)
      (funext fun x : ℍ => (hDp x).trans (hΔ.apply_smul hε x).symm) (u z') hεx.symm
    have hηε : (fun x : ℍ => (σ * a) • δ • (σ * a)⁻¹ • x) = fun x : ℍ => ε • x := by
      refine cov.eq_of_comp_eq ((continuous_const_smul _).comp
        ((continuous_const_smul _).comp (continuous_const_smul _))) (continuous_const_smul ε)
        (funext fun x => ?_) (F (u z')) ?_
      · simp only [Function.comp_apply, mul_smul, hΔ.apply_smul hσ, hΔ.apply_smul hε]
        have hδa : ∀ w, p (a • δ • w) = p (a • w) := hδ
        rw [hδa, ← hΔ.apply_smul hσ (a • (σ * a)⁻¹ • x), ← mul_smul σ a, smul_inv_smul]
      · have e1 : (σ * a)⁻¹ • F (u z') = z := by rw [inv_smul_eq_iff, mul_smul, hσz]
        have e2 : D (u z') = u (δ' • z') := by simp [hD, hu]
        rw [e1, ← hFcomm ε hε, hεx, e2]
        exact h1
    intro w
    have e := congrFun hDε (u w)
    simp only [hD, hu, φ.apply_symm_apply, inv_smul_smul] at e
    rw [hK]
    show (σ * a)⁻¹ • φ.symm (a' • δ' • w) = δ • (σ * a)⁻¹ • φ.symm (a' • w)
    rw [e, ← congrFun hηε, inv_smul_smul]
  have k₀ := key hδ₀ hδ₀'
  have kr := key hr hr'
  have kl := key hl hl'
  have hden := entries_of_smul_eq_mul hdil
  have hden' := entries_of_smul_eq_mul hdil'
  obtain ⟨A, hA⟩ := exists_eq_smul_or_smul_mirror hKiso
  -- the dilation moves both feet by one factor
  have main : ∀ {σ : SL(2, ℝ) → SL(2, ℝ)} {ε : ℝ},
      (∀ w : ℍ, (A * σ δ₀') • w = (δ₀ * A) • w) → (∀ w : ℍ, (A * σ δr') • w = (δr * A) • w) →
      (∀ w : ℍ, (A * σ δl') • w = (δl * A) • w) →
      σ δ₀' 0 1 = 0 ∧ σ δ₀' 1 0 = 0 ∧ σ δ₀' 0 0 = Real.exp L' * σ δ₀' 1 1 →
      (∀ (δ : SL(2, ℝ)) (e : ℝ) (R : {R : ℝ // 0 < R}), IsFootOf (σ δ) e R →
        IsFootOf δ (ε * e) R) →
      ∃ Rr' Rl' : {R : ℝ // 0 < R}, IsFootOf δr' ε Rr' ∧ IsFootOf δl' (-ε) Rl' ∧
        Real.log Rl - Real.log Rr = Real.log Rl' - Real.log Rr' := by
    intro σ ε c₀ cr cl hd hback
    have hdiag := diagonal_of_intertwine (Real.one_lt_exp_iff.2 hL) (Real.one_lt_exp_iff.2 hL')
      hden hd c₀
    have hA1 : A 1 1 ≠ 0 := fun hz => by
      have := sl2_det A
      rw [hdiag.2, hz] at this
      simp at this
    let mv : {R : ℝ // 0 < R} → {R : ℝ // 0 < R} := fun R =>
      ⟨(R : ℝ) * A 1 1 ^ 2, mul_pos R.2 (pow_two_pos_of_ne_zero hA1)⟩
    have hlog : ∀ R : {R : ℝ // 0 < R},
        Real.log (mv R : ℝ) = Real.log R + 2 * Real.log (A 1 1) := fun R => by
      rw [show (mv R : ℝ) = R * A 1 1 ^ 2 from rfl, Real.log_mul R.2.ne' (pow_ne_zero 2 hA1),
        Real.log_pow, Nat.cast_ofNat]
    have foot : ∀ {δ δ' : SL(2, ℝ)} {e : ℝ} {R : {R : ℝ // 0 < R}},
        (∀ w : ℍ, (A * σ δ') • w = (δ * A) • w) → IsFootOf δ e R →
        IsFootOf δ' (ε * e) (mv R) := by
      intro δ δ' e R k hf
      obtain ⟨hs, he⟩ := foot_of_intertwine hdiag k hf
      exact hback _ _ _ ⟨he, hs⟩
    refine ⟨mv Rr, mv Rl, by simpa using foot cr hrf, by simpa using foot cl hlf, ?_⟩
    rw [hlog, hlog]
    ring
  rcases hA with hA | hA
  · -- the same orientation
    have conj : ∀ {δ δ' : SL(2, ℝ)}, (∀ w, K (δ' • w) = δ • K w) →
        ∀ w : ℍ, (A * δ') • w = (δ * A) • w := fun k w => by
      rw [mul_smul, mul_smul, ← hA, ← hA, k]
    obtain ⟨R₁, R₂, h₁, h₂, h₃⟩ := main (σ := id) (ε := 1) (conj k₀) (conj kr) (conj kl) hden'
      fun δ e R h => by simpa using h
    exact ⟨1, R₁, R₂, Or.inl rfl, h₁, h₂, h₃⟩
  · -- the reflection exchanges the sides
    have conj : ∀ {δ δ' : SL(2, ℝ)}, (∀ w, K (δ' • w) = δ • K w) →
        ∀ w : ℍ, (A * mirrorConj δ') • w = (δ * A) • w := fun {δ δ'} k w => by
      have e := k (mirror w)
      rw [hA, hA, mirror_smul, mirror_mirror] at e
      rw [mul_smul, mul_smul, e]
    obtain ⟨R₁, R₂, h₁, h₂, h₃⟩ := main (σ := mirrorConj) (ε := -1) (conj k₀) (conj kr) (conj kl)
      (by simpa [mirrorConj] using hden') fun δ e R h => by
        obtain ⟨h1, h2⟩ := h
        simp [mirrorConj] at h1 h2
        exact ⟨by linarith, by linarith⟩
    exact ⟨-1, R₁, R₂, Or.inr ⟨rfl, σ * a * A, fun w => by
      rw [mul_smul, ← hA, hK, smul_inv_smul]⟩, h₁, h₂, h₃⟩

omit [TopologicalSpace S] [TopologicalSpace Sbar] in
/-- A matrix has at most one foot. -/
theorem foot_unique {δ : SL(2, ℝ)} {ε ε' : ℝ} {R R' : {R : ℝ // 0 < R}} (h : IsFootOf δ ε R)
    (h' : IsFootOf δ ε' R') : R = R' := by
  have h10 : δ 1 0 ≠ 0 := fun hz => by simpa [hz] using h.2
  exact Subtype.ext ((pow_left_inj₀ R.2.le R'.2.le two_ne_zero).1
    (mul_left_cancel₀ h10 (h.1.trans h'.1.symm)))

/-- **One point, one twist**: the twists of given loops in two metrics of one point agree. -/
theorem auxiliaryTwists_eq {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) {p p' : ℍ → S}
    {hp : IsFiniteAreaUniformization p} {hp' : IsFiniteAreaUniformization p'}
    (hmk : FiniteAreaSpace.mk p hp = FiniteAreaSpace.mk p' hp') {t t' : ℝ}
    (ht : t ∈ auxiliaryTwists ι p c i aR aL) (ht' : t' ∈ auxiliaryTwists ι p' c i aR aL) :
    t = t' := by
  obtain ⟨γ', -, a', z', -, ⟨δ₀', L', hL', hδ₀', hdil'⟩, δr', δl', Rr', Rl', hr', hrf', hl', hlf',
    -, -, rfl⟩ := ht'
  obtain ⟨_, _, hφ⟩ := FiniteAreaSpace.mk_eq_mk_iff.1 hmk
  obtain ⟨ε, R₁, R₂, -, h₁, h₂, rfl⟩ := exists_feet_of_deck hS hp hφ ht hL' hδ₀' hdil' hr' hl'
  rw [foot_unique h₁ hrf', foot_unique h₂ hlf']

/-- Where loops have a twist along a curve, the curve has positive length. -/
theorem lengthFunction_pos {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) {p : ℍ → S}
    {hp : IsFiniteAreaUniformization p} {t : ℝ} (ht : t ∈ auxiliaryTwists ι p c i aR aL) :
    0 < FiniteAreaSpace.lengthFunction (c i) (FiniteAreaSpace.mk p hp) := by
  have : T2Space S := hS.isOfType.t2Space
  obtain ⟨γ, hγ, -⟩ := ht
  obtain ⟨hc, a, L, hL, h⟩ := hγ i
  have hline : Isometry fun s : ℝ => a • radialPoint ⟨Real.exp s, Real.exp_pos s⟩ 0 := by
    refine (isometry_smul ℍ a).comp ?_
    convert isometry_vertical_line 0 using 2 with s
    simp [radialPoint]
  rw [Checks.GeodesicLength.lengthFunction_eq hp hc hline hL fun s => (h s).symm]
  exact hL

/-- **Twists are lengths of angles**: a function that takes at every point a twist of given loops
is the length of an angle. -/
theorem exists_twistLength_eq {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n)
    {t : FiniteAreaSpace S → ℝ}
    (h : ∀ x, ∃ p hp, FiniteAreaSpace.mk p hp = x ∧ t x ∈ auxiliaryTwists ι p c i aR aL) :
    ∃ τ : FiniteAreaSpace S → ℝ, twistLength (c i) τ = t := by
  refine ⟨fun x => 2 * Real.pi * t x / FiniteAreaSpace.lengthFunction (c i) x, funext fun x => ?_⟩
  obtain ⟨p, hp, rfl, ht⟩ := h x
  have hpos := lengthFunction_pos (hp := hp) hS ht
  rw [twistLength]
  field_simp

/-- The value of a twist angle, as a length, is a twist in some metric of the point. -/
theorem IsTwistAngle.exists_mem {τ : FiniteAreaSpace S → ℝ}
    (h : IsTwistAngle ι c i aR aL τ) (x : FiniteAreaSpace S) :
    ∃ p hp, FiniteAreaSpace.mk p hp = x ∧
      twistLength (c i) τ x ∈ auxiliaryTwists ι p c i aR aL :=
  (h.2.2.2 x).superset rfl

/-- **One value suffices**: a function whose length is a twist in some metric of every point is the
twist angle. -/
theorem IsTwistAngle.of_mem {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n)
    (hc : IsPantsSystem c) {A : Set S} (hA : IsSeamSystem c A) (hR : IsHalfSeam c i A aR)
    (hL : IsHalfSeam c i A aL) {τ : FiniteAreaSpace S → ℝ}
    (h : ∀ x, ∃ p hp, FiniteAreaSpace.mk p hp = x ∧
      twistLength (c i) τ x ∈ auxiliaryTwists ι p c i aR aL) :
    IsTwistAngle ι c i aR aL τ := by
  refine ⟨hc, ⟨g, n, hS⟩, ⟨A, hA, hR, hL⟩, fun x => ?_⟩
  obtain ⟨p, hp, hpx, ht⟩ := h x
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨p, hp, hpx, ht⟩, ?_⟩
  rintro s ⟨p', hp', hpx', hs⟩
  exact auxiliaryTwists_eq hS (hpx'.trans hpx.symm) hs ht

/-- At most one function is the twist of given loops. -/
theorem IsTwistAngle.unique {τ τ' : FiniteAreaSpace S → ℝ}
    (h : IsTwistAngle ι c i aR aL τ) (h' : IsTwistAngle ι c i aR aL τ') : τ = τ' := by
  obtain ⟨g, n, hS⟩ := h.2.1
  funext x
  have e : twistLength (c i) τ x = twistLength (c i) τ' x :=
    Set.singleton_injective ((h.2.2.2 x).symm.trans (h'.2.2.2 x))
  obtain ⟨p, hp, rfl, ht⟩ := exists_mem h x
  exact mul_left_cancel₀ (lengthFunction_pos (hp := hp) hS ht).ne'
    ((div_left_inj' Real.two_pi_pos.ne').1 e)

variable {F E : Type*} {T : Surface.IdealTriangulation S F E}

/-- The twist coordinate of an oriented surface is the twist angle of the two halves. -/
theorem IsOrientedTwistFunction.isTwistAngle {o : Set (OpenPartialHomeomorph S ℂ)}
    {τ : FiniteAreaSpace S → ℝ} (h : IsOrientedTwistFunction ι o c i aR aL τ) :
    IsTwistAngle ι c i aR aL τ :=
  let ⟨hc, ⟨_, _, hS⟩, _, ⟨_, hA, hR, hL⟩, h⟩ := h
  IsTwistAngle.of_mem hS hc hA hR hL fun x =>
    let ⟨p, hp, hpx, _, ht⟩ := (h x).superset rfl
    ⟨p, hp, hpx, ht⟩

/-- The value of an oriented twist function, as a length, is a twist in some metric of the point
that keeps the orientation. -/
theorem IsOrientedTwistFunction.exists_mem {τ : FiniteAreaSpace S → ℝ}
    (h : IsOrientedTwistFunction ι T c i aR aL τ) (x : FiniteAreaSpace S) :
    ∃ p hp, FiniteAreaSpace.mk p hp = x ∧ PreservesFaceOrder T p ∧
      twistLength (c i) τ x ∈ auxiliaryTwists ι p c i aR aL :=
  let ⟨_, _, hS⟩ := h.2.1
  let ⟨p, hp, hpx, hop, ht⟩ := (h.2.2.2.2 x).superset rfl
  ⟨p, hp, hpx, (FurtherTheory.preservesFaceOrder_iff hS T hp).2 hop, ht⟩

/-- One value in an orientation-keeping metric of every point suffices. -/
theorem IsOrientedTwistFunction.of_mem {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n)
    (hc : IsPantsSystem c) {A : Set S} (hA : IsSeamSystem c A) (hR : IsHalfSeam c i A aR)
    (hL : IsHalfSeam c i A aL) {τ : FiniteAreaSpace S → ℝ}
    (h : ∀ x, ∃ p hp, FiniteAreaSpace.mk p hp = x ∧ PreservesFaceOrder T p ∧
      twistLength (c i) τ x ∈ auxiliaryTwists ι p c i aR aL) :
    IsOrientedTwistFunction ι T c i aR aL τ := by
  refine ⟨hc, ⟨g, n, hS⟩, FurtherTheory.isOrientedAtlas_positiveCharts hS T, ⟨A, hA, hR, hL⟩,
    fun x => ?_⟩
  obtain ⟨p, hp, hpx, hT, ht⟩ := h x
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨p, hp, hpx,
    (FurtherTheory.preservesFaceOrder_iff hS T hp).1 hT, ht⟩, fun s ⟨p', hp', hpx', _, hs⟩ => ?_⟩
  exact auxiliaryTwists_eq hS (hpx'.trans hpx.symm) hs ht

/-- Half seams with a twist in an orientation-keeping metric of every point have a twist
function. -/
theorem exists_isOrientedTwistFunction {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n)
    (hc : IsPantsSystem c) {A : Set S} (hA : IsSeamSystem c A) (hR : IsHalfSeam c i A aR)
    (hL : IsHalfSeam c i A aL)
    (h : ∀ x, ∃ p hp, FiniteAreaSpace.mk p hp = x ∧ PreservesFaceOrder T p ∧
      (auxiliaryTwists ι p c i aR aL).Nonempty) :
    ∃ τ : FiniteAreaSpace S → ℝ, IsOrientedTwistFunction ι T c i aR aL τ := by
  choose p hp hpx hord t ht using h
  obtain ⟨τ, hτ⟩ := exists_twistLength_eq hS fun x => ⟨p x, hp x, hpx x, ht x⟩
  exact ⟨τ, IsOrientedTwistFunction.of_mem hS hc hA hR hL fun x =>
    ⟨p x, hp x, hpx x, hord x, hτ ▸ ht x⟩⟩

/-- A twist coordinate in the orientation of the triangulation is, as a length, a displacement
between seam feet in that orientation. -/
theorem IsOrientedTwistFunction.mem_twistValues {τ : FiniteAreaSpace S → ℝ}
    (h : IsOrientedTwistFunction ι T c i aR aL τ) (x : FiniteAreaSpace S) :
    twistLength (c i) τ x ∈ twistValues ι T c i x := by
  obtain ⟨p, hp, hpx, hord, ht⟩ := exists_mem h x
  rw [← hpx] at ht ⊢
  exact mem_twistValues_of_auxiliary hord ht

end Teichmuller.FurtherTheory

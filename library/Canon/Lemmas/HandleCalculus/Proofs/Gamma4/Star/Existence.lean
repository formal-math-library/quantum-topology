/-
Star-like balls have star-like values, whose functions grow away from the level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Star.Chart
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Star.Radial
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Basic

/-!
# Star-like values exist

A star-like ball is carried to the round ball through star-like balls: by a chart of its slice, a
contraction and a radial motion. The marking so found has a function which at every point of the
ball with horizontal level set grows away from the level.

## Main results

* `HandleCalculus.Gamma4.exists_star_marking`, `HandleCalculus.Gamma4.IsStar.exists_isStarValue`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (sqNorm)

/-- The members of a path of diffeomorphisms from the identity preserve the orientation. -/
theorem isPositive_of_path_refl {Q : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hQ : IsDiffeoPath Q)
    (h0 : ∀ p, Q 0 p = p) (t : ℝ) : IsPositive (Q t) :=
  IsPositive.of_path hQ (by
    rw [show Q 0 = Diffeomorph.refl _ _ _ from Diffeomorph.ext h0]
    exact IsPositive.refl) t

/-- Along a path of diffeomorphisms the images of the unit ball are balls as soon as one is. -/
theorem IsBall.of_path {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hΦ : IsDiffeoPath Φ) {t₀ : ℝ}
    (h : IsBall (Φ t₀ '' unitBall)) (t : ℝ) : IsBall (Φ t '' unitBall) := by
  obtain ⟨ψ, hψ, he⟩ := h
  refine ⟨ψ.trans ((Φ t₀).symm.trans (Φ t)), hψ.trans (IsPositive.of_path
    (hΦ.const_trans (Φ t₀).symm) (s := t₀) ?_ t), ?_⟩
  · rw [show (Φ t₀).symm.trans (Φ t₀) = Diffeomorph.refl _ _ _ from (Φ t₀).symm_trans_self]
    exact IsPositive.refl
  · rw [image_trans, he, image_trans, symm_image_image]

/-- A diffeomorphism which is affine in the height carries growth away from a level along. -/
theorem mul_fderiv_pos_of_affine {Q : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {c : ℝ}
    (hQ : ∀ p, (Q p).2 = c + p.2) (ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) {q Y : ℂ × ℝ} (hY : Y.2 = q.2)
    (hpos : 0 < fderiv ℝ (ballFun ψ) q Y)
    (hh : ∀ a : ℂ, fderiv ℝ (ballFun (ψ.trans Q)) (Q q) (a, 0) = 0) :
    0 < ((Q q).2 - c) * fderiv ℝ (ballFun (ψ.trans Q)) (Q q) (0, 1) := by
  have hd : HasFDerivAt Q (fderiv ℝ Q q) q :=
    (Q.contDiff.differentiable (by simp) q).hasFDerivAt
  have he : ballFun ψ = fun y => ballFun (ψ.trans Q) (Q y) := funext fun y => by
    show _ = ballFun ψ (Q.symm (Q y))
    rw [Q.symm_apply_apply]
  have hsnd : (fderiv ℝ Q q Y).2 = q.2 := by
    have h1 : HasFDerivAt (fun y => (Q y).2)
        ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (fderiv ℝ Q q)) q :=
      (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp q hd
    have h2 : HasFDerivAt (fun y => (Q y).2) (ContinuousLinearMap.snd ℝ ℂ ℝ) q := by
      simp only [hQ]
      exact ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt).const_add c
    simpa [hY] using congrArg (fun L : (ℂ × ℝ) →L[ℝ] ℝ => L Y) (h1.unique h2)
  have hc : HasFDerivAt (fun y => ballFun (ψ.trans Q) (Q y))
      ((fderiv ℝ (ballFun (ψ.trans Q)) (Q q)).comp (fderiv ℝ Q q)) q :=
    ((contDiff_ballFun _).differentiable (by simp) _).hasFDerivAt.comp q hd
  rw [he, hc.fderiv, ContinuousLinearMap.comp_apply,
    show fderiv ℝ Q q Y = ((fderiv ℝ Q q Y).1, 0) + q.2 • ((0 : ℂ), (1 : ℝ)) by
      refine Prod.ext (by simp) ?_
      simp [hsnd], map_add, map_smul, hh, zero_add, smul_eq_mul] at hpos
  rwa [hQ, add_sub_cancel_left]

/-- **Markings of star-like balls.** A ball star-like from a level has a star-like value whose
function grows away from the level at the points of the ball at which its differential is
vertical. -/
theorem exists_star_marking {B : Set (ℂ × ℝ)} (hB : IsBall B) {z₀ : ℝ} (h : IsStarAt B z₀) :
    ∃ φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsPositive φ ∧ IsStarValue B φ ∧
      ∀ p ∈ B, p.2 ≠ z₀ → (∀ a : ℂ, fderiv ℝ (ballFun φ) p (a, 0) = 0) →
        0 < (p.2 - z₀) * fderiv ℝ (ballFun φ) p (0, 1) := by
  obtain ⟨φ₀, hφ₀, rfl⟩ := hB
  set φ₁ := φ₀.trans (raise (-z₀))
  have hst₁ : IsStarAt (φ₁ '' unitBall) 0 := by
    have := h.image (Q := raise (-z₀)) one_pos (c := -z₀) fun p => by simp [add_comm]
    rwa [one_mul, neg_add_cancel] at this
  obtain ⟨χ, hχ, hχi, hχ0, hχc⟩ := exists_sliceChart hst₁
  -- the path which undoes the coordinates
  set Q : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun u => (planeMap (χ u)).trans (raise (u * z₀))
  have hQ : IsDiffeoPath Q :=
    (isDiffeoPath_planeMap hχ hχi).trans_raise (contDiff_id.mul contDiff_const)
  have hQ0 : ∀ p, Q 0 p = p := fun p => by simp [Q, hχ0]
  have hQh : ∀ u p, (Q u p).2 = u * z₀ + p.2 := fun u p => by simp [Q, add_comm]
  set φ₂ := φ₀.trans (Q 1).symm
  have hpos₂ : IsPositive φ₂ := hφ₀.trans (isPositive_of_path_refl hQ hQ0 1).symm
  have hQs : ∀ p, ((Q 1).symm p).2 = -z₀ + p.2 := fun p => by
    have := hQh 1 ((Q 1).symm p)
    rw [Diffeomorph.apply_symm_apply, one_mul] at this
    linarith
  have hst₂ : IsStarAt (φ₂ '' unitBall) 0 := by
    have := h.image (Q := (Q 1).symm) one_pos (c := -z₀) fun p => by rw [hQs, one_mul]
    rwa [one_mul, neg_add_cancel] at this
  have hplane₂ : ∀ x : ℂ, ballFun φ₂ (x, 0) = 0 ↔ ‖x‖ = 1 := fun x => by
    have e : ballFun φ₂ (x, 0) = ballFun φ₁ (χ 1 x, 0) := by
      show ballFun φ₀ (Q 1 (x, 0)) = ballFun φ₀ ((raise (-z₀)).symm (χ 1 x, 0))
      simp [Q]
    rw [e, hχc]
  -- contraction and radial motion
  obtain ⟨S, C, hS, hC, hC0, hCst, hCrad, hCY, -⟩ := exists_contraction (IsDiffeoPath.const φ₂)
    (fun _ _ => hst₂) (fun _ _ => hplane₂)
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hCpath : IsDiffeoPath fun u => C u 0 :=
    hC (fun u => u) (fun _ => 0) contDiff_id contDiff_const
  have hCpos : ∀ s, IsPositive (C s 0) := isPositive_of_path_refl hCpath (hC0 0)
  obtain ⟨R, hRu, -, hR0, hR1, hRpos, hRst, hRray, -⟩ :=
    exists_radialMotion (IsDiffeoPath.const (φ₂.trans (C S 0)))
      (fun _ => ⟨_, hpos₂.trans (hCpos S), rfl⟩) (fun _ => (hCrad 0 h00).1)
      (fun _ => (hCrad 0 h00).2)
  have hR1' : R 1 0 '' unitBall = φ₂.trans (C S 0) '' unitBall := hR1 0 h00
  have hval₁ : IsStarValue (R 1 0 '' unitBall) (R 1 0) :=
    ⟨fun u => R u 0, hRu 0, fun u hu => ⟨⟨_, hRpos u 0, rfl⟩, 0, hRst 0 h00 u hu⟩,
      ⟨0, 1, one_pos, fun p => by simp [hR0]⟩, rfl, .refl _⟩
  -- back up the contraction
  set Ψ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun u =>
    (R 1 0).trans ((C S 0).symm.trans (C (S * (1 - u)) 0))
  have hΨ : IsDiffeoPath Ψ := ((hC (fun u => S * (1 - u)) (fun _ => 0)
    (contDiff_const.mul (contDiff_const.sub contDiff_id)) contDiff_const).const_trans _).const_trans
      _
  have hΨimg : ∀ u, Ψ u '' unitBall = φ₂.trans (C (S * (1 - u)) 0) '' unitBall := fun u => by
    simp only [Ψ, image_trans]
    rw [hR1', image_trans, symm_image_image]
  have hval₂ : IsStarValue (Ψ 1 '' unitBall) (Ψ 1) := by
    refine IsStarValue.transport hΨ (fun u hu => ?_) (φ := R 1 0) ?_
      (.of_eqOn fun p _ => ?_)
    · rw [hΨimg]
      exact ⟨⟨_, hpos₂.trans (hCpos _), rfl⟩, 0, hCst 0 h00 _ ⟨mul_nonneg hS.le
        (sub_nonneg.2 hu.2), mul_le_of_le_one_right hS.le (by linarith [hu.1])⟩⟩
    · rw [hΨimg, sub_zero, mul_one, ← hR1']
      exact hval₁
    · simp [Ψ]
  set ψ := Ψ 1
  have hψpos : IsPositive ψ := (hRpos 1 0).trans ((hCpos S).symm.trans (hCpos _))
  have hψimg : ψ '' unitBall = φ₂ '' unitBall := by
    rw [hΨimg, image_trans, show ⇑(C (S * (1 - 1)) 0) = id from funext fun p => by simp [hC0],
      image_id]
  -- undo the coordinates
  have hQimg : ψ.trans (Q 1) '' unitBall = φ₀ '' unitBall := by
    rw [image_trans, hψimg, ← image_trans,
      show φ₂.trans (Q 1) = φ₀ from Diffeomorph.ext fun p => (Q 1).apply_symm_apply _]
  have hval : IsStarValue (φ₀ '' unitBall) (ψ.trans (Q 1)) := by
    rw [← hQimg]
    refine IsStarValue.transport (hQ.const_trans ψ) (fun u _ => ?_) (φ := ψ) ?_
      (.of_eqOn fun p _ => ?_)
    · refine ⟨⟨_, hψpos.trans (isPositive_of_path_refl hQ hQ0 u), rfl⟩, u * z₀ + 1 * 0,
        IsStarAt.image one_pos (fun p => by rw [hQh, one_mul]) ?_⟩
      rw [hψimg]
      exact hst₂
    · rw [image_trans, show ⇑(Q 0) = id from funext hQ0, image_id]
      exact hval₂
    · exact (hQ0 _).symm
  refine ⟨ψ.trans (Q 1), hψpos.trans (isPositive_of_path_refl hQ hQ0 1), hval, ?_⟩
  intro p hp hpz hh
  set q := (Q 1).symm p with hqd
  have hqp : Q 1 q = p := (Q 1).apply_symm_apply p
  have hq2 : q.2 = p.2 - z₀ := by
    rw [hqd, hQs]
    ring
  have hqB : ballFun φ₂ q ≤ 0 := by
    show ballFun φ₀ (Q 1 q) ≤ 0
    rw [hqp]
    exact (image_unitBall_eq φ₀).subset hp
  obtain ⟨hC00, hY⟩ := hCY 0 h00
  obtain ⟨Y, hY2, hYd⟩ := hY q hqB
  have hψf : ballFun ψ = fun y => ballFun (R 1 0) (C S 0 y) := funext fun y => by
    show sqNorm ((R 1 0).symm ((C S 0) ((C (S * (1 - 1)) 0).symm y))) - 1 = _
    rw [show (C (S * (1 - 1)) 0).symm y = y by
      conv_lhs => rw [← hC0 0 y]
      rw [show S * (1 - 1) = 0 by ring]
      exact (C 0 0).symm_apply_apply y]
    rfl
  have hne : C S 0 q ≠ 0 := fun e => hpz (by
    have hq0 : q = 0 := (C S 0).injective (e.trans hC00.symm)
    rw [hq0, Prod.snd_zero] at hq2
    linarith)
  have hgrow : 0 < fderiv ℝ (ballFun ψ) q Y := by
    have hd : HasFDerivAt (fun y => ballFun (R 1 0) (C S 0 y))
        ((fderiv ℝ (ballFun (R 1 0)) (C S 0 q)).comp (fderiv ℝ (C S 0) q)) q :=
      ((contDiff_ballFun _).differentiable (by simp) _).hasFDerivAt.comp q
        ((C S 0).contDiff.differentiable (by simp) q).hasFDerivAt
    rw [hψf, hd.fderiv, ContinuousLinearMap.comp_apply, hYd]
    exact hRray 1 0 _ hne
  have := mul_fderiv_pos_of_affine (Q := Q 1) (c := z₀) (fun p => by rw [hQh, one_mul]) ψ hY2
    hgrow (by rw [hqp]; exact hh)
  rwa [hqp] at this

/-- **Star-like values exist.** -/
theorem IsStar.exists_isStarValue {B : Set (ℂ × ℝ)} (h : IsStar B) :
    ∃ φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsPositive φ ∧ IsStarValue B φ := by
  obtain ⟨hB, z₀, hz⟩ := h
  obtain ⟨φ, hφ, hv, -⟩ := exists_star_marking hB hz
  exact ⟨φ, hφ, hv⟩

end HandleCalculus.Gamma4

end

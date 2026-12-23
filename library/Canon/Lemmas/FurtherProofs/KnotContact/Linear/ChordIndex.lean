/-
The index of the linearised equation at the end of a disc at a chord.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ChordTerm
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Gauged
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldFamily
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.ConormalIndex
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.ShiftedEnds

/-!
# The ends at the chords

The index of the end at a chord, after a small shift, is the degree of the chord up to a constant.

## Main results

* `KnotContact.LinkField.exists_tamePath`: the index of the path of frames along a chord.
* `KnotContact.LinkField.isSlowEnd`: the end at a nondegenerate chord.
-/

open Set
open scoped RealInnerProductSpace
open FloerAnalysis (CR.realSubspace)
open ScaledHalfPlane (IsInvertibleEnd endIndex IsTamePath consTerm twistTerm exists_shift_reverse
  endIndex_of_conormal_conormal endIndex_of_conormal_fibre endIndex_of_fibre_conormal)

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space}

/-- The Morse index of a form with the diagonal entries `a² α`, `b² β` and the others `a b γ`. -/
theorem morseIndex_add_one {a b α β γ : ℝ} (ha : 0 < a) (hb : 0 < b) (h : α * β - γ ^ 2 ≠ 0) :
    ((if a ^ 2 * α * (b ^ 2 * β) - (a * b * γ) ^ 2 < 0 then 1
      else if a ^ 2 * α + b ^ 2 * β < 0 then 2 else 0 : ℕ) : ℤ) + 1 =
        if α * β - γ ^ 2 < 0 then 2 else if α + β < 0 then 3 else 1 := by
  have h₁ : a ^ 2 * α * (b ^ 2 * β) - (a * b * γ) ^ 2 = (a * b) ^ 2 * (α * β - γ ^ 2) := by ring
  have h₂ : 0 < (a * b) ^ 2 := by positivity
  rw [h₁]
  rcases h.lt_or_gt with h | h
  · rw [if_pos h, if_pos (mul_neg_of_pos_of_neg h₂ h)]
    norm_num
  · rw [if_neg h.not_gt, if_neg (mul_pos h₂ h).not_gt]
    have h₃ : 0 < α * β := by nlinarith [sq_nonneg γ]
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h₃ with ⟨h₄, h₅⟩ | ⟨h₄, h₅⟩
    · rw [if_neg (not_lt.2 (by positivity)), if_neg (not_lt.2 (by positivity))]
      norm_num
    · have h₆ : a ^ 2 * α < 0 := mul_neg_of_pos_of_neg (by positivity) h₄
      have h₇ : b ^ 2 * β < 0 := mul_neg_of_pos_of_neg (by positivity) h₅
      rw [if_pos (by linarith), if_pos (by linarith)]
      norm_num

namespace LinkChord

variable (c : LinkChord K p)

theorem cylinder_zero_mul_I : c.cylinder false ((0 : ℝ) * Complex.I) = c.start := by
  rw [c.cylinder_mul_I, mul_zero, zero_smul, add_zero]

theorem cylinder_pi_mul_I : c.cylinder false ((Real.pi : ℝ) * Complex.I) = c.finish := by
  rw [c.cylinder_mul_I, div_mul_cancel₀ _ Real.pi_ne_zero]
  rfl

end LinkChord

/-- The linearised equation along a chord turned about. -/
theorem FramedTarget.endTerm_cylinder_true {T : FramedTarget} (hT : T.IsComplex)
    (c : LinkChord K p) {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    T.endTerm (c.cylinder true) θ = -T.endTerm (c.cylinder false) (Real.pi - θ) := by
  have hθ' : Real.pi - θ ∈ Icc 0 Real.pi := ⟨sub_nonneg.2 hθ.2, sub_le_self _ hθ.1⟩
  have hz : (Real.pi * Complex.I - θ * Complex.I : ℂ) = (Real.pi - θ : ℝ) * Complex.I := by
    push_cast
    ring
  have hc : c.cylinder true (θ * Complex.I) =
      c.cylinder false ((Real.pi - θ : ℝ) * Complex.I) := by
    rw [← hz]
    rfl
  have hd : fderiv ℝ (c.cylinder true) (θ * Complex.I) =
      -fderiv ℝ (c.cylinder false) ((Real.pi - θ : ℝ) * Complex.I) := by
    have h := (((c.isCylinderMap false).1.differentiable (by simp)
      (Real.pi * Complex.I - θ * Complex.I)).hasFDerivAt.comp _
        ((hasFDerivAt_id (𝕜 := ℝ) (θ * Complex.I : ℂ)).const_sub _))
    rw [hz] at h
    exact h.fderiv.trans (by simp)
  rw [hT.endTerm_eq (c.isCylinderMap true) hθ, hT.endTerm_eq (c.isCylinderMap false) hθ', hc, hd]
  refine ContinuousLinearMap.ext fun ζ => ?_
  refine Eq.trans (congrArg (T.frame (c.cylinder false ((Real.pi - θ : ℝ) * Complex.I))).inverse ?_)
    (map_neg _ _)
  simp
  abel

namespace LinkField

variable (V : LinkField K p) {J : Phase → Phase →L[ℝ] Phase}

/-- At a point of the conormal the fields are the velocity and the acceleration of the knot, up to
the speed. -/
theorem exists_deriv_eq {x : Phase} (hx : x ∈ unitConormal K) : ⟪V.direction x, V.direction x⟫ = 1 ∧
    ∃ a : ℝ, 0 < a ∧ deriv (K 0) (parameter K x.1) = a • V.direction x ∧
      deriv (deriv (K 0)) (parameter K x.1) = a ^ 2 • V.bend x.1 := by
  obtain ⟨s, hs, -, hn⟩ := hx
  obtain ⟨h₁, h₂⟩ := deriv_parameter K s
  have h₀ := norm_pos_iff.2 (K.deriv_ne_zero 0 s)
  have hd : V.direction x = ‖deriv (K 0) s‖⁻¹ • deriv (K 0) s := by
    rw [direction, ← hs, V.tangent_knot, real_inner_smul_right, hn]
    simp
  refine ⟨?_, ‖deriv (K 0) s‖, h₀, ?_, ?_⟩
  · rw [hd, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  · rw [hd, ← hs, h₁, smul_inv_smul₀ h₀.ne']
  · rw [← hs, h₂, V.bend_knot, smul_inv_smul₀ (pow_ne_zero 2 h₀.ne')]

theorem direction_of_mem_unitFibre {x : Phase} (hx : x ∈ unitFibre p) : V.direction x = 0 := by
  rw [direction, hx.1, V.tangent_point]
  simp

/-- The degree of a chord of the knot in terms of the fields. -/
theorem degree_add_one (c : ReebChord K) (hc : c.hessian.det ≠ 0) {α β γ : ℝ}
    (hα : α = 1 - c.length * ⟪c.start.2, V.bend c.start.1⟫)
    (hβ : β = 1 + c.length * ⟪c.start.2, V.bend c.finish.1⟫)
    (hγ : γ = ⟪V.direction c.start, V.direction c.finish⟫) : α * β - γ ^ 2 ≠ 0 ∧
      (c.degree : ℤ) + 1 = if α * β - γ ^ 2 < 0 then 2 else if α + β < 0 then 3 else 1 := by
  obtain ⟨hs, a, ha, hv, hv'⟩ := V.exists_deriv_eq c.start_mem
  obtain ⟨hf, b, hb, hw, hw'⟩ := V.exists_deriv_eq (x := c.finish) c.finish_mem
  have hp : c.start.1 - c.finish.1 = -(c.length • c.start.2) := by
    simp [ReebChord.finish, reebFlow]
  have hH : c.hessian = !![a ^ 2 * α, -(a * b * γ); -(a * b * γ), b ^ 2 * β] := by
    simp only [ReebChord.hessian, hv, hv', hw, hw', hp, inner_neg_left, real_inner_smul_left,
      real_inner_smul_right, hs, hf, hα, hβ, hγ]
    ring_nf
  have hdet : c.hessian.det = a ^ 2 * α * (b ^ 2 * β) - (a * b * γ) ^ 2 := by
    rw [hH, Matrix.det_fin_two_of]
    ring
  have h : α * β - γ ^ 2 ≠ 0 := fun h => hc (by
    rw [hdet]
    linear_combination (a * b) ^ 2 * h)
  refine ⟨h, ?_⟩
  rw [← morseIndex_add_one ha hb h, ReebChord.degree, hdet, hH, Matrix.trace_fin_two_of]

/-- The second derivative of the distance to the point in terms of the fields, at the end on the
knot of a chord. -/
theorem footHessian_iff {x : Phase} (h₀ : footHessian K p x.1 ≠ 0) (hx : x ∈ unitConormal K)
    {r α : ℝ} (hr : x.1 - p = r • x.2) (hα : α = 1 + r * ⟪x.2, V.bend x.1⟫) :
    α ≠ 0 ∧ (footHessian K p x.1 < 0 ↔ α < 0) := by
  obtain ⟨hd, a, ha, hv, hv'⟩ := V.exists_deriv_eq hx
  have hf : footHessian K p x.1 = a ^ 2 * α := by
    rw [footHessian, hv, hv', hr, hα]
    simp only [real_inner_smul_left, real_inner_smul_right, hd]
    ring
  rw [hf] at h₀ ⊢
  exact ⟨right_ne_zero_of_mul h₀, fun h => by_contra fun h' => h.not_ge
    (mul_nonneg (by positivity) (not_lt.1 h')), mul_neg_of_pos_of_neg (by positivity)⟩

/-- The equation along a chord is given by a tame path, and its index is that of the chord. -/
theorem exists_tamePath (hJ : IsCylindrical J) (hp : ∀ s, K 0 s ≠ p) {c : LinkChord K p}
    (hc : c.IsNondegenerate) : ∃ (P Q : Vec →L[ℂ] Vec) (E : ℝ → (Fin 2 → ℂ) →L[ℝ] Fin 2 → ℂ),
      (∀ v, P (Q v) = v) ∧ (∀ v, Q (P v) = v) ∧
      (∀ a ∈ CR.realSubspace 3, P a ∈ CR.realSubspace 3 ∧ Q a ∈ CR.realSubspace 3) ∧
      (IsTamePath E ∧ endIndex (twistTerm E) = c.degree + 1) ∧
      ∀ θ ∈ Icc 0 Real.pi, (V.target J).endTerm (c.cylinder false) θ =
        (P.restrictScalars ℝ).comp ((consTerm 0 (twistTerm E) θ).comp (Q.restrictScalars ℝ)) := by
  obtain ⟨P, Q, E, m, t, hPQ, hQP, hreal, hm, ht, hE, htame, hlag, hterm, hdir, hbend⟩ :=
    V.exists_planar hJ c
  refine ⟨P, Q, E, hPQ, hQP, hreal, ?_, hterm⟩
  have hd₀ := hdir 0 0
  have hd₁ := hdir Real.pi Real.pi
  have hd := hdir 0 Real.pi
  have hm₀ := hbend 0
  have hm₁ := hbend Real.pi
  rw [c.cylinder_zero_mul_I] at hd₀ hd hm₀
  rw [c.cylinder_pi_mul_I] at hd₁ hd hm₁
  simp only [← sq] at hd₀ hd₁
  have hα : 1 - c.length * ⟪c.start.2, V.bend c.start.1⟫ = 1 - c.length * (m 0 - 1) := by
    rw [hm₀, add_sub_cancel_left]
  have hβ : 1 + c.length * ⟪c.start.2, V.bend c.finish.1⟫ = 1 + c.length * (m Real.pi - 1) := by
    rw [hm₁, add_sub_cancel_left]
  have hz {v : Fin 2 → ℝ} (hv : ∑ j, v j ^ 2 = 0) : v = 0 := funext fun j =>
    (pow_eq_zero_iff two_ne_zero).1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      sq_nonneg (v j)).1 hv j (Finset.mem_univ j))
  have hno {x : Phase} (h₁ : x ∈ unitConormal K) (h₂ : x ∈ unitFibre p) : False := by
    obtain ⟨s, hs, -⟩ := h₁
    exact hp s (hs.trans h₂.1)
  rcases c.start_mem with hs | hs <;> rcases c.finish_mem with hf | hf
  · obtain ⟨h₁, h₂⟩ := V.degree_add_one (c.toReebChord ⟨hs, hf⟩) (hc.1 ⟨hs, hf⟩) hα.symm hβ.symm hd
    rw [(V.exists_deriv_eq hs).1] at hd₀
    rw [(V.exists_deriv_eq (x := c.finish) hf).1] at hd₁
    obtain ⟨h₃, h₄⟩ := endIndex_of_conormal_conormal c.length_pos hm ht hE htame hlag hd₀ hd₁ rfl
      rfl rfl h₁
    exact ⟨h₃, h₄.trans (by rw [LinkChord.degree, dif_pos ⟨hs, hf⟩, h₂])⟩
  · have hp : c.start.1 - p = -c.length • c.start.2 := by
      rw [neg_smul, eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, sub_eq_zero]
      exact hf.1
    have hdeg : c.degree = if footHessian K p c.start.1 < 0 then 2 else 1 := by
      rw [LinkChord.degree, dif_neg fun h' => hno h'.2 hf, if_pos ⟨hs, hf⟩]
    obtain ⟨h₁, h₂⟩ := V.footHessian_iff (hc.2.2 ⟨hs, hf⟩) hs hp (α := 1 - c.length * (m 0 - 1))
      (by rw [← hα]; ring)
    rw [(V.exists_deriv_eq hs).1] at hd₀
    rw [V.direction_of_mem_unitFibre (x := c.finish) hf, inner_zero_left] at hd₁
    obtain ⟨h₃, h₄⟩ := endIndex_of_conormal_fibre c.length_pos hm ht hE htame hlag hd₀ (hz hd₁) rfl
      h₁
    refine ⟨h₃, h₄.trans ?_⟩
    simp only [hdeg, h₂]
    split_ifs <;> norm_num
  · have hp : c.finish.1 - p = c.length • c.finish.2 :=
      sub_eq_iff_eq_add'.2 (congrArg (· + c.length • c.start.2) hs.1)
    have hdeg : c.degree = if footHessian K p c.finish.1 < 0 then 1 else 0 := by
      rw [LinkChord.degree, dif_neg fun h' => hno h'.1 hs, if_neg fun h' => hno h'.1 hs]
    obtain ⟨h₁, h₂⟩ := V.footHessian_iff (x := c.finish) (hc.2.1 ⟨hs, hf⟩) hf hp
      (α := 1 + c.length * (m Real.pi - 1)) hβ.symm
    rw [V.direction_of_mem_unitFibre hs, inner_zero_left] at hd₀
    rw [(V.exists_deriv_eq (x := c.finish) hf).1] at hd₁
    obtain ⟨h₃, h₄⟩ := endIndex_of_fibre_conormal c.length_pos hm ht hE htame hlag (hz hd₀) hd₁ rfl
      h₁
    refine ⟨h₃, h₄.trans ?_⟩
    simp only [hdeg, h₂]
    split_ifs <;> norm_num
  · have h₀ : c.length • c.start.2 = 0 := add_eq_left.1 (hf.1.trans hs.1.symm)
    exact absurd h₀ (smul_ne_zero c.length_pos.ne' (norm_ne_zero_iff.1 (by simp [c.norm_start])))

/-- **The end at a nondegenerate chord.**  After a small shift the end is invertible, and its index
is the degree of the chord plus two, or two minus the degree if the chord is turned about; it is one
less for shifts to the other side. -/
theorem isSlowEnd (hJ : IsCylindrical J) (hp : ∀ s, K 0 s ≠ p) {c : LinkChord K p}
    (hc : c.IsNondegenerate) (b : Bool) : IsSlowEnd ((V.target J).endTerm (c.cylinder b))
      (bif b then 2 - c.degree else c.degree + 2) := by
  obtain ⟨P, Q, E, hPQ, hQP, hreal, ⟨hE, hi⟩, hterm⟩ := V.exists_tamePath hJ hp hc
  have hs := hE.isInvertibleEnd.exists_shift (d := 2) hPQ hQP hreal hterm
  rw [hi] at hs
  cases b
  · refine hs.imp fun δ h => ⟨h.1, fun s hs => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.2 s hs
    exact ⟨h₁, h₂.trans (by simp; ring), h₃, h₄.trans (by simp; ring)⟩
  · refine (exists_shift_reverse (d := 3) hs fun θ hθ => FramedTarget.endTerm_cylinder_true
      (V.isComplex_target hJ.contDiffOn fun _ => hJ.isTamed) c hθ).imp fun δ h =>
        ⟨h.1, fun s hs => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.2 s hs
    exact ⟨h₁, h₂.trans (by simp; ring), h₃, h₄.trans (by simp; ring)⟩

/-- The ends at the chords of a link whose chords are nondegenerate. -/
theorem exists_endIndex (hJ : IsCylindrical J) (h : HasMorseLinkChords K p)
    (c : LinkChord K p) (b : Bool) : IsSlowEnd ((V.target J).endTerm (c.cylinder b))
      (bif b then 2 - c.degree else c.degree + 2) :=
  V.isSlowEnd hJ h.notMem (h.isNondegenerate c) b

end LinkField

end KnotContact

end

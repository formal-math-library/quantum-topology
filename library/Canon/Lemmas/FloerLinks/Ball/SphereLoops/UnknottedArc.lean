/-
Loops of links that move one unknotted arc outside a ball have the value one.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Conjugation
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.PoleChange
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.ScaledArc
import Canon.Lemmas.FoamCategories.Ball.ChartConnected
import Canon.Lemmas.Knot.SumPrinciple.BoxChart

/-!
# Loops of an unknotted arc outside a ball

Let the values of isotopies not see the point at infinity, and let them forget the loops of plane
arcs inside the unit ball.  A loop that moves one arc outside a ball, while everything else rests
in the ball, is forgotten if the arc is unknotted: some diffeomorphism of space keeps the ball and
carries the arc into a plane through the centre.  The diffeomorphism, followed by a similarity to
the unit ball, ends a motion of space, so the arc may be taken to be plane.  Its ends are made to
cross the sphere, and seen inverted it moves inside the ball.

## Main results

* `FloerLinks.SphereLoops.exists_motion_to_unitBall`: the motion of space.
* `FloerLinks.SphereLoops.MovesOuterArc.map_eq_id`: loops of an unknotted arc are forgotten.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Knot Set CategoryTheory Metric

noncomputable section

namespace FloerLinks.SphereLoops

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L : Link (𝓡 3) E₃ n} {f : Link.Isotopy L L} {i : Fin n} {a b : ℝ}
  {C : Type*} [Category C] {Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C}

/-- A small motion of the open unit ball, fixed outside, brings a point off a link to the origin. -/
theorem exists_motion_freeing_origin (L : Link (𝓡 3) E₃ n) :
    ∃ G : Lasagna.SpaceMotion ℝ, (∀ x, G.toFun 0 x = x) ∧
      (∀ x, 1 ≤ ‖x‖ → G.toFun 1 x = x) ∧ ∀ i θ, G.toFun 1 (L i θ) ≠ 0 := by
  let β : ContDiffBump (0 : E₃) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨K, hK⟩ : ∃ K, ∀ x, ‖fderiv ℝ β x‖ ≤ K :=
    ((β.contDiff (n := 1)).continuous_fderiv (by simp)).bounded_above_of_compact_support
      (β.hasCompactSupport.fderiv ℝ)
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK 0)
  have hden : Dense (⋃ i, range (L i))ᶜ := by
    refine dense_compl_of_dimH_lt_finrank ?_
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le fun i => ((L.contMDiff i).contDiff.of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)).dimH_range_le) ?_
    simp only [Module.finrank_self, finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨w, hw, hwoff⟩ := hden.exists_dist_lt (0 : E₃)
    (ε := min (1 / 4) (1 / (2 * (K + 1)))) (lt_min (by norm_num) (by positivity))
  rw [dist_zero_left] at hwoff
  have hw4 : ‖w‖ < 1 / 4 := hwoff.trans_le (min_le_left _ _)
  have hwK : ‖w‖ * (K + 1) < 1 / 2 := by
    have := hwoff.trans_le (min_le_right (1 / 4) (1 / (2 * (K + 1))))
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ s, |σ s| ≤ 1 := fun s => by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg s)]
    exact Real.smoothTransition.le_one s
  have hlip : ∀ x y : E₃, |β x - β y| ≤ K * ‖x - y‖ := fun x y => by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (fun z _ => ((β.contDiff (n := 1)).differentiable (by simp)) z) (fun z _ => hK z)
      convex_univ (mem_univ y) (mem_univ x)
  have hinj : ∀ s, Function.Injective fun x : E₃ => x - (σ s * β x) • w := fun s x y h => by
    simp only at h
    have e : x - y = (σ s * (β x - β y)) • w := by
      rw [mul_sub, sub_smul, sub_eq_sub_iff_add_eq_add]
      exact sub_eq_sub_iff_add_eq_add.1 h |>.trans (add_comm _ _)
    have : ‖x - y‖ ≤ 1 / 2 * ‖x - y‖ := by
      conv_lhs => rw [e, norm_smul, Real.norm_eq_abs, abs_mul]
      nlinarith [mul_le_mul (hσ s) (hlip x y) (abs_nonneg _) zero_le_one, norm_nonneg w,
        norm_nonneg (x - y), mul_nonneg (norm_nonneg w) (norm_nonneg (x - y))]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  refine ⟨⟨fun s x => x - (σ s * β x) • w, ?_, hinj, fun s x => ?_⟩, fun x => ?_, fun x hx => ?_,
    fun i θ h => ?_⟩
  · exact contDiff_snd.sub (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((β.contDiff).comp contDiff_snd)).smul contDiff_const)
  · have hd : HasFDerivAt (fun x => x - (σ s * β x) • w)
        (ContinuousLinearMap.id ℝ E₃ - (σ s • fderiv ℝ β x).smulRight w) x :=
      (hasFDerivAt_id x).sub ((((β.contDiff (n := 1)).differentiable (by simp) x).hasFDerivAt
        |>.const_mul (σ s)).smul_const w)
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have e : z = (σ s * fderiv ℝ β x z) • w := by simpa [sub_eq_zero] using hz
    have : ‖z‖ ≤ 1 / 2 * ‖z‖ := by
      conv_lhs => rw [e, norm_smul, Real.norm_eq_abs, abs_mul]
      have h1 : |fderiv ℝ β x z| ≤ K * ‖z‖ :=
        ((fderiv ℝ β x).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hK x) (norm_nonneg z))
      nlinarith [mul_le_mul (hσ s) h1 (abs_nonneg _) zero_le_one, norm_nonneg w, norm_nonneg z,
        mul_nonneg (norm_nonneg w) (norm_nonneg z)]
    exact norm_le_zero_iff.1 (by linarith)
  · simp [σ]
  · simp [β.zero_of_le_dist (x := x) (by simpa using hx)]
  · have hcore : β w = 1 := β.one_of_mem_closedBall (by simpa using hw4.le.trans (by norm_num))
    have e : L i θ = w := hinj 1 (by simpa [σ, hcore, sub_eq_zero] using h)
    exact hw (mem_iUnion.2 ⟨i, θ, e⟩)

/-- The radial velocity changes its sign under the inversion. -/
theorem inner_deriv_antipode {g h : ℝ → E₃} {a : ℝ} (hg : DifferentiableAt ℝ g a)
    (hh : DifferentiableAt ℝ h a) (h0 : g a ≠ 0) (e : ∀ θ, h θ = antipode (g θ)) :
    ⟪deriv h a, h a⟫ = -(‖g a‖ ^ 4)⁻¹ * ⟪deriv g a, g a⟫ := by
  have h1 := (hh.hasDerivAt.norm_sq)
  have h2 := (hg.hasDerivAt.norm_sq).inv (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))
  have ef : (fun θ => ‖h θ‖ ^ 2) = fun θ => (‖g θ‖ ^ 2)⁻¹ :=
    funext fun θ => by rw [e, norm_antipode, inv_pow]
  rw [ef] at h1
  have := h1.unique h2
  rw [real_inner_comm (h a), real_inner_comm (g a)]
  field_simp at this ⊢
  linarith

/-- The loop moved by the end of a motion of space moves the arc outside the image. -/
theorem MovesOuterArc.moved {B B' : Set E₃} (h : MovesOuterArc B f i a b)
    (G : Lasagna.SpaceMotion ℝ) (hG : ∀ x, G.toFun 1 x ∈ B' ↔ x ∈ B) :
    MovesOuterArc B' (movedLoop G f) i a b where
  lt := h.lt
  lt_period := h.lt_period
  finish := Link.ext fun j θ => by rw [movedLoop_apply, h.finish]; rfl
  outside t θ hθ hx := h.outside t θ hθ ((hG _).1 hx)
  inside j θ hj := (hG _).2 (h.inside j θ hj)
  fixes t j θ hj := by rw [movedLoop_apply, h.fixes t j θ hj]; rfl

/-- A loop of a plane arc outside the unit ball that crosses the sphere at both ends has the value
one: seen inverted, it moves a plane arc inside the ball. -/
theorem MovesOuterArc.map_eq_id_of_crossing (h : MovesOuterArc (closedBall 0 1) f i a b)
    (hS : Lasagna.SphereBlind Ψ) (hB : HasBallLoops Ψ) (h0 : ∀ i θ, L i θ ≠ 0)
    (hplane : IsPlaneArc L i a b) (henter : 0 < ⟪deriv (L i) a, L i a⟫)
    (hleave : ⟪deriv (L i) b, L i b⟫ < 0) : Ψ.map f = 𝟙 _ := by
  obtain ⟨hab, hb, hf1, hout, hin, hfix⟩ := h
  simp only [mem_closedBall_zero_iff, not_le] at hout hin
  have hne : ∀ t j θ, f.toFun t j θ ≠ 0 := fun t =>
    forall_point (M := f.toFun t) (p := fun x => x ≠ 0)
      (fun θ hθ e => absurd (hout t θ hθ) (by simp [e]))
      fun j θ hj => hfix t j θ hj ▸ h0 j θ
  obtain ⟨M, g, -, hM, hg, hid⟩ := exists_inverted hS f hf1 hne
  have hd : ∀ (N : Link (𝓡 3) E₃ n) θ, DifferentiableAt ℝ (N i) θ := fun N =>
    (N.contMDiff i).contDiff.differentiable (by simp)
  have hend : ∀ θ, ⟪deriv (M i) θ, M i θ⟫ = -(‖L i θ‖ ^ 4)⁻¹ * ⟪deriv (L i) θ, L i θ⟫ := fun θ =>
    inner_deriv_antipode (hd L θ) (hd M θ) (h0 i θ) (hM i)
  have hpos : ∀ θ, 0 < (‖L i θ‖ ^ 4)⁻¹ := fun θ =>
    inv_pos.2 (pow_pos (norm_pos_iff.2 (h0 i θ)) 4)
  refine hid (hB M i a b ⟨hab, hb, fun θ hθ => ?_, fun j θ hj => ?_, ?_, ?_⟩ ?_ g
    (fun t j θ hj => by rw [hg, hfix t j θ hj, hM]) fun t θ hθ => ?_)
  · rw [hM, norm_antipode]
    exact inv_lt_one_of_one_lt₀ (hf1 ▸ hout 1 θ hθ)
  · rw [hM, norm_antipode]
    exact one_le_inv₀ (norm_pos_iff.2 (h0 j θ)) |>.2 (hin j θ hj)
  · rw [hend]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.2 (hpos a)) henter
  · rw [hend]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.2 (hpos b)) hleave
  · obtain ⟨v, hv, hvθ⟩ := hplane
    exact ⟨v, hv, fun θ hθ => by rw [hM, antipode, inner_neg_left, real_inner_smul_left,
      hvθ θ hθ, mul_zero, neg_zero]⟩
  · rw [hg, norm_antipode]
    exact inv_lt_one_of_one_lt₀ (hout t θ hθ)

/-- A loop of a plane arc outside the unit ball has the value one. -/
theorem MovesOuterArc.map_eq_id_of_plane (h : MovesOuterArc (closedBall 0 1) f i a b)
    (hS : Lasagna.SphereBlind Ψ) (hB : HasBallLoops Ψ) (hplane : IsPlaneArc L i a b) :
    Ψ.map f = 𝟙 _ := by
  obtain ⟨G, hG0, hfix, hne⟩ := exists_motion_freeing_origin L
  refine map_eq_id_of_movedLoop Ψ G hG0 f ?_
  have hball : ∀ x, G.toFun 1 x ∈ closedBall (0 : E₃) 1 ↔ x ∈ closedBall (0 : E₃) 1 := fun x => by
    simp only [mem_closedBall_zero_iff]
    refine ⟨fun hx => ?_, fun hx => ?_⟩ <;> by_contra hlt <;> rw [not_le] at hlt
    · rw [hfix x hlt.le] at hx
      exact hx.not_gt hlt
    · rw [G.injective' 1 (hfix _ hlt.le)] at hlt
      exact hx.not_gt hlt
  have hclosed : ∀ θ ∈ Icc a b, 1 ≤ ‖L i θ‖ := by
    rw [← closure_Ioo h.lt.ne]
    exact fun θ hθ => closure_minimal (fun s hs => (not_le.1 fun h1 => h.outside 1 s hs
      (mem_closedBall_zero_iff.2 (by rwa [h.finish]))).le)
      (isClosed_le continuous_const ((L.contMDiff i).continuous.norm)) hθ
  obtain ⟨M, g, hg, hM, henter, hleave, hid⟩ := (h.moved G hball).exists_scaled Ψ
  refine hid (hg.map_eq_id_of_crossing hS hB (fun j θ e => ?_) ?_ henter hleave)
  · obtain ⟨r, hr, hMr⟩ := hM j θ
    exact hne j θ ((smul_eq_zero.1 (hMr.symm.trans e)).resolve_left hr.ne')
  · obtain ⟨v, hv, hvθ⟩ := hplane
    refine ⟨v, hv, fun θ hθ => ?_⟩
    obtain ⟨r, -, hMr⟩ := hM i θ
    rw [hMr, G.move_apply, hfix _ (hclosed θ hθ), real_inner_smul_left, hvθ θ hθ, mul_zero]

/-- A diffeomorphism of space, followed by a similarity that carries a ball to the unit ball, ends
a motion of space.  The factor of the similarity is negative if the diffeomorphism reverses the
orientation. -/
theorem exists_motion_to_unitBall (φ : E₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E₃) (c : E₃) {R : ℝ} (hR : 0 < R) :
    ∃ (G : Lasagna.SpaceMotion ℝ) (k : ℝ), (∀ x, G.toFun 0 x = x) ∧ |k| = R⁻¹ ∧
      ∀ x, G.toFun 1 x = k • (φ x - c) := by
  have hφ : ContDiff ℝ ∞ φ := φ.contMDiff.contDiff
  have hφ' : ContDiff ℝ ∞ φ.symm := φ.symm.contMDiff.contDiff
  have hd : ∀ (k : ℝ) x, HasFDerivAt (fun x => k • (φ x - c)) (k • fderiv ℝ φ x) x := fun k x =>
    ((hφ.differentiable (by simp) x).hasFDerivAt.sub_const c).const_smul k
  obtain ⟨k, hk, hdet⟩ : ∃ k : ℝ, |k| = R⁻¹ ∧ ∀ x, 0 < k ^ 3 * (fderiv ℝ φ x).det := by
    rcases forall_det_pos_or_forall_det_neg hφ fun x => det_fderiv_ne_zero_of_leftInverse
      (hφ'.differentiable (by simp) _) (hφ.differentiable (by simp) x) φ.symm_apply_apply
      with h | h
    · exact ⟨R⁻¹, abs_of_pos (inv_pos.2 hR), fun x => mul_pos (pow_pos (inv_pos.2 hR) 3) (h x)⟩
    · exact ⟨-R⁻¹, by rw [abs_neg, abs_of_pos (inv_pos.2 hR)], fun x => mul_pos_of_neg_of_neg
        (Odd.pow_neg (by decide) (neg_lt_zero.2 (inv_pos.2 hR))) (h x)⟩
  have hk0 : k ≠ 0 := fun h => by
    rw [h, abs_zero] at hk
    exact (inv_pos.2 hR).ne hk
  obtain ⟨H, hH, hHd, h0, h1⟩ := FoamCat.exists_motion_to_id (g := fun x => k • (φ x - c))
    ⟨(hφ.sub contDiff_const).const_smul k,
      ⟨fun x y e => φ.injective (sub_left_injective (smul_right_injective _ hk0 e)), fun y =>
        ⟨φ.symm (k⁻¹ • y + c), by simp [hk0]⟩⟩, fun x => by
      rw [(hd k x).fderiv]
      show 0 < LinearMap.det (k • (fderiv ℝ φ x : E₃ →ₗ[ℝ] E₃))
      rw [LinearMap.det_smul, finrank_euclideanSpace_fin]
      exact hdet x⟩
  exact ⟨⟨H, hH, fun t => (hHd t).2.1.injective, fun t x => ((hHd t).derivEquiv x).injective⟩, k,
    fun x => congrFun (h0 0 (by norm_num)) x, hk, fun x => congrFun (h1 1 (by norm_num)) x⟩

/-- **A loop of an unknotted arc outside a ball has the value one**, if the values do not see the
point at infinity and forget the loops of plane arcs in the unit ball. -/
theorem MovesOuterArc.map_eq_id {c : E₃} {R : ℝ} (hR : 0 < R)
    (h : MovesOuterArc (closedBall c R) f i a b) (hS : Lasagna.SphereBlind Ψ)
    (hB : HasBallLoops Ψ) (φ : E₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E₃) (hφ : φ '' closedBall c R = closedBall c R)
    {v : E₃} (hv : v ≠ 0) (hplane : ∀ θ ∈ Icc a b, ⟪φ (L i θ) - c, v⟫ = 0) : Ψ.map f = 𝟙 _ := by
  obtain ⟨G, k, hG0, hk, hG1⟩ := exists_motion_to_unitBall φ c hR
  refine map_eq_id_of_movedLoop Ψ G hG0 f ((h.moved (B' := closedBall 0 1) G fun x => ?_)
    |>.map_eq_id_of_plane hS hB ⟨v, hv, fun θ hθ => ?_⟩)
  · rw [hG1, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, hk, inv_mul_le_one₀ hR,
      ← dist_eq_norm, ← mem_closedBall]
    conv_lhs => rw [← hφ]
    exact φ.injective.mem_set_image
  · rw [G.move_apply, hG1, real_inner_smul_left, hplane θ hθ, mul_zero]

end FloerLinks.SphereLoops

end

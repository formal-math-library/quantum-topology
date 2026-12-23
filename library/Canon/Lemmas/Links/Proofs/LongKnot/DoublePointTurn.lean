/-
Turning a singular long knot near one of its double points.
-/
import Canon.Lemmas.Links.Proofs.LongKnot.SingularCurve
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Turning a singular long knot near a double point

In a smooth family of singular long knots the double points move smoothly. Near one of them each
member may be turned about the double point, and so the plane of its two velocities may be given any
direction. The turn consists of two half turns about axes through the double point, the second of
which depends on the distance from it.

* `Published.Links.DoublePointTurn.contDiff_branch`: the double points move smoothly.
* `Published.Links.DoublePointTurn.turn`: the turn about a point.
-/

open Knot Published.Links.SingularCurve Published.LongKnot Set Submodule

open scoped ContDiff InnerProductSpace Matrix

namespace Published.Links.DoublePointTurn

variable {k : ℕ} {F : ℝ → SingularLongKnot k}

/-- A continuous curve is smooth where an immersion makes it smooth. -/
theorem contDiffAt_of_immersion {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {H : V → W} {H' : V →L[ℝ] W} {f : ℝ → V} {a : ℝ} (hH : ContDiffAt ℝ ∞ H (f a))
    (hH' : HasFDerivAt H H' (f a)) (hi : Function.Injective H') (hf : ContinuousAt f a)
    (h : ContDiffAt ℝ ∞ (fun u => H (f u)) a) : ContDiffAt ℝ ∞ f a := by
  obtain ⟨B, hB⟩ := (H' : V →ₗ[ℝ] W).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  let B' : W →L[ℝ] V := LinearMap.toContinuousLinearMap B
  have hid : B'.comp H' = ContinuousLinearEquiv.refl ℝ V :=
    ContinuousLinearMap.ext fun v => LinearMap.congr_fun hB v
  have hg : ContDiffAt ℝ ∞ (fun x => B' (H x)) (f a) := B'.contDiff.contDiffAt.comp (f a) hH
  have hfd : HasFDerivAt (fun x => B' (H x))
      ((ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V) : V →L[ℝ] V) (f a) :=
    hid ▸ B'.hasFDerivAt.comp (f a) hH'
  refine ((hg.to_localInverse hfd (by simp)).comp a
    (B'.contDiff.contDiffAt.comp a h)).congr_of_eventuallyEq ?_
  filter_upwards [hf.eventually
    (hg.hasStrictFDerivAt' hfd (by simp)).eventually_left_inverse] with t ht
  exact ht.symm

/-- In a smooth family of singular long knots with a common compact support the parameters over the
double points move smoothly. -/
theorem contDiff_branch (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).toFun p.2)
    (hR : ∃ R : ℝ, ∀ u t, R ≤ |t| → (F u).toFun t = LongKnot.line t) (j : Fin k) (b : Bool) :
    ContDiff ℝ ∞ fun u => (F u).branch j b := by
  refine contDiff_iff_contDiffAt.2 fun a => ?_
  let β (u : ℝ) : ℝ × ℝ × ℝ := (u, (F u).branch j true, (F u).branch j false)
  let L₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let L₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hd := hF.differentiable (by simp)
  have h₁ := (hd (L₁ (β a))).hasFDerivAt.comp (β a) L₁.hasFDerivAt
  have h₂ := (hd (L₂ (β a))).hasFDerivAt.comp (β a) L₂.hasFDerivAt
  have hβ : ContDiffAt ℝ ∞ β a := by
    refine contDiffAt_of_immersion
      (contDiff_fst.prodMk ((hF.comp L₁.contDiff).sub (hF.comp L₂.contDiff))).contDiffAt
      (hasFDerivAt_fst.prodMk (h₁.sub h₂)) ?_
      (continuous_id.prodMk ((continuous_branch hF hR j true).prodMk
        (continuous_branch hF hR j false))).continuousAt ?_
    · rw [injective_iff_map_eq_zero]
      rintro ⟨x, y, z⟩ h
      obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
      have e : y • deriv (F a).toFun ((F a).branch j true) +
          (-z) • deriv (F a).toFun ((F a).branch j false) = 0 := by
        rw [deriv_eq_fderiv hF, deriv_eq_fderiv hF, neg_smul, ← map_smul, ← map_smul,
          ← sub_eq_add_neg]
        simpa [L₁, L₂] using h
      obtain ⟨rfl, hz⟩ := LinearIndependent.pair_iff.1 ((F a).transversal' j) _ _ e
      rw [neg_eq_zero.1 hz]
      rfl
    · have h0 : ContDiff ℝ ∞ fun u : ℝ => (u, (0 : EuclideanSpace ℝ (Fin 3))) :=
        contDiff_id.prodMk contDiff_const
      exact h0.contDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u =>
        Prod.ext rfl (sub_eq_zero.2 (apply_branch (F u) j)))
  cases b
  · exact contDiffAt_snd.comp a (contDiffAt_snd.comp a hβ)
  · exact contDiffAt_fst.comp a (contDiffAt_snd.comp a hβ)

/-! ### The turn about a point -/

section Turn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p w e x : E} {τ r : ℝ}

/-- A unit vector is not cancelled by a multiple `τ e`, `τ ≥ 0`, of a unit vector which is not
opposite to it. -/
theorem add_smul_ne_zero (hw : ‖w‖ = 1) (he : ‖e‖ = 1) (hwe : w + e ≠ 0) (hτ : 0 ≤ τ) :
    w + τ • e ≠ 0 := fun h => by
  have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg, norm_smul, hw, he, Real.norm_of_nonneg hτ, mul_one] at h1
  rw [← h1, one_smul] at h
  exact hwe h

/-- The half turn depends smoothly on its axis. -/
theorem contDiff_reflection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {v y : V → E}
    (hv : ContDiff ℝ ∞ v) (hy : ContDiff ℝ ∞ y) (h : ∀ x, v x ≠ 0) :
    ContDiff ℝ ∞ fun x => (ℝ ∙ v x).reflection (y x) := by
  simp only [reflection_singleton_apply]
  exact ((((hv.inner ℝ hy).div (hv.norm_sq ℝ)
    fun x => pow_ne_zero 2 (norm_ne_zero_iff.2 (h x))).smul hv).const_smul 2).sub hy

/-- A smooth function of the distance from the origin, `1` near the origin and `0` from the distance
`r` on. -/
noncomputable def bump (r : ℝ) (y : E) : ℝ := Real.smoothTransition (2 - 2 * (‖y‖ ^ 2 / r ^ 2))

/-- The turn about `p` near this point: the half turn about the axis of `w` is followed by that
about the axis of `w + τ e`, where `τ` goes down to `0` with the distance from `p`. -/
noncomputable def turn (r : ℝ) (e p w : E) (τ : ℝ) (x : E) : E :=
  p + (ℝ ∙ (w + (τ * bump r (x - p)) • e)).reflection ((ℝ ∙ w).reflection (x - p))

/-- The inverse of the turn. -/
noncomputable def unturn (r : ℝ) (e p w : E) (τ : ℝ) (x : E) : E :=
  p + (ℝ ∙ w).reflection ((ℝ ∙ (w + (τ * bump r (x - p)) • e)).reflection (x - p))

/-- The inverse turn takes the turn back. -/
theorem unturn_turn (r : ℝ) (e p w : E) (τ : ℝ) (x : E) :
    unturn r e p w τ (turn r e p w τ x) = x := by
  have h : bump r (turn r e p w τ x - p) = bump r (x - p) := by
    simp only [bump, turn, add_sub_cancel_left, LinearIsometryEquiv.norm_map]
  simp only [unturn, h]
  simp only [turn, add_sub_cancel_left, reflection_reflection, add_sub_cancel]

/-- The turn is smooth, also in its parameters. -/
theorem contDiff_turn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p v x : V → E}
    {σ : V → ℝ} (he : ‖e‖ = 1) (hp : ContDiff ℝ ∞ p) (hv : ContDiff ℝ ∞ v) (hσ : ContDiff ℝ ∞ σ)
    (hx : ContDiff ℝ ∞ x) (h1 : ∀ q, ‖v q‖ = 1) (h0 : ∀ q, v q + e ≠ 0) (hσ0 : ∀ q, 0 ≤ σ q) :
    (ContDiff ℝ ∞ fun q => turn r e (p q) (v q) (σ q) (x q)) ∧
      ContDiff ℝ ∞ fun q => unturn r e (p q) (v q) (σ q) (x q) := by
  have hy := hx.sub hp
  have hb : ContDiff ℝ ∞ fun q => bump r (x q - p q) := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul ((hy.norm_sq ℝ).div_const _)))
  have ha := hv.add ((hσ.mul hb).smul (contDiff_const (c := e)))
  have ha0 (q : V) : v q + (σ q * bump r (x q - p q)) • e ≠ 0 :=
    add_smul_ne_zero (h1 q) he (h0 q) (mul_nonneg (hσ0 q) (Real.smoothTransition.nonneg _))
  have hv0 (q : V) : v q ≠ 0 := fun h => by simpa [h] using h1 q
  exact ⟨hp.add (contDiff_reflection ha (contDiff_reflection hv hy hv0) ha0),
    hp.add (contDiff_reflection hv (contDiff_reflection ha hy ha0) hv0)⟩

/-- The turn by nothing. -/
theorem turn_zero (r : ℝ) (e p w x : E) : turn r e p w 0 x = x := by
  simp only [turn, zero_mul, zero_smul, add_zero, reflection_reflection, add_sub_cancel]

/-- The turn fixes the points at distance at least `r`. -/
theorem turn_of_le {p x : E} (hr : 0 < r) (h : r ≤ ‖x - p‖) : turn r e p w τ x = x := by
  have hb : bump r (x - p) = 0 := Real.smoothTransition.zero_of_nonpos (by
    have := (one_le_div (pow_pos hr 2)).2 (pow_le_pow_left₀ hr.le h 2)
    linarith)
  simp only [turn, hb, mul_zero, zero_smul, add_zero, reflection_reflection, add_sub_cancel]

/-- Near `p` the turn is a rotation. -/
theorem eventually_turn_eq (r : ℝ) (e p w : E) (τ : ℝ) : ∀ᶠ x in nhds p,
    turn r e p w τ x = p + (ℝ ∙ (w + τ • e)).reflection ((ℝ ∙ w).reflection (x - p)) := by
  have h : Filter.Tendsto (fun x => ‖x - p‖ ^ 2 / r ^ 2) (nhds p) (nhds 0) := by
    have : Continuous fun x => ‖x - p‖ ^ 2 / r ^ 2 := by fun_prop
    simpa using this.tendsto p
  filter_upwards [h.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
  have hb : bump r (x - p) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp only [turn, hb, mul_one]

/-- The velocity at `p` of a turned curve. -/
theorem deriv_turn {f : ℝ → E} {t : ℝ} (hf : DifferentiableAt ℝ f t) (r : ℝ) (e w : E) (τ : ℝ) :
    deriv (fun x => turn r e (f t) w τ (f x)) t =
      (ℝ ∙ (w + τ • e)).reflection ((ℝ ∙ w).reflection (deriv f t)) := by
  let ρ : E ≃L[ℝ] E := (ℝ ∙ w).reflection.toContinuousLinearEquiv.trans
    (ℝ ∙ (w + τ • e)).reflection.toContinuousLinearEquiv
  exact (((ρ.hasFDerivAt.comp_hasDerivAt t (hf.hasDerivAt.sub_const (f t))).const_add
    (f t)).congr_of_eventuallyEq
    (hf.continuousAt.eventually (eventually_turn_eq r e (f t) w τ))).deriv

end Turn

/-! ### Vector products and half turns in space -/

section Space

variable {a b v w e : EuclideanSpace ℝ (Fin 3)} {τ ε : ℝ}

/-- The half turn about the axis of `v` takes the vector product of two vectors to that of their
images. Here the third coordinates are compared. -/
theorem reflection_cross (hv : v ≠ 0) (a b : EuclideanSpace ℝ (Fin 3)) :
    (ℝ ∙ v).reflection a 0 * (ℝ ∙ v).reflection b 1 -
      (ℝ ∙ v).reflection a 1 * (ℝ ∙ v).reflection b 0 =
    (ℝ ∙ v).reflection (WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp)) 2 := by
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hn
  simp [reflection_singleton_apply, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply,
    Fin.sum_univ_three, cross_apply]
  field_simp
  ring

/-- The vector product of linearly independent vectors is not `0`. -/
theorem cross_ne_zero (h : LinearIndependent ℝ ![a, b]) :
    WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp) ≠ 0 := by
  have h' : LinearIndependent ℝ ![a.ofLp, b.ofLp] := LinearIndependent.pair_iff.2
    fun x y e => LinearIndependent.pair_iff.1 h x y (WithLp.ofLp_injective 2 e)
  exact fun e => crossProduct_ne_zero_iff_linearIndependent.2 h' (congrArg WithLp.ofLp e)

/-- The vector product is orthogonal to both factors. -/
theorem inner_cross (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp), a⟫_ℝ = 0 ∧
      ⟪WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp), b⟫_ℝ = 0 := by
  constructor <;> simp [PiLp.inner_apply, Fin.sum_univ_three, cross_apply] <;> ring

/-- The vector product of smooth functions is smooth. -/
theorem contDiff_cross {f g : ℝ → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun u => WithLp.toLp 2 ((f u).ofLp ⨯₃ (g u).ofLp) := by
  have hf := (contDiff_euclidean (𝕜 := ℝ)).1 hf
  have hg := (contDiff_euclidean (𝕜 := ℝ)).1 hg
  refine (contDiff_euclidean (𝕜 := ℝ)).2 fun l => ?_
  simp only [cross_apply]
  fin_cases l
  · exact ((hf 1).mul (hg 2)).sub ((hf 2).mul (hg 1))
  · exact ((hf 2).mul (hg 0)).sub ((hf 0).mul (hg 2))
  · exact ((hf 0).mul (hg 1)).sub ((hf 1).mul (hg 0))

/-- Some unit vector on a given side of the horizontal plane is never opposite to a moving
vector. -/
theorem exists_direction {n : ℝ → EuclideanSpace ℝ (Fin 3)} (hn : ContDiff ℝ ∞ n) (hε : ε ≠ 0) :
    ∃ e : EuclideanSpace ℝ (Fin 3), ‖e‖ = 1 ∧ 0 < ε * e 2 ∧ ∀ u, ‖n u‖⁻¹ • n u + e ≠ 0 := by
  obtain ⟨x, hx, hx'⟩ := (ContDiff.dense_compl_range_of_finrank_lt_finrank
    (f := fun q : ℝ × ℝ => q.1 • n q.2)
    ((contDiff_fst.smul (hn.comp contDiff_snd)).of_le (by simp)) (by simp)).inter_open_nonempty
    {x | 0 < ε * x 2} (isOpen_lt continuous_const (by fun_prop))
    ⟨EuclideanSpace.single 2 ε, by simpa using hε⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  refine ⟨‖x‖⁻¹ • x, norm_smul_inv_norm (𝕜 := ℝ) hx0, ?_, fun u h => hx' ⟨(-‖x‖ * ‖n u‖⁻¹, u), ?_⟩⟩
  · have := mul_pos (inv_pos.2 (norm_pos_iff.2 hx0)) hx
    rw [PiLp.smul_apply, smul_eq_mul]
    linarith
  · have := eq_neg_of_add_eq_zero_left h
    dsimp only
    rw [mul_smul, this, smul_neg, neg_smul, neg_neg, smul_inv_smul₀ (norm_ne_zero_iff.2 hx0)]

/-- The half turn about the axis of `w + τ e`, for unit vectors `w` and `e`, takes `w` to the side
of `e` if `τ = 1`, and also for smaller `τ` if `w` is on this side. -/
theorem reflection_pos (hw : ‖w‖ = 1) (he : ‖e‖ = 1) (hwe : w + e ≠ 0) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (h : 0 < ε * e 2) (h' : τ = 1 ∨ 0 < ε * w 2) :
    0 < ε * (ℝ ∙ (w + τ • e)).reflection w 2 := by
  have hv := pow_pos (norm_pos_iff.2 (add_smul_ne_zero hw he hwe hτ)) 2
  have hc := pow_pos (norm_pos_iff.2 hwe) 2
  rw [norm_add_sq_real, hw, he] at hc
  have hN : ‖w + τ • e‖ ^ 2 = 1 + 2 * τ * ⟪w, e⟫_ℝ + τ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, hw, he, inner_smul_right, Real.norm_of_nonneg hτ]
    ring
  have hi : ⟪w + τ • e, w⟫_ℝ = 1 + τ * ⟪w, e⟫_ℝ := by
    rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hw, real_inner_comm]
    simp
  have key : ‖w + τ • e‖ ^ 2 * (ε * (ℝ ∙ (w + τ • e)).reflection w 2) =
      (1 - τ ^ 2) * (ε * w 2) + 2 * τ * (1 + τ * ⟪w, e⟫_ℝ) * (ε * e 2) := by
    rw [reflection_singleton_apply, hi]
    simp only [RCLike.ofReal_real_eq_id, id, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
      nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    rw [hN] at hv ⊢
    have hv' := hv.ne'
    field_simp
    ring
  refine pos_of_mul_pos_right (key ▸ ?_) hv.le
  have h1 : 0 < 1 + τ * ⟪w, e⟫_ℝ := by nlinarith
  rcases h' with rfl | h'
  · have := mul_pos h1 h
    linarith
  · rcases hτ'.eq_or_lt with rfl | h2
    · have := mul_pos h1 h
      linarith
    · have h3 : 0 < 1 - τ ^ 2 := by nlinarith
      positivity

end Space

/-- A smooth map with a smooth left inverse which fixes the line far out carries a singular long
knot to a singular long knot with the same parameters over its double points. -/
theorem exists_image (K : SingularLongKnot k)
    {H H' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hH : ContDiff ℝ ∞ H)
    (hH' : ContDiff ℝ ∞ H') (h : ∀ x, H' (H x) = x)
    (hfix : ∃ r : ℝ, ∀ t, r ≤ |t| → H (K.toFun t) = LongKnot.line t) :
    ∃ K' : SingularLongKnot k, (∀ t, K'.toFun t = H (K.toFun t)) ∧ K'.branch = K.branch := by
  have hd (t : ℝ) : fderiv ℝ H' (H (K.toFun t)) (deriv (fun t => H (K.toFun t)) t) =
      deriv K.toFun t :=
    (fderiv_comp_deriv t (hH'.differentiable (by simp) _)
      ((hH.comp K.contDiff').differentiable (by simp) _)).symm.trans
      (congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin 3) => deriv f t) (funext fun t => h (K.toFun t)))
  refine ⟨⟨fun t => H (K.toFun t), K.branch, hH.comp K.contDiff', fun t e => K.deriv_ne_zero' t ?_,
    fun s t => (Function.LeftInverse.injective h).eq_iff.trans (K.eq_iff' s t),
    K.branch_injective', K.branch_lt', K.branch_strictMono', fun j => ?_, hfix⟩, fun _ => rfl, rfl⟩
  · rw [← hd, e, map_zero]
  · refine LinearIndependent.pair_iff.2 fun a b e => LinearIndependent.pair_iff.1
      (K.transversal' j) a b ?_
    rw [← hd, ← hd, apply_branch K j, ← map_smul, ← map_smul, ← map_add, e, map_zero]

end Published.Links.DoublePointTurn

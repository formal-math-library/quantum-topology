import Canon.Lemmas.Hyperbolic.FrameFlow.Average
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Energy identities along the frame flow

For `Ψ t = heat 1 (flow t · v)` the imaginary Casimir equation makes the rotational derivative decay
exponentially, and the real one makes `t ↦ ‖Ψ t‖²` convex up to an exponentially small error, with
second derivative four times `‖Ψ' t‖²`. So the flow derivative is controlled by earlier values.
-/

noncomputable section

open MeasureTheory Matrix Complex
open scoped RealInnerProductSpace Topology

namespace Hyperbolic.FrameFlow

/-- A differential inequality with exponentially small right hand side. -/
lemma le_exp_of_deriv_add_two_mul_le {f f' : ℝ → ℝ} {K α : ℝ}
    (hα : α < 2) (hK : 0 ≤ K) (hf : ∀ t, HasDerivAt f (f' t) t)
    (h : ∀ t, 0 ≤ t → f' t + 2 * f t ≤ K * Real.exp (-(α * t))) {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ (|f 0| + K / (2 - α)) * Real.exp (-(α * t)) := by
  have h2 : (0 : ℝ) < 2 - α := by linarith
  let φ : ℝ → ℝ := fun s => f s * Real.exp (2 * s) - K / (2 - α) * Real.exp ((2 - α) * s)
  have hd : ∀ s, HasDerivAt φ
      ((f' s + 2 * f s) * Real.exp (2 * s) - K * Real.exp ((2 - α) * s)) s := fun s => by
    refine (((hf s).mul (((hasDerivAt_id s).const_mul 2).exp)).sub
      ((((hasDerivAt_id s).const_mul (2 - α)).exp).const_mul (K / (2 - α)))).congr_deriv ?_
    simp only [id]; field_simp
  have hanti : AntitoneOn φ (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) (fun s hs => by
        rw [interior_Ici] at hs
        rw [(hd s).deriv, sub_nonpos, show (2 - α) * s = -(α * s) + 2 * s by ring, Real.exp_add,
          ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (h s hs.le) (Real.exp_pos _).le)
  have hφ : φ t ≤ φ 0 := hanti Set.self_mem_Ici ht ht
  simp only [φ, mul_zero, Real.exp_zero, mul_one] at hφ
  have e : Real.exp ((2 - α) * t) = Real.exp (-(α * t)) * Real.exp (2 * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [← mul_le_mul_iff_of_pos_right (Real.exp_pos (2 * t))]
  have h1 : 1 ≤ Real.exp ((2 - α) * t) := Real.one_le_exp (by positivity)
  have hq : 0 ≤ K / (2 - α) := by positivity
  nlinarith [le_abs_self (f 0), abs_nonneg (f 0)]

namespace SmoothRep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : SmoothRep E)

/-- The unit horospherical average of the flowed vector. -/
def flowAvg (x : E) (t : ℝ) : E :=
  S.heat 1 (S.rep (flow t) x)

/-- The six basis vectors of the Lie algebra. -/
def lieBasis : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![hMat, I • hMat, eMat, I • eMat, fMat, I • fMat]

/-- The Sobolev norm of order two of a smooth vector. -/
def sobolev (v : S.dom) : ℝ :=
  ‖(v : E)‖ + ∑ i, ‖(S.deriv (lieBasis i) v : E)‖ +
    ∑ i, ∑ j, ‖(S.deriv (lieBasis i) (S.deriv (lieBasis j) v) : E)‖

lemma sobolev_nonneg (v : S.dom) : 0 ≤ S.sobolev v := by
  unfold sobolev; positivity

lemma norm_le_sobolev (v : S.dom) : ‖(v : E)‖ ≤ S.sobolev v := by
  unfold sobolev
  rw [add_assoc]
  exact le_add_of_nonneg_right (by positivity)

lemma norm_deriv_le_sobolev (i : Fin 6) (v : S.dom) :
    ‖(S.deriv (lieBasis i) v : E)‖ ≤ S.sobolev v := by
  have h := Finset.single_le_sum (fun j _ => norm_nonneg (S.deriv (lieBasis j) v : E))
    (Finset.mem_univ i)
  have h' : 0 ≤ ∑ i, ∑ j, ‖(S.deriv (lieBasis i) (S.deriv (lieBasis j) v) : E)‖ := by positivity
  unfold sobolev
  linarith [norm_nonneg (v : E)]

lemma norm_deriv_deriv_le_sobolev (i j : Fin 6) (v : S.dom) :
    ‖(S.deriv (lieBasis i) (S.deriv (lieBasis j) v) : E)‖ ≤ S.sobolev v := by
  have h := (Finset.single_le_sum (fun k _ => norm_nonneg
      (S.deriv (lieBasis i) (S.deriv (lieBasis k) v) : E)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun k _ => norm_nonneg
      (S.deriv (lieBasis l) (S.deriv (lieBasis k) v) : E)) (Finset.mem_univ i))
  have h' : 0 ≤ ∑ i, ‖(S.deriv (lieBasis i) v : E)‖ := by positivity
  unfold sobolev
  linarith [norm_nonneg (v : E)]

variable [CompleteSpace E]

lemma norm_flowAvg_le (x : E) (t : ℝ) : ‖S.flowAvg x t‖ ≤ ‖x‖ :=
  (S.norm_heat_le one_pos _).trans (S.norm_rep _ _).le

lemma norm_flowAvg_antitone (x : E) : Antitone fun t => ‖S.flowAvg x t‖ := fun s t hst => by
  have h : S.flowAvg x t =
      S.rep (flow (t - s)) (S.heat (1 * Real.exp (2 * (t - s))) (S.rep (flow s) x)) := by
    rw [← heat_rep_flow, ← rep_mul_apply, ← flow_add, sub_add_cancel]; rfl
  simp only [h, norm_rep]
  exact S.norm_heat_mono one_pos (by simpa using Real.one_le_exp (by linarith : 0 ≤ 2 * (t - s))) _

lemma hasDerivAt_flowAvg (v : S.dom) (t : ℝ) :
    HasDerivAt (S.flowAvg v) (S.flowAvg (S.deriv hMat v : E) t) t :=
  (S.horoCLM (integrable_gauss one_pos)).hasFDerivAt.comp_hasDerivAt t (S.hasDerivAt_rep_flow v t)

lemma flowAvg_rot (x : E) (θ t : ℝ) :
    S.flowAvg (S.rep (rot θ) x) t = S.rep (rot θ) (S.flowAvg x t) := by
  rw [flowAvg, ← rep_mul_apply, ← rot_mul_flow, rep_mul_apply, heat_rep_rot]; rfl

lemma hasDerivAt_flowAvg_rot (v : S.dom) (t : ℝ) :
    HasDerivAt (fun θ => S.flowAvg (S.rep (rot θ) (v : E)) t)
      (S.flowAvg (S.deriv (I • hMat) v : E) t) 0 :=
  ((S.horoCLM (integrable_gauss one_pos)).comp
    (S.rep (flow t)).toLinearIsometry.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt 0
    (S.hasDerivAt_rot v)

lemma hasDerivAt_flowAvg_flow (v : S.dom) (t : ℝ) :
    HasDerivAt (fun s => S.flowAvg (S.rep (flow s) (v : E)) t)
      (S.flowAvg (S.deriv hMat v : E) t) 0 :=
  ((S.horoCLM (integrable_gauss one_pos)).comp
    (S.rep (flow t)).toLinearIsometry.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt 0
    (S.hasDerivAt_flow v)

lemma flowAvg_add (x y : E) (t : ℝ) : S.flowAvg (x + y) t = S.flowAvg x t + S.flowAvg y t := by
  simp only [flowAvg, heat, map_add, S.horo_add (integrable_gauss one_pos)]

lemma flowAvg_sub (x y : E) (t : ℝ) : S.flowAvg (x - y) t = S.flowAvg x t - S.flowAvg y t := by
  simp only [flowAvg, heat, map_sub, S.horo_sub (integrable_gauss one_pos)]

lemma flowAvg_smul (r : ℝ) (x : E) (t : ℝ) : S.flowAvg (r • x) t = r • S.flowAvg x t := by
  simp only [flowAvg, heat, map_smul, S.horo_smul (integrable_gauss one_pos)]

/-- The Casimir operators are symmetric for the averaged flowed inner product. -/
lemma inner_flowAvg_casimir (c : ℂ) (u w : S.dom) (t : ℝ) :
    ⟪S.flowAvg (S.casimir c u : E) t, S.flowAvg w t⟫ =
      ⟪S.flowAvg u t, S.flowAvg (S.casimir c w : E) t⟫ := by
  have h1 := integrable_gauss (one_pos (α := ℝ))
  have h2 := integrable_gauss (add_pos one_pos one_pos : (0 : ℝ) < 1 + 1)
  have key : ∀ a b : E, ⟪S.flowAvg a t, S.flowAvg b t⟫ =
      ∫ z, gauss (1 + 1) z * ⟪S.rep (flow t) a, S.rep (lower z * flow t) b⟫ := fun a b => by
    rw [flowAvg, flowAvg, inner_heat S one_pos, S.heat_heat one_pos one_pos, heat, horo,
      ← integral_inner (S.integrable_horo h2 _)]
    simp only [real_inner_smul_right, rep_mul_apply]
  rw [key, key]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [← coe_act]
  rw [← casimir_act, ← casimir_act, inner_casimir]

/-- The rotation generator is skew for the averaged flowed inner product. -/
lemma inner_flowAvg_deriv_rot (u w : S.dom) (t : ℝ) :
    ⟪S.flowAvg (S.deriv (I • hMat) u : E) t, S.flowAvg w t⟫ =
      -⟪S.flowAvg u t, S.flowAvg (S.deriv (I • hMat) w : E) t⟫ := by
  have h := (S.hasDerivAt_flowAvg_rot u t).inner ℝ (S.hasDerivAt_flowAvg_rot w t)
  simp only [rot_zero, rep_one_apply] at h
  have hconst : (fun θ => ⟪S.flowAvg (S.rep (rot θ) (u : E)) t,
      S.flowAvg (S.rep (rot θ) (w : E)) t⟫) = fun _ => ⟪S.flowAvg u t, S.flowAvg w t⟫ := by
    simp only [flowAvg_rot, LinearIsometryEquiv.inner_map_map]
  rw [hconst] at h
  linarith [h.unique (hasDerivAt_const (0 : ℝ) _)]

/-- A Casimir image is orthogonal to the rotational derivative. -/
lemma inner_flowAvg_casimir_deriv_rot (c : ℂ) (v : S.dom) (t : ℝ) :
    ⟪S.flowAvg (S.casimir c v : E) t, S.flowAvg (S.deriv (I • hMat) v : E) t⟫ = 0 := by
  let g := fun θ : ℝ => ⟪S.flowAvg (S.casimir c v : E) t, S.flowAvg (S.rep (rot θ) (v : E)) t⟫
  have hg : HasDerivAt g
      ⟪S.flowAvg (S.casimir c v : E) t, S.flowAvg (S.deriv (I • hMat) v : E) t⟫ 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (S.flowAvg (S.casimir c v : E) t)).inner ℝ
      (S.hasDerivAt_flowAvg_rot v t)
  have heven : ∀ θ, g (-θ) = g θ := fun θ => by
    simp only [g]
    rw [flowAvg_rot, rot_neg, real_inner_comm, inner_rep_left, inv_inv, ← flowAvg_rot,
      ← coe_act, ← casimir_act, ← inner_flowAvg_casimir, coe_act, real_inner_comm]
  have hg0 : HasDerivAt g
      ⟪S.flowAvg (S.casimir c v : E) t, S.flowAvg (S.deriv (I • hMat) v : E) t⟫ (-0) := by
    rwa [neg_zero]
  have hneg := hg0.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).neg)
  rw [show g ∘ Neg.neg = g from funext heven] at hneg
  linarith [hg.unique hneg]

/-- The flow generator may be moved across a Casimir operator under the inner product. -/
lemma inner_flowAvg_deriv_casimir (c : ℂ) (u w : S.dom) (t : ℝ) :
    ⟪S.flowAvg (S.deriv hMat (S.casimir c u) : E) t, S.flowAvg w t⟫ =
      ⟪S.flowAvg (S.deriv hMat u : E) t, S.flowAvg (S.casimir c w : E) t⟫ := by
  have h1 := (S.hasDerivAt_flowAvg_flow (S.casimir c u) t).inner ℝ
    (hasDerivAt_const (0 : ℝ) (S.flowAvg (w : E) t))
  have h2 := (S.hasDerivAt_flowAvg_flow u t).inner ℝ
    (hasDerivAt_const (0 : ℝ) (S.flowAvg (S.casimir c w : E) t))
  have e : (fun s => ⟪S.flowAvg (S.rep (flow s) (S.casimir c u : E)) t, S.flowAvg w t⟫) =
      fun s => ⟪S.flowAvg (S.rep (flow s) (u : E)) t, S.flowAvg (S.casimir c w : E) t⟫ := by
    funext s
    simp only [← coe_act]
    rw [← casimir_act, inner_flowAvg_casimir]
  rw [e] at h1
  simpa using h1.unique h2

/-- Terms with a lower derivative in front are exponentially small. -/
lemma exists_norm_flowAvg_deriv_fMat_le (w : ℂ) :
    ∃ C, 0 ≤ C ∧ ∀ (u : S.dom) (t : ℝ),
      ‖S.flowAvg (S.deriv (w • fMat) u : E) t‖ ≤ C * Real.exp (-t) * ‖(u : E)‖ := by
  obtain ⟨C, hC, h⟩ := S.exists_norm_horo_deriv_fMat_le (n := 0) (by norm_num) 1 w
  refine ⟨C, hC, fun u t => ?_⟩
  have e : S.flowAvg (S.deriv (w • fMat) u : E) t =
      Real.exp (-t) • S.horo (fun z => ((1 : ℂ) * z ^ 0).re * gauss 1 z)
        (S.deriv (w • fMat) (S.act (flow t) u) : E) := by
    rw [flowAvg, ← coe_act, act_deriv, conjMat_flow_fMat, map_smul, LinearMap.smul_apply,
      Submodule.coe_smul]
    simp only [heat, S.horo_smul (integrable_gauss one_pos), pow_zero, mul_one, one_re, one_mul]
  rw [e, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-t) * _ ≤ Real.exp (-t) * (C * ‖(u : E)‖) := by
        refine mul_le_mul_of_nonneg_left ((h _).trans ?_) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left
          ((S.norm_heat_le (by norm_num) _).trans (S.norm_rep _ _).le) hC
    _ = _ := by ring

/-- The rotational derivative decays. -/
lemma exists_sq_norm_flowAvg_deriv_rot_le :
    ∃ C, 0 ≤ C ∧ ∀ (v : S.dom) (t : ℝ), 0 ≤ t →
      ‖S.flowAvg (S.deriv (I • hMat) v : E) t‖ ^ 2 ≤ C * S.sobolev v ^ 2 * Real.exp (-t) := by
  obtain ⟨C₁, hC₁, h₁⟩ := S.exists_norm_flowAvg_deriv_fMat_le 1
  obtain ⟨C₂, hC₂, h₂⟩ := S.exists_norm_flowAvg_deriv_fMat_le I
  refine ⟨1 + (C₂ + C₁), by positivity, fun v t ht => ?_⟩
  set Φ := fun s => S.flowAvg (S.deriv (I • hMat) v : E) s with hΦ
  set r := fun s => S.flowAvg
    (S.deriv (I • fMat) (S.deriv eMat v) + S.deriv fMat (S.deriv (I • eMat) v) : E) s
  have hN := S.sobolev_nonneg v
  have hd : ∀ s, HasDerivAt (fun s => ⟪Φ s, Φ s⟫)
      (2 * ⟪Φ s, S.flowAvg (S.deriv hMat (S.deriv (I • hMat) v) : E) s⟫) s := fun s => by
    refine ((S.hasDerivAt_flowAvg _ s).inner ℝ (S.hasDerivAt_flowAvg _ s)).congr_deriv ?_
    rw [real_inner_comm (S.flowAvg _ s) (Φ s)]; simp [Φ]; ring
  have hr : ∀ s, ‖r s‖ ≤ (C₂ + C₁) * Real.exp (-s) * S.sobolev v := fun s => by
    have a := h₂ (S.deriv eMat v) s
    have b := h₁ (S.deriv (I • eMat) v) s
    rw [one_smul] at b
    simp only [r, flowAvg_add]
    refine (norm_add_le _ _).trans ?_
    rw [add_mul, add_mul]
    gcongr
    · exact a.trans (mul_le_mul_of_nonneg_left (S.norm_deriv_le_sobolev 2 v) (by positivity))
    · exact b.trans (mul_le_mul_of_nonneg_left (S.norm_deriv_le_sobolev 3 v) (by positivity))
  have hineq : ∀ s, 0 ≤ s → 2 * ⟪Φ s, S.flowAvg (S.deriv hMat (S.deriv (I • hMat) v) : E) s⟫ +
      2 * ⟪Φ s, Φ s⟫ ≤ (C₂ + C₁) * S.sobolev v ^ 2 * Real.exp (-(1 * s)) := fun s _ => by
    have h0 := S.inner_flowAvg_casimir_deriv_rot I v s
    rw [casimir_I] at h0
    simp only [Submodule.coe_add, Submodule.coe_smul, flowAvg_add, flowAvg_smul, inner_add_left,
      real_inner_smul_left] at h0
    have hb := abs_le.1 ((abs_real_inner_le_norm (r s) (Φ s)).trans
      (mul_le_mul (hr s) ((S.norm_flowAvg_le _ s).trans (S.norm_deriv_le_sobolev 1 v))
        (norm_nonneg _) (by positivity)))
    simp only [r, Φ, flowAvg_add, inner_add_left] at hb
    rw [real_inner_comm (S.flowAvg (S.deriv hMat (S.deriv (I • hMat) v) : E) s) (Φ s), one_mul]
    simp only [Φ]
    nlinarith [hb.1]
  have h := le_exp_of_deriv_add_two_mul_le (by norm_num : (1 : ℝ) < 2) (by positivity) hd hineq ht
  rw [show Φ = fun s => S.flowAvg (S.deriv (I • hMat) v : E) s from hΦ] at h
  simp only [real_inner_self_eq_norm_sq, one_mul, abs_pow, abs_norm] at h
  norm_num at h
  refine h.trans ?_
  have h00 := pow_le_pow_left₀ (norm_nonneg _)
    ((S.norm_flowAvg_le (S.deriv (I • hMat) v : E) 0).trans (S.norm_deriv_le_sobolev 1 v)) 2
  gcongr
  nlinarith

/-- The real Casimir identity for the squared norm: its second derivative is four times the
squared norm of the flow derivative, up to an exponentially small error. -/
lemma exists_second_deriv_eq :
    ∃ C, 0 ≤ C ∧ ∀ v : S.dom, ∃ w : ℝ → ℝ,
      (∀ t, HasDerivAt (fun t => 2 * ⟪S.flowAvg (S.deriv hMat v : E) t, S.flowAvg v t⟫)
        (4 * ‖S.flowAvg (S.deriv hMat v : E) t‖ ^ 2 + w t) t) ∧
      ∀ t, 0 ≤ t → |w t| ≤ C * S.sobolev v ^ 2 * Real.exp (-(t / 2)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := S.exists_norm_flowAvg_deriv_fMat_le 1
  obtain ⟨C₂, hC₂, h₂⟩ := S.exists_norm_flowAvg_deriv_fMat_le I
  obtain ⟨C₃, hC₃, h₃⟩ := S.exists_sq_norm_flowAvg_deriv_rot_le
  set K := C₁ + C₂ + √C₃ with hKdef
  refine ⟨2 * (10 + 4 * K) + 2 * K, by positivity, fun v => ?_⟩
  set N := S.sobolev v
  have hN : 0 ≤ N := S.sobolev_nonneg v
  set Ψ₁ := fun t => S.flowAvg (S.deriv hMat v : E) t
  set Ψ := fun t => S.flowAvg (v : E) t
  set Ψ₂ := fun t => S.flowAvg (S.deriv hMat (S.deriv hMat v) : E) t
  set Z := fun t => S.flowAvg (S.casimir 1 v : E) t
  set e := fun t => Z t - Ψ₂ t - (2 : ℝ) • Ψ₁ t
  have he : ∀ (u : S.dom), ‖(u : E)‖ ≤ N → ‖(S.deriv (I • hMat) u : E)‖ ≤ N → ∀ t, 0 ≤ t →
      |⟪e t, S.flowAvg (u : E) t⟫| ≤ K * N ^ 2 * Real.exp (-(t / 2)) := by
    intro u hu hu' t ht
    have a := h₁ (S.deriv eMat v) t
    have b := h₂ (S.deriv (I • eMat) v) t
    rw [one_smul] at a
    have heq : e t = S.flowAvg (S.deriv fMat (S.deriv eMat v) : E) t -
        S.flowAvg (S.deriv (I • fMat) (S.deriv (I • eMat) v) : E) t -
        S.flowAvg (S.deriv (I • hMat) (S.deriv (I • hMat) v) : E) t := by
      simp only [e, Z, Ψ₂, Ψ₁, casimir_one, Submodule.coe_add, Submodule.coe_sub,
        Submodule.coe_smul, flowAvg_add, flowAvg_sub, flowAvg_smul]
      abel
    have hY : ‖S.flowAvg (S.deriv (I • hMat) v : E) t‖ ≤ √C₃ * N * Real.exp (-(t / 2)) := by
      rw [← Real.sqrt_sq (norm_nonneg (S.flowAvg (S.deriv (I • hMat) v : E) t))]
      refine (Real.sqrt_le_sqrt (h₃ v t ht)).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC₃, Real.sqrt_sq hN, ← Real.exp_half,
        neg_div]
    have hexp : Real.exp (-t) ≤ Real.exp (-(t / 2)) := Real.exp_le_exp.2 (by linarith)
    rw [heq, inner_sub_left, inner_sub_left, inner_flowAvg_deriv_rot, sub_neg_eq_add]
    have i1 := (abs_real_inner_le_norm (S.flowAvg (S.deriv fMat (S.deriv eMat v) : E) t) _).trans
      (mul_le_mul (a.trans (mul_le_mul (mul_le_mul_of_nonneg_left hexp hC₁)
        (S.norm_deriv_le_sobolev 2 v) (norm_nonneg _) (by positivity)))
        ((S.norm_flowAvg_le (u : E) t).trans hu) (norm_nonneg _) (by positivity))
    have i2 := (abs_real_inner_le_norm
        (S.flowAvg (S.deriv (I • fMat) (S.deriv (I • eMat) v) : E) t) _).trans
      (mul_le_mul (b.trans (mul_le_mul (mul_le_mul_of_nonneg_left hexp hC₂)
        (S.norm_deriv_le_sobolev 3 v) (norm_nonneg _) (by positivity)))
        ((S.norm_flowAvg_le (u : E) t).trans hu) (norm_nonneg _) (by positivity))
    have i3 := (abs_real_inner_le_norm (S.flowAvg (S.deriv (I • hMat) v : E) t) _).trans
      (mul_le_mul hY ((S.norm_flowAvg_le (S.deriv (I • hMat) u : E) t).trans hu') (norm_nonneg _)
        (by positivity))
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add i1 i2)) i3).trans_eq ?_)
    rw [hKdef]; ring
  have d1 : ∀ t, HasDerivAt (fun t => 2 * ⟪Ψ₁ t, Ψ t⟫)
      (2 * ‖Ψ₁ t‖ ^ 2 + 2 * ⟪Ψ₂ t, Ψ t⟫) t := fun t => by
    refine (((S.hasDerivAt_flowAvg (S.deriv hMat v) t).inner ℝ
      (S.hasDerivAt_flowAvg v t)).const_mul 2).congr_deriv ?_
    rw [real_inner_self_eq_norm_sq]; ring
  set Q := fun t => ⟪Z t, Ψ t⟫ - ⟪Ψ₁ t, Ψ₁ t⟫ - 2 * ⟪Ψ₁ t, Ψ t⟫
  have hZ : ∀ t, ⟪e t, Ψ t⟫ = ⟪Z t, Ψ t⟫ - ⟪Ψ₂ t, Ψ t⟫ - 2 * ⟪Ψ₁ t, Ψ t⟫ ∧
      ⟪e t, Ψ₁ t⟫ = ⟪Z t, Ψ₁ t⟫ - ⟪Ψ₂ t, Ψ₁ t⟫ - 2 * ⟪Ψ₁ t, Ψ₁ t⟫ := fun t => by
    simp only [e, inner_sub_left, real_inner_smul_left, and_self]
  have d2 : ∀ t, HasDerivAt Q (-2 * Q t + 2 * ⟪e t, Ψ₁ t⟫ + 2 * ⟪e t, Ψ t⟫) t := fun t => by
    have dB := (S.hasDerivAt_flowAvg (S.casimir 1 v) t).inner ℝ (S.hasDerivAt_flowAvg v t)
    have dA := (S.hasDerivAt_flowAvg (S.deriv hMat v) t).inner ℝ
      (S.hasDerivAt_flowAvg (S.deriv hMat v) t)
    refine ((dB.sub dA).sub (d1 t)).congr_deriv ?_
    rw [inner_flowAvg_deriv_casimir, real_inner_comm (Z t) (S.flowAvg (S.deriv hMat v : E) t),
      real_inner_comm (S.flowAvg (S.deriv hMat (S.deriv hMat v) : E) t), (hZ t).1, (hZ t).2,
      ← real_inner_self_eq_norm_sq]
    simp only [Q, Z, Ψ, Ψ₁, Ψ₂]
    ring
  have bH := S.norm_deriv_le_sobolev 0 v
  have bv := S.norm_le_sobolev v
  have bI := S.norm_deriv_le_sobolev 1 v
  have bIH := S.norm_deriv_deriv_le_sobolev 1 0 v
  have hQ0 : |Q 0| ≤ 10 * N ^ 2 := by
    have hc : ‖(S.casimir 1 v : E)‖ ≤ 6 * N := by
      rw [casimir_one]
      simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul]
      have a1 := S.norm_deriv_deriv_le_sobolev 0 0 v
      have a2 := S.norm_deriv_deriv_le_sobolev 1 1 v
      have a3 := S.norm_deriv_deriv_le_sobolev 4 2 v
      have a4 := S.norm_deriv_deriv_le_sobolev 5 3 v
      refine (norm_add₃_le).trans ?_
      refine (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) (norm_sub_le _ _)).trans ?_
      rw [norm_smul, Real.norm_two]
      change ‖(S.deriv fMat (S.deriv eMat v) : E)‖ ≤ N at a3
      change ‖(S.deriv (I • fMat) (S.deriv (I • eMat) v) : E)‖ ≤ N at a4
      change ‖(S.deriv hMat (S.deriv hMat v) : E)‖ ≤ N at a1
      change ‖(S.deriv (I • hMat) (S.deriv (I • hMat) v) : E)‖ ≤ N at a2
      change ‖(S.deriv hMat v : E)‖ ≤ N at bH
      linarith
    have q1 := (abs_real_inner_le_norm (Z 0) (Ψ 0)).trans (mul_le_mul ((S.norm_flowAvg_le _ 0).trans hc)
      ((S.norm_flowAvg_le _ 0).trans bv) (norm_nonneg _) (by positivity))
    have q2 := (abs_real_inner_le_norm (Ψ₁ 0) (Ψ₁ 0)).trans (mul_le_mul
      ((S.norm_flowAvg_le _ 0).trans bH) ((S.norm_flowAvg_le _ 0).trans bH) (norm_nonneg _) hN)
    have q3 := (abs_real_inner_le_norm (Ψ₁ 0) (Ψ 0)).trans (mul_le_mul
      ((S.norm_flowAvg_le _ 0).trans bH) ((S.norm_flowAvg_le _ 0).trans bv) (norm_nonneg _) hN)
    rw [abs_le] at q1 q2 q3 ⊢
    constructor <;> simp only [Q] <;> nlinarith
  have hQ : ∀ t, 0 ≤ t → |Q t| ≤ (10 + 4 * K) * N ^ 2 * Real.exp (-(t / 2)) := by
    intro t ht
    have hK : 0 ≤ 4 * K * N ^ 2 := by positivity
    have up : ∀ (σ : ℝ), σ = 1 ∨ σ = -1 → σ * Q t ≤
        (|σ * Q 0| + 4 * K * N ^ 2 / (2 - 1 / 2)) * Real.exp (-(1 / 2 * t)) := fun σ hσ =>
      le_exp_of_deriv_add_two_mul_le (by norm_num) hK (fun s => (d2 s).const_mul σ) (fun s hs => by
        have e1 := abs_le.1 (he v bv bI s hs)
        have e2 := abs_le.1 (he (S.deriv hMat v) bH bIH s hs)
        simp only [Ψ, Ψ₁, show 1 / 2 * s = s / 2 by ring]
        rcases hσ with rfl | rfl <;> linarith) ht
    have u1 := up 1 (.inl rfl)
    have u2 := up (-1) (.inr rfl)
    simp only [one_mul, neg_one_mul, abs_neg, show 1 / 2 * t = t / 2 by ring] at u1 u2
    have : |Q 0| + 4 * K * N ^ 2 / (2 - 1 / 2) ≤ (10 + 4 * K) * N ^ 2 := by
      norm_num; nlinarith
    rw [abs_le]
    have hp := Real.exp_pos (-(t / 2))
    constructor <;> nlinarith
  refine ⟨fun t => 2 * Q t - 2 * ⟪e t, Ψ t⟫, fun t => (d1 t).congr_deriv ?_, fun t ht => ?_⟩
  · simp only [(hZ t).1, Q, ← real_inner_self_eq_norm_sq]
    simp only [Ψ₁]
    ring
  · have e1 := abs_le.1 (he v bv bI t ht)
    have e2 := abs_le.1 (hQ t ht)
    simp only [Ψ] at e1 ⊢
    rw [abs_le]
    constructor <;> linarith

/-- The flow derivative is controlled by earlier values: at some time in each unit interval, and
in the mean square over short intervals. -/
lemma exists_deriv_flow_control :
    ∃ C, 0 ≤ C ∧ ∀ (v : S.dom) (t : ℝ), 1 ≤ t →
      (∃ c ∈ Set.Icc t (t + 1), ‖S.flowAvg (S.deriv hMat v : E) c‖ ^ 2 ≤
        ‖S.flowAvg (v : E) (t - 1)‖ ^ 2 + C * S.sobolev v ^ 2 * Real.exp (-(t / 2))) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖S.flowAvg (v : E) (t + s) - S.flowAvg (v : E) t‖ ^ 2 ≤
        s * (‖S.flowAvg (v : E) (t - 1)‖ ^ 2 + C * S.sobolev v ^ 2 * Real.exp (-(t / 2))) := by
  obtain ⟨C₀, hC₀, h₀⟩ := S.exists_second_deriv_eq
  refine ⟨C₀ * (Real.exp (1 / 2) + 3), by positivity, fun v t ht => ?_⟩
  obtain ⟨w, hd, hw⟩ := h₀ v
  set M := C₀ * S.sobolev v ^ 2 * Real.exp (-(t / 2)) with hM
  have hM0 : 0 ≤ M := by positivity
  set Ψ := fun t => S.flowAvg (v : E) t
  set Ψ₁ := fun t => S.flowAvg (S.deriv hMat v : E) t
  set y' := fun t => 2 * ⟪Ψ₁ t, Ψ t⟫
  have dy : ∀ s, HasDerivAt (fun s => ⟪Ψ s, Ψ s⟫) (y' s) s := fun s => by
    refine ((S.hasDerivAt_flowAvg v s).inner ℝ (S.hasDerivAt_flowAvg v s)).congr_deriv ?_
    simp only [y', Ψ, Ψ₁, real_inner_comm (S.flowAvg (S.deriv hMat v : E) s)]
    ring
  have hsmall : ∀ s, t ≤ s → -w s ≤ M ∧ w s ≥ -M := fun s hs => by
    have h := abs_le.1 (hw s (by linarith))
    have : Real.exp (-(s / 2)) ≤ Real.exp (-(t / 2)) := Real.exp_le_exp.2 (by linarith)
    have h' : C₀ * S.sobolev v ^ 2 * Real.exp (-(s / 2)) ≤ M := by rw [hM]; gcongr
    constructor <;> linarith
  have hup : ∀ s, y' s ≤ 0 := fun s => by
    have hm : Antitone fun s => ⟪Ψ s, Ψ s⟫ := fun a b hab => by
      simp only [real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (S.norm_flowAvg_antitone (v : E) hab) 2
    rw [← (dy s).deriv]
    exact hm.deriv_nonpos
  have hlow : -(‖Ψ (t - 1)‖ ^ 2 + Real.exp (1 / 2) * M) ≤ y' t := by
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun s => ⟪Ψ s, Ψ s⟫) y' (sub_one_lt t)
      (HasDerivAt.continuousOn fun s _ => dy s) fun s _ => dy s
    obtain ⟨c', hc1, hc1'⟩ := exists_hasDerivAt_eq_slope y'
      (fun s => 4 * ‖Ψ₁ s‖ ^ 2 + w s) hc.2
      (HasDerivAt.continuousOn fun s _ => hd s) fun s _ => hd s
    rw [sub_sub_cancel, div_one] at hc'
    rw [eq_div_iff (sub_ne_zero.2 hc.2.ne')] at hc1'
    have h := abs_le.1 (hw c' (by linarith [hc.1, hc1.1]))
    have hE : C₀ * S.sobolev v ^ 2 * Real.exp (-(c' / 2)) ≤ Real.exp (1 / 2) * M := by
      have : Real.exp (-(c' / 2)) ≤ Real.exp (1 / 2) * Real.exp (-(t / 2)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hc.1, hc1.1])
      rw [hM]
      calc _ ≤ C₀ * S.sobolev v ^ 2 * (Real.exp (1 / 2) * Real.exp (-(t / 2))) := by gcongr
        _ = _ := by ring
    have hpos : 0 ≤ Real.exp (1 / 2) * M := by positivity
    simp only [real_inner_self_eq_norm_sq] at hc'
    have h1 : (y' t - y' c) ≥ -(Real.exp (1 / 2) * M) := by
      rw [← hc1', ge_iff_le]
      have h2 : t - c ≤ 1 := by linarith [hc.1]
      have h3 : 0 ≤ t - c := by linarith [hc.2]
      nlinarith [sq_nonneg ‖Ψ₁ c'‖]
    nlinarith [sq_nonneg ‖Ψ t‖]
  have hC : C₀ * (Real.exp (1 / 2) + 3) * S.sobolev v ^ 2 * Real.exp (-(t / 2)) =
      Real.exp (1 / 2) * M + 3 * M := by rw [hM]; ring
  rw [hC]
  refine ⟨?_, fun s hs => ?_⟩
  · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope y' (fun s => 4 * ‖Ψ₁ s‖ ^ 2 + w s)
      (lt_add_one t) (HasDerivAt.continuousOn fun s _ => hd s) fun s _ => hd s
    rw [add_sub_cancel_left, div_one] at hc'
    refine ⟨c, Set.Ioo_subset_Icc_self hc, ?_⟩
    have := hup (t + 1)
    have := (hsmall c hc.1.le).1
    simp only [Ψ, Ψ₁, y'] at *
    nlinarith [sq_nonneg ‖S.flowAvg (S.deriv hMat v : E) c‖]
  rcases hs.1.eq_or_lt with rfl | hs0
  · simp
  set u := Ψ (t + s) - Ψ t with hu
  let φ := fun r => ⟪u, Ψ r⟫ - s / 2 * y' r - (s / 2 * M + ‖u‖ ^ 2 / (8 * s)) * r
  have dφ : ∀ r, HasDerivAt φ (⟪u, Ψ₁ r⟫ - s / 2 * (4 * ‖Ψ₁ r‖ ^ 2 + w r) -
      (s / 2 * M + ‖u‖ ^ 2 / (8 * s))) r := fun r => by
    refine (((((hasDerivAt_const r u).inner ℝ (S.hasDerivAt_flowAvg v r)).sub
      ((hd r).const_mul (s / 2))).sub ((hasDerivAt_id r).const_mul _))).congr_deriv ?_
    simp [Ψ₁]
  have hanti : AntitoneOn φ (Set.Icc t (t + s)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun r _ => (dφ r).continuousAt.continuousWithinAt)
      (fun r _ => (dφ r).differentiableAt.differentiableWithinAt) (fun r hr => by
        rw [interior_Icc] at hr
        rw [(dφ r).deriv]
        have h1 := (le_abs_self _).trans (abs_real_inner_le_norm u (Ψ₁ r))
        have h2 := (hsmall r hr.1.le).1
        have h3 : ‖u‖ * ‖Ψ₁ r‖ ≤ 2 * s * ‖Ψ₁ r‖ ^ 2 + ‖u‖ ^ 2 / (8 * s) := by
          rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (‖u‖ - 4 * s * ‖Ψ₁ r‖)]
        have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ s / 2)
        nlinarith)
  have hle : φ (t + s) ≤ φ t :=
    hanti (Set.left_mem_Icc.2 (le_add_of_nonneg_right hs.1)) (Set.right_mem_Icc.2
      (le_add_of_nonneg_right hs.1)) (le_add_of_nonneg_right hs.1)
  have huu : ⟪u, Ψ (t + s)⟫ - ⟪u, Ψ t⟫ = ‖u‖ ^ 2 := by
    rw [← inner_sub_right, ← hu, real_inner_self_eq_norm_sq]
  have hy := hup (t + s)
  have h8 : ‖u‖ ^ 2 / (8 * s) * s = ‖u‖ ^ 2 / 8 := by field_simp
  simp only [φ] at hle
  have hy1 : s / 2 * (y' (t + s) - y' t) ≤ s / 2 * (‖Ψ (t - 1)‖ ^ 2 + Real.exp (1 / 2) * M) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hs2 : s * s ≤ s := mul_le_of_le_one_left hs.1 hs.2
  show ‖u‖ ^ 2 ≤ s * (‖Ψ (t - 1)‖ ^ 2 + (Real.exp (1 / 2) * M + 3 * M))
  have hexp := Real.exp_pos (1 / 2 : ℝ)
  nlinarith [sq_nonneg ‖Ψ (t - 1)‖, mul_nonneg hs.1 hM0,
    mul_nonneg (mul_nonneg hs.1 hM0) hexp.le, mul_le_mul_of_nonneg_right hs2 hM0]

end SmoothRep

end Hyperbolic.FrameFlow

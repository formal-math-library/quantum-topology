/-
The sections over a cobordism form vector spaces and the operators on them are linear, for an open
complement, a smooth metric and a perturbation with linear derivative.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Linear structure of the sections over a cobordism

Let the complement `W` of the singular set be open in `ℝ × S³`, the metric be smooth and positive
definite on it, and the derivative of the perturbation term be linear in the direction.

## Main results

* `SingularInstanton.cobordismOperator_smul_add`: the
  linearised operator is linear on smooth sections.
* `SingularInstanton.exists_submodule_weightedCobordismSections`,
  `SingularInstanton.exists_submodule_weightedCobordismTargets`: the spaces on which orientations
  are taken are subspaces.
* `SingularInstanton.isLinearMap_deformedOperator`: the deformed operators are linear on them.
-/

open scoped Quaternion ContDiff RealInnerProductSpace

namespace SingularInstanton

variable {W : ℝ → Set ℍ[ℝ]} {G : Gram4}

/-! ### Smooth functions on the complement -/

/-- A function that is smooth on an open complement is differentiable in the time and along the
frame at each point of the complement. -/
theorem differentiableAt_time_frame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hW : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ W p.1}) (hW1 : ∀ t, ∀ x ∈ W t, ‖x‖ = 1)
    {f : ℝ → ℍ[ℝ] → E} (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => f p.1 (‖p.2‖⁻¹ • p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1}) {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ W t) :
    DifferentiableAt ℝ (fun s => f s x) t ∧ ∀ k : Fin 3, DifferentiableAt ℝ
      (fun s : ℝ => f t (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit k))) 0 := by
  have hx1 := hW1 t x hx
  have hn : ∀ y : ℍ[ℝ], ‖y‖ = 1 → ‖y‖⁻¹ • y = y := fun y h => by rw [h, inv_one, one_smul]
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => f p.1 (‖p.2‖⁻¹ • p.2)) (t, x) :=
    (hf.contDiffAt (hW.mem_nhds (by simpa [hn x hx1] using hx))).differentiableAt (by simp)
  refine ⟨?_, fun k => ?_⟩
  · have h := DifferentiableAt.comp (𝕜 := ℝ) t (g := fun p : ℝ × ℍ[ℝ] => f p.1 (‖p.2‖⁻¹ • p.2))
      (f := fun s : ℝ => (s, x)) hd (differentiableAt_id.prodMk (differentiableAt_const x))
    simpa [Function.comp_def, hn x hx1] using h
  · have hc : DifferentiableAt ℝ
        (fun s : ℝ => x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit k)) 0 :=
      (hasDerivAt_frameCurve x (imUnit k)).differentiableAt
    have h := DifferentiableAt.comp (0 : ℝ)
      (show DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => f p.1 (‖p.2‖⁻¹ • p.2))
        (t, x * (Real.cos 0 • (1 : ℍ[ℝ]) + Real.sin 0 • imUnit k)) by
          rwa [frameCurve_zero]) ((differentiableAt_const t).prodMk hc)
    have he : ∀ s : ℝ, ‖x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit k)‖ = 1 := fun s => by
      rw [norm_frameCurve, hx1]
    rw [show (fun s : ℝ => f t (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit k))) =
      (fun p : ℝ × ℍ[ℝ] => f p.1 (‖p.2‖⁻¹ • p.2)) ∘ fun s : ℝ =>
        (t, x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit k)) from funext fun s => by
          simp only [Function.comp_apply]
          rw [hn _ (he s)]]
    exact h

/-- The inverse and the volume density of a curve of positive definite matrices with
differentiable entries are differentiable. -/
theorem differentiableAt_inv_sqrt_det {M : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {s : ℝ}
    (h : ∀ i j, DifferentiableAt ℝ (fun r => M r i j) s) (hs : 0 < (M s).det) :
    DifferentiableAt ℝ (fun r => Real.sqrt (M r).det) s ∧
      ∀ i j, DifferentiableAt ℝ (fun r => (M r)⁻¹ i j) s := by
  have hdet : ∀ N : ℝ → Matrix (Fin 4) (Fin 4) ℝ, (∀ i j, DifferentiableAt ℝ (fun r => N r i j) s) →
      DifferentiableAt ℝ (fun r => (N r).det) s := fun N hN => by
    simp only [Matrix.det_apply]
    fun_prop
  refine ⟨(hdet M h).sqrt hs.ne', fun i j => ?_⟩
  have ha : DifferentiableAt ℝ (fun r => (M r).adjugate i j) s := by
    simp only [Matrix.adjugate_apply]
    refine hdet _ fun a b => ?_
    by_cases hb : a = j
    · simp [hb]
    · simpa [hb] using h a b
  simpa [Matrix.inv_def, Ring.inverse_eq_inv'] using ((hdet M h).fun_inv hs.ne').fun_mul ha

/-- A dual vector is differentiable along a curve where the metric and the form are. -/
theorem differentiableAt_raise {M : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {a : ℝ → ℍ[ℝ]}
    {b : Fin 3 → ℝ → ℍ[ℝ]} {s : ℝ} (hM : ∀ i j, DifferentiableAt ℝ (fun r => M r i j) s)
    (hs : 0 < (M s).det) (ha : DifferentiableAt ℝ a s) (hb : ∀ l, DifferentiableAt ℝ (b l) s)
    (μ : Fin 4) :
    DifferentiableAt ℝ (fun r => Real.sqrt (M r).det •
      ((M r)⁻¹ μ 0 • a r + ∑ l : Fin 3, (M r)⁻¹ μ l.succ • b l r)) s := by
  obtain ⟨hd, hi⟩ := differentiableAt_inv_sqrt_det hM hs
  exact hd.fun_smul (((hi μ 0).fun_smul ha).fun_add
    (DifferentiableAt.fun_sum fun l _ => (hi μ l.succ).fun_smul (hb l)))

/-- The derivative of `c f + g` where `f` and `g` are differentiable. -/
theorem deriv_smul_add {f g : ℝ → ℍ[ℝ]} {s : ℝ} (c : ℝ) (hf : DifferentiableAt ℝ f s)
    (hg : DifferentiableAt ℝ g s) :
    deriv (fun r => c • f r + g r) s = c • deriv f s + deriv g s := by
  rw [deriv_fun_add (hf.fun_const_smul c) hg, deriv_fun_const_smul_field]

/-- The dual vector is linear in the 1-form. -/
theorem raise_smul_add (c : ℝ) (u v : PairPath) (μ : Fin 4) (s : ℝ) (y : ℍ[ℝ]) :
    raise G (c • u + v) μ s y = c • raise G u μ s y + raise G v μ s y := by
  simp only [raise, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Fin.sum_univ_three]
  module

/-! ### The linearised operator -/

/-- The path of pairs is smooth over the complement. -/
theorem IsSmoothSection.smooth {u : PairPath} (h : IsSmoothSection W u) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (u p.1).1 (‖p.2‖⁻¹ • p.2))
        {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1} ∧
      ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (u p.1).2 a (‖p.2‖⁻¹ • p.2))
        {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1} :=
  ⟨h.1, h.2.1⟩

variable (hW : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ W p.1})
  (hW1 : ∀ t, ∀ x ∈ W t, ‖x‖ = 1)
  (hG : ∀ μ ν, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => G p.1 (‖p.2‖⁻¹ • p.2) μ ν)
    {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1})
  (hGd : ∀ t, ∀ x ∈ W t, 0 < (G t x).det) (A : PairPath) (c : ℝ) {u v : PairPath}
  (hu : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (u p.1).1 (‖p.2‖⁻¹ • p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1} ∧
    ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (u p.1).2 a (‖p.2‖⁻¹ • p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1})
  (hv : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (v p.1).1 (‖p.2‖⁻¹ • p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1} ∧
    ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (v p.1).2 a (‖p.2‖⁻¹ • p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1})

include hW hW1 hG hGd hu hv in
/-- The covariant divergence is linear on smooth paths of pairs. -/
theorem divergence_smul_add {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ W t) :
    divergence G A (c • u + v) t x = c • divergence G A u t x + divergence G A v t x := by
  have g2 := fun μ ν =>
    differentiableAt_time_frame (f := fun s y => G s y μ ν) hW hW1 (hG μ ν) hx
  have u1 := differentiableAt_time_frame (f := fun s => (u s).1) hW hW1 hu.1 hx
  have v1 := differentiableAt_time_frame (f := fun s => (v s).1) hW hW1 hv.1 hx
  have u2 := fun a => differentiableAt_time_frame (f := fun s => (u s).2 a) hW hW1 (hu.2 a) hx
  have v2 := fun a => differentiableAt_time_frame (f := fun s => (v s).2 a) hW hW1 (hv.2 a) hx
  have hd : ∀ k : Fin 3, 0 < (G t (x * (Real.cos 0 • (1 : ℍ[ℝ]) + Real.sin 0 • imUnit k))).det :=
    fun k => by rw [frameCurve_zero]; exact hGd t x hx
  have dr : ∀ k : Fin 3, frameDeriv k (raise G (c • u + v) k.succ t) x =
      c • frameDeriv k (raise G u k.succ t) x + frameDeriv k (raise G v k.succ t) x := fun k => by
    simp only [frameDeriv, raise_smul_add]
    exact deriv_smul_add c
      (differentiableAt_raise (fun μ ν => (g2 μ ν).2 k) (hd k) (u1.2 k) (fun a => (u2 a).2 k) _)
      (differentiableAt_raise (fun μ ν => (g2 μ ν).2 k) (hd k) (v1.2 k) (fun a => (v2 a).2 k) _)
  have dt : deriv (fun s => raise G (c • u + v) 0 s x) t =
      c • deriv (fun s => raise G u 0 s x) t + deriv (fun s => raise G v 0 s x) t := by
    simp only [raise_smul_add]
    exact deriv_smul_add c
      (differentiableAt_raise (fun μ ν => (g2 μ ν).1) (hGd t x hx) u1.1 (fun a => (u2 a).1) _)
      (differentiableAt_raise (fun μ ν => (g2 μ ν).1) (hGd t x hx) v1.1 (fun a => (v2 a).1) _)
  simp only [divergence, dr, dt]
  simp only [raise_smul_add, Ring.lie_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    Fin.sum_univ_three]
  module

include hW hW1 hu hv in
/-- The electric part of the self-dual part of `d_A u` is linear in the smooth path `u`. -/
theorem selfDualPart_electric_smul_add {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ W t) (k : Fin 3) :
    selfDualPart G (electric A (c • u + v))
        (fun s => covCurl (A s).2 ((c • u + v) s).2) t k x =
      c • selfDualPart G (electric A u) (fun s => covCurl (A s).2 (u s).2) t k x +
        selfDualPart G (electric A v) (fun s => covCurl (A s).2 (v s).2) t k x := by
  have u1 := differentiableAt_time_frame (f := fun s => (u s).1) hW hW1 hu.1 hx
  have v1 := differentiableAt_time_frame (f := fun s => (v s).1) hW hW1 hv.1 hx
  have u2 := fun a => differentiableAt_time_frame (f := fun s => (u s).2 a) hW hW1 (hu.2 a) hx
  have v2 := fun a => differentiableAt_time_frame (f := fun s => (v s).2 a) hW hW1 (hv.2 a) hx
  have df : ∀ k : Fin 3, frameDeriv k ((c • u + v) t).1 x =
      c • frameDeriv k (u t).1 x + frameDeriv k (v t).1 x := fun k =>
    deriv_smul_add c (u1.2 k) (v1.2 k)
  have db : ∀ k a : Fin 3, frameDeriv k (((c • u + v) t).2 a) x =
      c • frameDeriv k ((u t).2 a) x + frameDeriv k ((v t).2 a) x := fun k a =>
    deriv_smul_add c ((u2 a).2 k) ((v2 a).2 k)
  have dt : ∀ a, deriv (fun s => ((c • u + v) s).2 a x) t = c • deriv (fun s => (u s).2 a x) t +
      deriv (fun s => (v s).2 a x) t := fun a => deriv_smul_add c (u2 a).1 (v2 a).1
  have de : ∀ a, electric A (c • u + v) t a x =
      c • electric A u t a x + electric A v t a x := fun a => by
    simp only [electric, covDeriv, df, dt]
    simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Ring.lie_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    module
  have dc : ∀ a, covCurl (A t).2 ((c • u + v) t).2 a x =
      c • covCurl (A t).2 (u t).2 a x + covCurl (A t).2 (v t).2 a x := fun a => by
    simp only [covCurl, db]
    simp only [Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd, Ring.lie_def, mul_add,
      add_mul, mul_smul_comm, smul_mul_assoc]
    module
  simp only [selfDualPart, starElectric, de, dc, Fin.sum_univ_three]
  module

include hW hW1 hG hGd hu hv in
/-- The operator `D_A` is linear on paths of pairs that are smooth over an open complement, when
the metric is smooth there and the derivative of the perturbation term is linear. -/
theorem cobordismOperator_smul_add {P : ℝ → Form → Form}
    (hP : ∀ t k, ∀ x ∈ W t,
      IsLinearMap ℝ fun b : Form => deriv (fun s : ℝ => P t ((A t).2 + s • b) k x) 0) :
    cobordismOperator W G P A (c • u + v) =
      c • cobordismOperator W G P A u + cobordismOperator W G P A v := by
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
    by_cases hx : x ∈ W t
  · simp [cobordismOperator, restrict, hx, divergence_smul_add hW hW1 hG hGd A c hu hv hx]
  · simp [cobordismOperator, restrict, hx]
  · have hl : deriv (fun s : ℝ => P t ((A t).2 + s • ((c • u + v) t).2) k x) 0 =
        c • deriv (fun s : ℝ => P t ((A t).2 + s • (u t).2) k x) 0 +
          deriv (fun s : ℝ => P t ((A t).2 + s • (v t).2) k x) 0 :=
      ((hP t k x hx).map_add (c • (u t).2) (v t).2).trans
        (congrArg (· + _) ((hP t k x hx).map_smul c (u t).2))
    have he : ∀ w : PairPath, (cobordismOperator W G P A w t).2 k x =
        selfDualPart G (electric A w) (fun s => covCurl (A s).2 (w s).2) t k x +
          deriv (fun s : ℝ => P t ((A t).2 + s • (w t).2) k x) 0 := fun w => by
      simp [cobordismOperator, restrict, hx]
    show _ = c • (cobordismOperator W G P A u t).2 k x + (cobordismOperator W G P A v t).2 k x
    simp only [he]
    rw [selfDualPart_electric_smul_add hW hW1 A c hu hv hx k, hl]
    module
  · simp [cobordismOperator, restrict, hx]

omit hu hv

/-! ### The norms -/

/-- The form of a positive semidefinite matrix on tuples of quaternions is nonnegative. -/
theorem sum_inner_nonneg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (w : ι → ℍ[ℝ]) : 0 ≤ ∑ i, ∑ j, M i j * ⟪w i, w j⟫ := by
  classical
  have key : ∀ f : ι → ℝ, 0 ≤ ∑ i, ∑ j, M i j * (f i * f j) := fun f => by
    have h := hM.dotProduct_mulVec_nonneg f
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm, mul_comm] using h
  have he : ∀ i j, ⟪w i, w j⟫ = (w i).re * (w j).re + (w i).imI * (w j).imI +
      (w i).imJ * (w j).imJ + (w i).imK * (w j).imK := fun i j => by
    simp [Quaternion.inner_def]
  simp only [he, mul_add, Finset.sum_add_distrib]
  have h1 := key fun i => (w i).re
  have h2 := key fun i => (w i).imI
  have h3 := key fun i => (w i).imJ
  have h4 := key fun i => (w i).imK
  linarith

/-- A square root of a quadratic expression is subadditive up to the factor `2`. -/
theorem sqrt_le_two_mul {a b d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e)
    (h : d + e = 2 * a + 2 * b) : Real.sqrt d ≤ 2 * (Real.sqrt a + Real.sqrt b) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- The norm on 1-forms of a positive definite metric is subadditive up to the factor `2` and
absolutely homogeneous. -/
theorem formNorm_add_smul {t : ℝ} {x : ℍ[ℝ]} (hp : (G t x).PosDef) (u v : PairPath) (c : ℝ) :
    formNorm G (u + v) t x ≤ 2 * (formNorm G u t x + formNorm G v t x) ∧
      formNorm G (c • u) t x = |c| * formNorm G u t x := by
  let q : PairPath → ℝ := fun w => (G t x)⁻¹ 0 0 * ‖(w t).1 x‖ ^ 2 +
    2 * ∑ l : Fin 3, (G t x)⁻¹ 0 l.succ * ⟪(w t).1 x, (w t).2 l x⟫ +
    ∑ k : Fin 3, ∑ l : Fin 3, (G t x)⁻¹ k.succ l.succ * ⟪(w t).2 k x, (w t).2 l x⟫
  have hs : ∀ l : Fin 3, (G t x)⁻¹ l.succ 0 = (G t x)⁻¹ 0 l.succ := fun l => by
    simpa using (hp.inv.1.apply l.succ 0).symm
  have hq : ∀ w, 0 ≤ q w := fun w => by
    have h := sum_inner_nonneg hp.inv.posSemidef (Fin.cons ((w t).1 x) fun l => (w t).2 l x)
    simp only [Fin.sum_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ, real_inner_self_eq_norm_sq,
      Finset.sum_add_distrib, hs, real_inner_comm ((w t).1 x)] at h
    simp only [q]
    linarith
  refine ⟨sqrt_le_two_mul (hq u) (hq v) (hq (u - v)) ?_, ?_⟩
  · simp only [q, ← real_inner_self_eq_norm_sq, Pi.add_apply, Pi.sub_apply, Prod.fst_add,
      Prod.snd_add, Prod.fst_sub, Prod.snd_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, Fin.sum_univ_three]
    ring
  · rw [show formNorm G (c • u) t x = Real.sqrt (q (c • u)) from rfl,
      show q (c • u) = c ^ 2 * q u by
        simp only [q, ← real_inner_self_eq_norm_sq, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
          real_inner_smul_left, real_inner_smul_right, Fin.sum_univ_three]
        ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
    rfl

/-- The norm on pairs of a function and a self-dual 2-form of a positive definite metric is
subadditive up to the factor `2` and absolutely homogeneous. -/
theorem selfDualNorm_add_smul {t : ℝ} {x : ℍ[ℝ]} (hp : (G t x).PosDef) (u v : PairPath) (c : ℝ) :
    selfDualNorm G (u + v) t x ≤ 2 * (selfDualNorm G u t x + selfDualNorm G v t x) ∧
      selfDualNorm G (c • u) t x = |c| * selfDualNorm G u t x := by
  let q : PairPath → ℝ := fun w => ‖(w t).1 x‖ ^ 2 +
    2 * (∑ k : Fin 3, ∑ l : Fin 3, (G t x)⁻¹ k.succ l.succ * ⟪(w t).2 k x, (w t).2 l x⟫) /
      G t x 0 0
  have hq : ∀ w, 0 ≤ q w := fun w => by
    have h := sum_inner_nonneg (hp.inv.posSemidef.submatrix Fin.succ) fun l => (w t).2 l x
    have h0 : 0 < G t x 0 0 := hp.diag_pos
    simp only [Matrix.submatrix_apply] at h
    simp only [q]
    positivity
  refine ⟨sqrt_le_two_mul (hq u) (hq v) (hq (u - v)) ?_, ?_⟩
  · simp only [q, ← real_inner_self_eq_norm_sq, Pi.add_apply, Pi.sub_apply, Prod.fst_add,
      Prod.snd_add, Prod.fst_sub, Prod.snd_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, Fin.sum_univ_three]
    ring
  · rw [show selfDualNorm G (c • u) t x = Real.sqrt (q (c • u)) from rfl,
      show q (c • u) = c ^ 2 * q u by
        simp only [q, ← real_inner_self_eq_norm_sq, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
          real_inner_smul_left, real_inner_smul_right, Fin.sum_univ_three]
        ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
    rfl

/-! ### The subspaces -/

/-- Weighted decay is closed under sums and multiples, for a norm that is subadditive up to the
factor `2` and absolutely homogeneous. -/
theorem IsWeightedDecaying.smul_add {N : PairPath → ℝ → ℍ[ℝ] → ℝ}
    (hN : ∀ t, ∀ x ∈ W t, ∀ (u v : PairPath) (c : ℝ),
      N (u + v) t x ≤ 2 * (N u t x + N v t x) ∧ N (c • u) t x = |c| * N u t x)
    {u v : PairPath} (hu : IsWeightedDecaying W N u) (hv : IsWeightedDecaying W N v) (c : ℝ) :
    IsWeightedDecaying W N (c • u + v) := by
  have hb : ∀ t, ∀ x ∈ W t, N (c • u + v) t x ≤ 2 * (|c| * N u t x + N v t x) := fun t x hx => by
    rw [← (hN t x hx u v c).2]
    exact (hN t x hx (c • u) v c).1
  refine ⟨?_, fun ε hε => ?_⟩
  · obtain ⟨⟨δ, hδ, C, hC⟩, -⟩ := hu
    obtain ⟨⟨δ', hδ', C', hC'⟩, -⟩ := hv
    refine ⟨min δ δ', lt_min hδ hδ', 2 * (|c| * |C| + |C'|), fun t ht x hx => ?_⟩
    have e : ∀ d C : ℝ, min δ δ' ≤ d →
        C * Real.exp (-d * t) ≤ |C| * Real.exp (-min δ δ' * t) := fun d C hd =>
      mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
        (abs_nonneg C)
    calc N (c • u + v) t x ≤ 2 * (|c| * N u t x + N v t x) := hb t x hx
      _ ≤ 2 * (|c| * (|C| * Real.exp (-min δ δ' * t)) + |C'| * Real.exp (-min δ δ' * t)) := by
        gcongr
        · exact (hC t ht x hx).trans (e δ C (min_le_left _ _))
        · exact (hC' t ht x hx).trans (e δ' C' (min_le_right _ _))
      _ = _ := by ring
  · obtain ⟨C, hC⟩ := hu.2 ε hε
    obtain ⟨C', hC'⟩ := hv.2 ε hε
    refine ⟨2 * (|c| * C + C'), fun t ht x hx => ?_⟩
    calc N (c • u + v) t x ≤ 2 * (|c| * N u t x + N v t x) := hb t x hx
      _ ≤ 2 * (|c| * (C * Real.exp (-ε * t)) + C' * Real.exp (-ε * t)) := by
        gcongr
        · exact hC t ht x hx
        · exact hC' t ht x hx
      _ = _ := by ring

/-- The zero path decays for a norm that vanishes on it. -/
theorem isWeightedDecaying_zero {N : PairPath → ℝ → ℍ[ℝ] → ℝ}
    (hN : ∀ t, ∀ x ∈ W t, N 0 t x = 0) : IsWeightedDecaying W N 0 :=
  ⟨⟨1, one_pos, 0, fun t _ x hx => by simp [hN t x hx]⟩,
    fun _ _ => ⟨0, fun t _ x hx => by simp [hN t x hx]⟩⟩

/-- Sums and multiples of smooth sections are smooth sections. -/
theorem IsSmoothSection.smul_add {u v : PairPath} (hu : IsSmoothSection W u)
    (hv : IsSmoothSection W v) (c : ℝ) : IsSmoothSection W (c • u + v) := by
  refine ⟨(hu.1.const_smul c).add hv.1, fun a => ((hu.2.1 a).const_smul c).add (hv.2.1 a),
    fun t x => ?_⟩
  obtain ⟨h1, h1', h2⟩ := hu.2.2 t x
  obtain ⟨k1, k1', k2⟩ := hv.2.2 t x
  refine ⟨by simp [h1, k1], fun hx => by simp [h1' hx, k1' hx], fun a => ?_⟩
  exact ⟨by simp [(h2 a).1, (k2 a).1], fun hx => by simp [(h2 a).2 hx, (k2 a).2 hx]⟩

/-- A subset that contains zero and is closed under `c • u + v` is a subspace. -/
theorem exists_submodule_eq {M : Type*} [AddCommGroup M] [Module ℝ M] {S : Set M}
    (h0 : (0 : M) ∈ S) (h : ∀ (c : ℝ), ∀ u ∈ S, ∀ v ∈ S, c • u + v ∈ S) :
    ∃ U : Submodule ℝ M, (U : Set M) = S :=
  ⟨{ carrier := S
     zero_mem' := h0
     add_mem' := fun {u v} hu hv => by simpa using h 1 u hu v hv
     smul_mem' := fun c u hu => by simpa using h c u hu 0 h0 }, rfl⟩

omit hW hW1 hG hGd in
/-- The weighted values form a subspace for a positive definite metric. -/
theorem exists_submodule_weightedCobordismTargets (hp : ∀ t, ∀ x ∈ W t, (G t x).PosDef) :
    ∃ T : Submodule ℝ PairPath, (T : Set PairPath) = weightedCobordismTargets W G :=
  exists_submodule_eq
    ⟨⟨contDiffOn_const, fun _ => contDiffOn_const, fun _ _ => by simp⟩,
      isWeightedDecaying_zero fun t x _ => by simp [selfDualNorm]⟩
    fun c _ hu _ hv => ⟨hu.1.smul_add hv.1 c,
      hu.2.smul_add (fun t x hx u v c => selfDualNorm_add_smul (hp t x hx) u v c) hv.2 c⟩

/-- Applying a field of matrices is linear. -/
theorem applyMatrix_smul_add (M : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ) (a : ℝ) (u v : Pair) :
    applyMatrix M (a • u + v) = a • applyMatrix M u + applyMatrix M v := by
  refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
    simp [applyMatrix, Fin.sum_univ_three, smul_add, smul_comm _ a] <;> module

variable {P : ℝ → Form → Form}

include hW hW1 hG in
/-- The weighted sections form a subspace for a positive definite metric, when the derivative of
the perturbation term at the model connection is linear. -/
theorem exists_submodule_weightedCobordismSections (hp : ∀ t, ∀ x ∈ W t, (G t x).PosDef)
    (hP : ∀ t k, ∀ x ∈ W t,
      IsLinearMap ℝ fun b : Form => deriv (fun s : ℝ => P t ((A t).2 + s • b) k x) 0) :
    ∃ U : Submodule ℝ PairPath, (U : Set PairPath) = weightedCobordismSections W G P A := by
  obtain ⟨T, hT⟩ := exists_submodule_weightedCobordismTargets (W := W) hp
  have hd : ∀ t, ∀ x ∈ W t, 0 < (G t x).det := fun t x hx => (hp t x hx).det_pos
  have z : IsSmoothSection W 0 := ⟨contDiffOn_const, fun _ => contDiffOn_const, fun _ _ => by simp⟩
  have h0 : cobordismOperator W G P A 0 = 0 := by
    have h := cobordismOperator_smul_add hW hW1 hG hd A 1 z.smooth z.smooth hP
    rw [one_smul, one_smul, add_zero] at h
    exact left_eq_add.1 h
  refine exists_submodule_eq ⟨z, isWeightedDecaying_zero fun t x _ => by simp [formNorm], ?_⟩
    fun c u hu v hv => ⟨hu.1.smul_add hv.1 c,
      hu.2.1.smul_add (fun t x hx u v c => formNorm_add_smul (hp t x hx) u v c) hv.2.1 c, ?_⟩
  · rw [h0, ← hT]
    exact T.zero_mem
  · rw [cobordismOperator_smul_add hW hW1 hG hd A c hu.1.smooth hv.1.smooth hP, ← hT]
    refine T.add_mem (T.smul_mem c ?_) ?_ <;> rw [← SetLike.mem_coe, hT]
    exacts [hu.2.2, hv.2.2]

include hW hW1 hG hGd in
/-- The deformed operators are linear on a space of smooth sections, for a smooth almost complex
structure. -/
theorem isLinearMap_deformedOperator {J : Gram4}
    (hJ : ∀ μ ν, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => J p.1 (‖p.2‖⁻¹ • p.2) μ ν)
      {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1})
    (hP : ∀ t k, ∀ x ∈ W t,
      IsLinearMap ℝ fun b : Form => deriv (fun s : ℝ => P t ((A t).2 + s • b) k x) 0)
    (U : Submodule ℝ PairPath) (hU : ∀ u ∈ U, IsSmoothSection W u) (s : ℝ → ℝ) :
    IsLinearMap ℝ fun u : U => deformedOperator W G P J A s u := by
  have hI : ∀ u : PairPath, IsSmoothSection W u →
      ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (oneFormStructure J u p.1).1 (‖p.2‖⁻¹ • p.2))
          {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1} ∧
        ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (oneFormStructure J u p.1).2 a (‖p.2‖⁻¹ • p.2))
          {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1} := fun u hu => by
    simp only [oneFormStructure, applyMatrix, Matrix.neg_apply, Matrix.transpose_apply,
      Fin.sum_univ_three]
    exact ⟨((hJ _ _).neg.smul hu.1).add ((((hJ _ _).neg.smul (hu.2.1 0)).add
        ((hJ _ _).neg.smul (hu.2.1 1))).add ((hJ _ _).neg.smul (hu.2.1 2))),
      fun a => ((hJ _ _).neg.smul hu.1).add ((((hJ _ _).neg.smul (hu.2.1 0)).add
        ((hJ _ _).neg.smul (hu.2.1 1))).add ((hJ _ _).neg.smul (hu.2.1 2)))⟩
  have key : ∀ (a : ℝ) (u v : U), deformedOperator W G P J A s ((a • u + v : U) : PairPath) =
      a • deformedOperator W G P J A s u + deformedOperator W G P J A s v := fun a u v => by
    have e1 : ((a • u + v : U) : PairPath) = a • (u : PairPath) + (v : PairPath) := rfl
    have e2 : oneFormStructure J (a • (u : PairPath) + (v : PairPath)) =
        a • oneFormStructure J u + oneFormStructure J v := funext fun r =>
      applyMatrix_smul_add _ a _ _
    have d1 := cobordismOperator_smul_add hW hW1 hG hGd A a (hU _ u.2).smooth (hU _ v.2).smooth hP
    have d2 := cobordismOperator_smul_add hW hW1 hG hGd A a (hI _ (hU _ u.2)) (hI _ (hU _ v.2)) hP
    funext t
    rw [e1]
    simp only [deformedOperator, valueStructure, e2, d1, d2, Pi.add_apply, Pi.smul_apply,
      applyMatrix_smul_add]
    module
  have z : deformedOperator W G P J A s 0 = 0 := by
    have h := key 1 0 0
    simp only [one_smul, add_zero, ZeroMemClass.coe_zero] at h
    exact left_eq_add.1 h
  constructor
  · intro u v
    simpa using key 1 u v
  · intro a u
    simpa [z] using key a u 0

end SingularInstanton

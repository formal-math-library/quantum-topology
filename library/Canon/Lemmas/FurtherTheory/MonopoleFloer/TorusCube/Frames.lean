/-
The linearised equation of the constants in frames that move with the spinor.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Means

/-!
# The equation of the constants in a moving frame

The linearised equation of the constants along a reducible trajectory consists of scalar equations
in a frame that moves with the spinor.  So its solutions on slow paths are known.

## Main definitions

* `TorusCube.IsSolved`: a scalar equation with exactly one slow solution, after unknowns are added
  to it or a value is prescribed.
* `TorusCube.IsMovingFrame`: the frames.

## Main results

* `TorusCube.IsMovingFrame.hasDerivAt_coordinates`: the scalar equations.
* `TorusCube.IsMovingFrame.existsUnique`: the solutions of the equation of the constants.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace FurtherTheory.TorusCube

/-- The equation `x' + c x = f`, with unknown multiples of the functions `χ` added to its right
side, has exactly one slow solution for every slow `f`.  The value of the solution at time zero is
prescribed if `E` holds. -/
def IsSolved {N : ℕ} (c : ℝ → ℝ) (χ : Fin N → ℝ → ℝ) (E : Prop) : Prop :=
  ∀ f : ℝ → ℝ, IsSlow f → ∀ y : ℝ, ∃! x : (ℝ → ℝ) × (Fin N → ℝ), IsSlow x.1 ∧
    (∀ t, HasDerivAt x.1 (f t + ∑ j, x.2 j * χ j t - c t * x.1 t) t) ∧ (E → x.1 0 = y)

namespace HasRatesAt

variable {c h : ℝ → ℝ} {a b : ℝ} (hr : HasRatesAt c h a b) {E : Prop}
include hr

/-- Nothing is added or prescribed if the limits of `c` have the same sign. -/
theorem isSolved (hab : 0 < a * b) (hE : ¬E) : IsSolved c (![] : Fin 0 → ℝ → ℝ) E := by
  intro f hf y
  have hab' := mul_pos_iff.1 hab
  obtain ⟨x, hx, hx'⟩ := hr.exists_isSlow hf (left_ne_zero_of_mul hab.ne')
    (right_ne_zero_of_mul hab.ne') (hab'.symm.imp And.left And.right)
  refine ⟨(x, ![]), ⟨hx, fun t => by simpa using hx' t, fun h => (hE h).elim⟩, ?_⟩
  rintro ⟨z, k⟩ ⟨hz, hz', -⟩
  have h0 := hr.eq_zero (hab'.imp And.left And.right) (hz.sub hx) fun t =>
    ((hz' t).fun_sub (hx' t)).congr_deriv (by simp; ring)
  exact Prod.ext (funext fun t => sub_eq_zero.1 (congrFun h0 t)) (Subsingleton.elim _ _)

/-- The value at time zero is prescribed if `c` grows from negative to positive. -/
theorem isSolved_initial (ha : a < 0) (hb : 0 < b) (hE : E) :
    IsSolved c (![] : Fin 0 → ℝ → ℝ) E := by
  intro f hf y
  obtain ⟨x, hx, hx'⟩ := hr.exists_isSlow hf ha.ne hb.ne' (.inl ha)
  have hs (C : ℝ) : IsSlow fun t => C * h t :=
    (hr.isSlow_self ha hb).smul (c := fun _ => C) contDiff_const fun _ => le_rfl
  have h0 := (hr.pos 0).ne'
  refine ⟨(fun t => x t - (x 0 - y) / h 0 * h t, ![]), ⟨hx.sub (hs _), fun t => by
    simpa using hr.hasDerivAt_sub_mul hx' _ t, fun _ => ?_⟩, ?_⟩
  · show x 0 - (x 0 - y) / h 0 * h 0 = y
    rw [div_mul_cancel₀ _ h0, sub_sub_cancel]
  rintro ⟨z, k⟩ ⟨hz, hz', hy⟩
  have h1 (t : ℝ) : HasDerivAt (fun t => (z t - x t) / h t) 0 t :=
    (hr.hasDerivAt_div (f := 0) (fun t => ((hz' t).fun_sub (hx' t)).congr_deriv
      (by simp; ring)) t).congr_deriv (by simp)
  have h2 (t : ℝ) : (z t - x t) / h t = (z 0 - x 0) / h 0 := is_const_of_deriv_eq_zero
    (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0
  refine Prod.ext (funext fun t => ?_) (Subsingleton.elim _ _)
  have h3 := (div_eq_iff (hr.pos t).ne').1 (h2 t)
  rw [show z 0 = y from hy hE] at h3
  show z t = x t - (x 0 - y) / h 0 * h t
  linear_combination h3

/-- One unknown is added if `c` falls from positive to negative. -/
theorem isSolved_unknown (ha : 0 < a) (hb : b < 0) (hE : ¬E) {χ : ℝ → ℝ} (hχ : IsSlow χ)
    (h0 : ∀ t, 0 ≤ χ t) (h1 : χ ≠ 0) : IsSolved c ![χ] E := by
  intro f hf y
  obtain ⟨k, x, hx, hx'⟩ := hr.exists_isSlow_add ha hb hχ h0 h1 hf
  refine ⟨(x, ![-k]), ⟨hx, fun t => by simpa [← sub_eq_add_neg] using hx' t,
    fun h => (hE h).elim⟩, ?_⟩
  rintro ⟨z, l⟩ ⟨hz, hz', -⟩
  obtain ⟨h2, h3⟩ := hr.eq_zero_of_add (k := l 0 + k) ha hb h0 h1 (hz.sub hx) fun t =>
    ((hz' t).fun_sub (hx' t)).congr_deriv (by simp; ring)
  refine Prod.ext (funext fun t => sub_eq_zero.1 (congrFun h3 t)) (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  exact eq_neg_of_add_eq_zero_left h2

end HasRatesAt

/-- The products of slow spinors with unit spinors are slow. -/
theorem isSlow_inner {x : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]} (hx : IsSlow x) {q : ℝ → ℍ[ℝ]}
    (hq : ContDiff ℝ ∞ q) (h : ∀ t, ‖q t‖ = 1) : IsSlow fun t => ⟪q t, (x t).2.2⟫ :=
  hx.of_le (hq.inner ℝ (contDiff_snd.comp (contDiff_snd.comp hx.contDiff))) 1 fun t =>
    (norm_inner_le_norm _ _).trans (by
      rw [h]
      gcongr
      exact (norm_snd_le _).trans (norm_snd_le _))

/-- A spinor is orthogonal to its multiple by `i`. -/
theorem inner_self_mul_unitI (q : ℍ[ℝ]) : ⟪q, q * unitI⟫ = 0 := by
  have h := inner_mul_unitI q q
  rw [real_inner_comm q (q * unitI)] at h
  exact self_eq_neg.1 h

/-- The unit spinors `p` and `n` turn into each other with the velocity `μ`, as by the flow. -/
structure IsMovingFrame (p n : ℝ → ℍ[ℝ]) (l μ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ n ∧ ContDiff ℝ ∞ μ
  norm_eq_one (t : ℝ) : ‖p t‖ = 1 ∧ ‖n t‖ = 1
  inner_eq_zero (t : ℝ) : ⟪p t, n t⟫ = 0 ∧ ⟪p t * unitI, n t⟫ = 0
  unitI_mul_mul (t : ℝ) : unitI * p t * unitI = l t • p t + μ t • n t ∧
    unitI * n t * unitI = μ t • p t - l t • n t
  hasDerivAt (t : ℝ) : HasDerivAt p (-(μ t • n t)) t ∧ HasDerivAt n (μ t • p t) t

namespace IsMovingFrame

variable {p n : ℝ → ℍ[ℝ]} {l μ : ℝ → ℝ} (F : IsMovingFrame p n l μ)
include F

/-- The spinors and their multiples by `i` are orthonormal. -/
theorem orthonormal (t : ℝ) : Orthonormal ℝ ![p t, p t * unitI, n t, n t * unitI] := by
  obtain ⟨h1, h2⟩ := F.norm_eq_one t
  obtain ⟨h3, h4⟩ := F.inner_eq_zero t
  have h5 := inner_self_mul_unitI
  have h6 (a b : ℍ[ℝ]) : ⟪a * unitI, b * unitI⟫ = ⟪a, b⟫ := by
    rw [inner_mul_unitI, mul_assoc, unitI_mul_unitI]
    simp
  have h7 (a : ℍ[ℝ]) : ‖a * unitI‖ = ‖a‖ := by
    rw [norm_mul, show ‖unitI‖ = 1 from norm_imQ_single 0, mul_one]
  have h8 := inner_mul_unitI (p t) (n t)
  rw [h4, neg_zero] at h8
  have h9 {a b : ℍ[ℝ]} (h : ⟪a, b⟫ = 0) : ⟪b, a⟫ = 0 := (real_inner_comm a b).trans h
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> simp [h1, h2, h7]
  · fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | skip
    all_goals simp [h3, h4, h5, h6, h8, h9 h3, h9 h4, h9 (h5 _), h9 h8]

/-- A quaternion is determined by its products with the frame. -/
theorem ext {a b : ℍ[ℝ]} (t : ℝ)
    (h : ∀ i, ⟪![p t, p t * unitI, n t, n t * unitI] i, a⟫ =
      ⟪![p t, p t * unitI, n t, n t * unitI] i, b⟫) : a = b :=
  InnerProductSpace.ext_inner_left_basis (basisOfOrthonormalOfCardEqFinrank
    (F.orthonormal t) (by simp [Quaternion.finrank_eq_four])) fun i => by simpa using h i

/-- The velocity is at most one. -/
theorem abs_velocity_le (t : ℝ) : |μ t| ≤ 1 := by
  have h1 := real_inner_comm (p t) (n t)
  rw [(F.inner_eq_zero t).1] at h1
  have h2 : ⟪n t, unitI * p t * unitI⟫ = μ t := by
    rw [(F.unitI_mul_mul t).1, inner_add_right, real_inner_smul_right, real_inner_smul_right, h1,
      real_inner_self_eq_norm_sq, (F.norm_eq_one t).2]
    ring
  rw [← h2]
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [norm_mul, norm_mul, show ‖unitI‖ = 1 from norm_imQ_single 0, (F.norm_eq_one t).1,
    (F.norm_eq_one t).2]
  norm_num

variable {ν : Fin 3 → ℝ} {β : ℝ} {m : ℝ → Fin 3 → ℝ} {x : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]}

/-- **The equation of the constants in the frame** consists of scalar equations. -/
theorem hasDerivAt_coordinates {t : ℝ} {x' g : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]} (hx : HasDerivAt x x' t)
    (hg : x' + constantHessian ν β (m t) (p t) (x t) = g) :
    (∀ k, HasDerivAt (fun t => (x t).2.1 k) (g.2.1 k - 4 * m t k * (x t).2.1 k) t) ∧
    HasDerivAt (fun t => ⟪p t, (x t).2.2⟫)
      (⟪p t, g.2.2⟫ - (l t + ν ⬝ᵥ m t + β) * ⟪p t, (x t).2.2⟫) t ∧
    HasDerivAt (fun t => ⟪n t, (x t).2.2⟫)
      (⟪n t, g.2.2⟫ - -2 * l t * ⟪n t, (x t).2.2⟫) t ∧
    HasDerivAt (fun t => ⟪n t * unitI, (x t).2.2⟫)
      (⟪n t * unitI, g.2.2⟫ - -2 * l t * ⟪n t * unitI, (x t).2.2⟫) t ∧
    HasDerivAt (fun t => (x t).1 + ⟪p t * unitI, (x t).2.2⟫)
      (g.1 + ⟪p t * unitI, g.2.2⟫ - 2 * μ t * ⟪n t * unitI, (x t).2.2⟫ -
        -1 * ((x t).1 + ⟪p t * unitI, (x t).2.2⟫)) t ∧
    HasDerivAt (fun t => (x t).1 - ⟪p t * unitI, (x t).2.2⟫)
      (g.1 - ⟪p t * unitI, g.2.2⟫ + 2 * μ t * ⟪n t * unitI, (x t).2.2⟫ -
        1 * ((x t).1 - ⟪p t * unitI, (x t).2.2⟫)) t := by
  subst hg
  obtain ⟨e1, e2⟩ := F.unitI_mul_mul t
  obtain ⟨d1, d2⟩ := F.hasDerivAt t
  have o := orthonormal_iff_ite.1 (F.orthonormal t)
  have e3 : unitI * (p t * unitI) * unitI = l t • (p t * unitI) + μ t • (n t * unitI) := by
    rw [← mul_assoc, e1, add_mul, smul_mul_assoc, smul_mul_assoc]
  have e4 : unitI * (n t * unitI) * unitI = μ t • (p t * unitI) - l t • (n t * unitI) := by
    rw [← mul_assoc, e2, sub_mul, smul_mul_assoc, smul_mul_assoc]
  have h1 := hasFDerivAt_fst.comp_hasDerivAt t hx
  have h2 := hasFDerivAt_snd.comp_hasDerivAt t hx
  have h3 := hasFDerivAt_snd.comp_hasDerivAt t h2
  obtain ⟨n1, n2⟩ := F.norm_eq_one t
  have hI : ‖unitI‖ = 1 := norm_imQ_single 0
  simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one] at o
  simp [n1, n2, hI] at o
  refine ⟨fun k => (hasDerivAt_pi.1 (hasFDerivAt_fst.comp_hasDerivAt t h2) k).congr_deriv ?_,
    (d1.inner ℝ h3).congr_deriv ?_, (d2.inner ℝ h3).congr_deriv ?_,
    ((d2.mul_const unitI).inner ℝ h3).congr_deriv ?_,
    (h1.fun_add ((d1.mul_const unitI).inner ℝ h3)).congr_deriv ?_,
    (h1.fun_sub ((d1.mul_const unitI).inner ℝ h3)).congr_deriv ?_⟩
  · simp [constantHessian]
  all_goals
    simp [constantHessian, inner_add_right, inner_sub_right, inner_add_left, inner_sub_left,
      real_inner_smul_right, real_inner_smul_left, inner_unitI_mul_mul, e1, e2, e3, e4, n1, hI, o,
      real_inner_comm _ (x t).2.2]
    ring

/-- **The equation of the constants is solved** as its scalar equations are. -/
theorem existsUnique {N : ℕ} {χ : Fin N → ℝ → ℝ} {E₁ : Fin 3 → Prop} {E₂ E₃ : Prop}
    (h1 : ∀ k, IsSolved (fun t => 4 * m t k) ![] (E₁ k))
    (h2 : IsSolved (fun t => -2 * l t) ![] E₂)
    (h3 : IsSolved (fun t => l t + ν ⬝ᵥ m t + β) χ E₃) {f : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]}
    (hf : IsSlow f) (y : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) :
    ∃! x : (ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) × (Fin N → ℝ), IsSlow x.1 ∧
      (∀ t, deriv x.1 t + constantHessian ν β (m t) (p t) (x.1 t) =
        f t + (∑ j, x.2 j * χ j t) • (0, 0, p t)) ∧
      (∀ k, E₁ k → (x.1 0).2.1 k = y.2.1 k) ∧
      (E₂ → ⟪n 0, (x.1 0).2.2⟫ = ⟪n 0, y.2.2⟫ ∧
        ⟪n 0 * unitI, (x.1 0).2.2⟫ = ⟪n 0 * unitI, y.2.2⟫) ∧
      (E₃ → ⟪p 0, (x.1 0).2.2⟫ = ⟪p 0, y.2.2⟫) := by
  have hconst (c : ℝ) (hc : c ≠ 0) : IsSolved (fun _ => c) ![] False := by
    have h := (hasRatesAt_crossForm c 0).isSolved (E := False) (by simpa using mul_self_pos.2 hc) id
    simpa using h
  obtain ⟨sp, sn, sμ⟩ := F.contDiff
  have hI : ‖unitI‖ = 1 := norm_imQ_single 0
  have hs1 {x : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]} (hx : IsSlow x) : IsSlow fun t => (x t).1 :=
    hx.of_le (contDiff_fst.comp hx.contDiff) 1 fun t => (norm_fst_le _).trans_eq (one_mul _).symm
  have hs2 {x : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]} (hx : IsSlow x) (k : Fin 3) :
      IsSlow fun t => (x t).2.1 k :=
    hx.of_le (contDiff_pi.1 (contDiff_fst.comp (contDiff_snd.comp hx.contDiff)) k) 1 fun t =>
      (norm_le_pi_norm _ k).trans (((norm_fst_le _).trans (norm_snd_le _)).trans_eq
        (one_mul _).symm)
  have spi := sp.mul (contDiff_const (c := unitI))
  have sni := sn.mul (contDiff_const (c := unitI))
  have np (t : ℝ) := (F.norm_eq_one t).1
  have nn (t : ℝ) := (F.norm_eq_one t).2
  have npi (t : ℝ) : ‖p t * unitI‖ = 1 := by rw [norm_mul, np, hI, one_mul]
  have nni (t : ℝ) : ‖n t * unitI‖ = 1 := by rw [norm_mul, nn, hI, one_mul]
  have hμ (t : ℝ) : |2 * μ t| ≤ 2 := by
    rw [abs_mul, abs_two]
    linarith [F.abs_velocity_le t]
  -- the scalar solutions
  choose X hX hX' using fun k => h1 k _ (hs2 hf k) (y.2.1 k)
  obtain ⟨a, ha, ha'⟩ := h3 _ (isSlow_inner hf sp np) ⟪p 0, y.2.2⟫
  obtain ⟨c, hc, hc'⟩ := h2 _ (isSlow_inner hf sn nn) ⟪n 0, y.2.2⟫
  obtain ⟨d, hd, hd'⟩ := h2 _ (isSlow_inner hf sni nni) ⟪n 0 * unitI, y.2.2⟫
  have hd2 : IsSlow fun t => 2 * μ t * d.1 t := hd.1.smul (contDiff_const.mul sμ) hμ
  have hfi := isSlow_inner hf spi npi
  obtain ⟨u, hu, hu'⟩ := hconst (-1) (by norm_num) _ (((hs1 hf).add hfi).sub hd2) 0
  obtain ⟨v, hv, hv'⟩ := hconst 1 one_ne_zero _ (((hs1 hf).sub hfi).add hd2) 0
  set x : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ] := fun t => ((u.1 t + v.1 t) / 2, fun k => (X k).1 t,
    a.1 t • p t + ((u.1 t - v.1 t) / 2) • (p t * unitI) + c.1 t • n t + d.1 t • (n t * unitI))
    with hx
  have hsq {b : ℝ → ℝ} {q : ℝ → ℍ[ℝ]} (hb : IsSlow b) (hq : ContDiff ℝ ∞ q) (h : ∀ t, ‖q t‖ = 1) :
      IsSlow fun t => b t • q t :=
    hb.of_le (hb.contDiff.smul hq) 1 fun t => by rw [norm_smul, h, mul_one, one_mul]
  have hhalf {b : ℝ → ℝ} (hb : IsSlow b) : IsSlow fun t => b t / 2 :=
    hb.of_le (hb.contDiff.div_const 2) 1 fun t => by
      rw [norm_div, one_mul, Real.norm_ofNat]
      linarith [norm_nonneg (b t)]
  have hxs : IsSlow x := (hhalf (hu.1.add hv.1)).prodMk ((isSlow_pi fun k => (hX k).1).prodMk
    ((((hsq ha.1 sp np).add (hsq (hhalf (hu.1.sub hv.1)) spi npi)).add (hsq hc.1 sn nn)).add
      (hsq hd.1 sni nni)))
  have o (t : ℝ) := orthonormal_iff_ite.1 (F.orthonormal t)
  simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one] at o
  simp [np, nn, hI] at o
  have ho (t : ℝ) : ⟪p t, (x t).2.2⟫ = a.1 t ∧ ⟪p t * unitI, (x t).2.2⟫ = (u.1 t - v.1 t) / 2 ∧
      ⟪n t, (x t).2.2⟫ = c.1 t ∧ ⟪n t * unitI, (x t).2.2⟫ = d.1 t := by
    simp [hx, inner_add_right, real_inner_smul_right, np, nn, hI, o]
  refine ⟨(x, a.2), ⟨hxs, fun t => ?_, fun k => (hX k).2.2, fun h => ?_, fun h => ?_⟩, ?_⟩
  · obtain ⟨k1, k2, k3, k4, k5, k6⟩ := F.hasDerivAt_coordinates
      (hxs.contDiff.differentiable (by simp) t).hasDerivAt
        (rfl : _ + constantHessian ν β (m t) (p t) (x t) = _)
    simp only [ho] at k2 k3 k4 k5 k6
    set g := deriv x t + constantHessian ν β (m t) (p t) (x t)
    have e1 (k : Fin 3) := (k1 k).unique ((hX k).2.1 t)
    have e2 := k2.unique (ha.2.1 t)
    have e3 := k3.unique (hc.2.1 t)
    have e4 := k4.unique (hd.2.1 t)
    have e5 := k5.unique ((hu.2.1 t).congr_of_eventuallyEq (.of_forall fun s => by
      simp only [hx]
      ring))
    have e6 := k6.unique ((hv.2.1 t).congr_of_eventuallyEq (.of_forall fun s => by
      simp only [hx]
      ring))
    simp [hx] at e1 e2 e3 e4 e5 e6
    refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) (F.ext t fun i => ?_))
    · simp
      linarith
    · simp [e1]
    · fin_cases i
      · simp [inner_add_right, real_inner_smul_right, np, e2]
      · simp [inner_add_right, real_inner_smul_right, o]
        linarith
      · simp [inner_add_right, real_inner_smul_right, o, e3]
      · simp [inner_add_right, real_inner_smul_right, o, e4]
  · exact ⟨(ho 0).2.2.1.trans (hc.2.2 h), (ho 0).2.2.2.trans (hd.2.2 h)⟩
  · exact (ho 0).1.trans (ha.2.2 h)
  rintro ⟨z, k⟩ ⟨hz, hz', z1, z2, z3⟩
  have h (t : ℝ) := F.hasDerivAt_coordinates (hz.contDiff.differentiable (by simp) t).hasDerivAt
    (hz' t)
  have u1 (k : Fin 3) := hX' k (fun t => (z t).2.1 k, ![]) ⟨hs2 hz k, fun t => by
    simpa using (h t).1 k, z1 k⟩
  have u2 := ha' (fun t => ⟪p t, (z t).2.2⟫, k) ⟨isSlow_inner hz sp np, fun t => by
    simpa [inner_add_right, real_inner_smul_right, np] using (h t).2.1, z3⟩
  have u3 := hc' (fun t => ⟪n t, (z t).2.2⟫, ![]) ⟨isSlow_inner hz sn nn, fun t => by
    simpa [inner_add_right, real_inner_smul_right, o] using (h t).2.2.1, fun h => (z2 h).1⟩
  have u4 := hd' (fun t => ⟪n t * unitI, (z t).2.2⟫, ![]) ⟨isSlow_inner hz sni nni, fun t => by
    simpa [inner_add_right, real_inner_smul_right, o] using (h t).2.2.2.1, fun h => (z2 h).2⟩
  have e4 (t : ℝ) : ⟪n t * unitI, (z t).2.2⟫ = d.1 t := congrFun (congrArg Prod.fst u4) t
  have hzi := isSlow_inner hz spi npi
  have u5 := hu' (fun t => (z t).1 + ⟪p t * unitI, (z t).2.2⟫, ![]) ⟨(hs1 hz).add hzi, fun t => by
    simpa [inner_add_right, real_inner_smul_right, o, e4] using (h t).2.2.2.2.1, False.elim⟩
  have u6 := hv' (fun t => (z t).1 - ⟪p t * unitI, (z t).2.2⟫, ![]) ⟨(hs1 hz).sub hzi, fun t => by
    simpa [inner_add_right, real_inner_smul_right, o, e4] using (h t).2.2.2.2.2, False.elim⟩
  have e2 : k = a.2 := congrArg Prod.snd u2
  refine Prod.ext (funext fun t => ?_) e2
  have e5 : (z t).1 + ⟪p t * unitI, (z t).2.2⟫ = u.1 t := congrFun (congrArg Prod.fst u5) t
  have e6 : (z t).1 - ⟪p t * unitI, (z t).2.2⟫ = v.1 t := congrFun (congrArg Prod.fst u6) t
  obtain ⟨o1, o2, o3, o4⟩ := ho t
  refine Prod.ext ?_ (Prod.ext (funext fun k => congrFun (congrArg Prod.fst (u1 k)) t)
    (F.ext t fun i => ?_))
  · show (z t).1 = (u.1 t + v.1 t) / 2
    linarith
  · fin_cases i
    · exact (congrFun (congrArg Prod.fst u2) t).trans o1.symm
    · refine Eq.trans ?_ o2.symm
      show ⟪p t * unitI, (z t).2.2⟫ = _
      linarith
    · exact (congrFun (congrArg Prod.fst u3) t).trans o3.symm
    · exact (e4 t).trans o4.symm

/-- **The kernel** is not changed by the unknowns: these are its elements inside the boundary. -/
theorem exists_solution {N : ℕ} {χ : Fin N → ℝ → ℝ} {E₁ : Fin 3 → Prop} {E₂ E₃ : Prop}
    (h1 : ∀ k, IsSolved (fun t => 4 * m t k) ![] (E₁ k))
    (h2 : IsSolved (fun t => -2 * l t) ![] E₂)
    (h3 : IsSolved (fun t => l t + ν ⬝ᵥ m t + β) χ E₃) {y : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]}
    (hy : E₃ → ⟪p 0, y.2.2⟫ = 0) :
    ∃ x : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ], IsSlow x ∧
      (∀ t, deriv x t + constantHessian ν β (m t) (p t) (x t) = 0) ∧
      (∀ k, E₁ k → (x 0).2.1 k = y.2.1 k) ∧
      (E₂ → ⟪n 0, (x 0).2.2⟫ = ⟪n 0, y.2.2⟫ ∧
        ⟪n 0 * unitI, (x 0).2.2⟫ = ⟪n 0 * unitI, y.2.2⟫) ∧ ∀ t, ⟪p t, (x t).2.2⟫ = 0 := by
  have s0 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] : IsSlow (0 : ℝ → V) :=
    ⟨contDiff_const, ⟨1, one_pos, 0, by simp⟩, fun η _ => ⟨0, by simp⟩⟩
  obtain ⟨⟨x, k⟩, ⟨hx, ex, i1, i2, i3⟩, -⟩ := F.existsUnique h1 h2 h3 s0 y
  have hk := (h3 0 s0 0).unique (y₁ := (fun t => ⟪p t, (x t).2.2⟫, k)) (y₂ := (0, 0))
    ⟨isSlow_inner hx F.contDiff.1 fun t => (F.norm_eq_one t).1, fun t => by
      simpa [real_inner_smul_right, (F.norm_eq_one t).1] using
        (F.hasDerivAt_coordinates (hx.contDiff.differentiable (by simp) t).hasDerivAt (ex t)).2.1,
      fun h => (i3 h).trans (hy h)⟩ ⟨s0, fun t => by simp, fun _ => rfl⟩
  have hk' : k = 0 := congrArg Prod.snd hk
  refine ⟨x, hx, fun t => ?_, i1, i2, congrFun (congrArg Prod.fst hk)⟩
  simpa [hk'] using ex t

end IsMovingFrame

end FurtherTheory.TorusCube

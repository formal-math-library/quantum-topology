/-
The standard instanton on the cylinder over the 3-sphere: the decay of its distance to its ends,
decaying paths of pairs of forms, and the linearised operator on left-invariant sections.
-/
import Canon.InstantonFloer.Trajectory
import Canon.Lemmas.InstantonFloer.LeftInvariant

/-!
# The standard instanton on `ℝ × S³` and its linearised operator

The path `A(t) = φ(t) θ`, with `θ` the Maurer-Cartan form of the 3-sphere of unit quaternions and
`φ(t) = 1 / (1 + exp(-2t))`, solves the equation of the unperturbed Chern-Simons flow for the
round metric and joins the zero connection to the flat connection `θ`.  This file has the decay
of the path to its two ends and its linearised operator; that it is a trajectory is in
`Canon.Lemmas.InstantonFloer.FlowLine`.

## Main results

* `SingularInstanton.isExpSmall_thetaPair_Iic`, `SingularInstanton.isExpSmall_thetaPair_Ici`:
  the pairs `(0, P(φ(t)) θ)` are exponentially small on a half-line when the polynomial `P`
  vanishes at the limit of `φ` there.
* `SingularInstanton.isExpSmall_zero`: the zero path is exponentially small.
* `SingularInstanton.linearizedOperator_standardInstanton_thetaPair`: the linearised operator of the
  instanton on the left-invariant sections is `d/dt + 4 φ - 2`.
* `SingularInstanton.linearizedOperator_restrict_sphere`: over the whole sphere the linearised
  operator only sees the values of a section on the sphere.
* `SingularInstanton.linearizedOperator_standardInstanton_translationMode`: the linearised operator
  annihilates the smooth decaying section `(0, ∂A/∂t)`.
-/

open scoped Quaternion ContDiff RealInnerProductSpace
open Metric Polynomial

noncomputable section

namespace SingularInstanton

/-! ### Decay of the pairs `(0, P(φ(t)) θ)` -/

/-- The time derivative of the path `(0, g(t) θ)` is `(0, g'(t) θ)`. -/
theorem timeDeriv_thetaPair {g : ℝ → ℝ} {g' t : ℝ} (h : HasDerivAt g g' t) :
    timeDeriv (fun s => thetaPair (g s)) t = thetaPair g' :=
  Prod.ext (funext fun x => deriv_thetaPair_fst g t x)
    (funext fun a => funext fun x => deriv_thetaPair_snd h a x)

/-- The iterated time derivatives of the path `(0, P(φ(t)) θ)`, for `φ(t) = σ(2t)`, are given by
the iterates of `sigmoidStep` on `P`. -/
theorem iterate_timeDeriv_thetaPair (P : ℝ[X]) (j : ℕ) :
    timeDeriv^[j] (fun s => thetaPair (P.eval (Real.sigmoid (2 * s)))) =
      fun s => thetaPair ((sigmoidStep^[j] P).eval (Real.sigmoid (2 * s))) := by
  induction j generalizing P with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext t
    exact timeDeriv_thetaPair (hasDerivAt_eval_sigmoid P t)

/-- The pairs `(0, P(φ(t)) θ)` are exponentially small for `t ≤ 0` when the polynomial `P` is
divisible by `X`. -/
theorem isExpSmall_thetaPair_Iic (V : Set ℍ[ℝ]) {P : ℝ[X]} (h : X ∣ P) :
    IsExpSmall V 1 0 (Set.Iic 0) fun t => thetaPair (P.eval (Real.sigmoid (2 * t))) := by
  refine ⟨2, by norm_num, fun j l => ?_⟩
  obtain ⟨C, hC⟩ := exists_abs_eval_sigmoid_le_of_X_dvd (X_dvd_iterate_sigmoidStep h j)
  refine ⟨Real.sqrt 3 * (2 ^ l * C), fun t ht x _ => ?_⟩
  rw [iterate_timeDeriv_thetaPair, iterate_extendedHessian_one_zero_thetaPair,
    pairNorm_one_thetaPair, abs_mul, abs_pow, abs_neg, abs_two,
    (abs_of_nonpos (Set.mem_Iic.1 ht) : |t| = -t), mul_assoc, mul_assoc]
  have h2 := hC (2 * t)
  rw [show -2 * -t = 2 * t by ring]
  gcongr

/-- The pairs `(0, P(φ(t)) θ)` are exponentially small for `t ≥ 0` when the polynomial `P` is
divisible by `1 - X`. -/
theorem isExpSmall_thetaPair_Ici (V : Set ℍ[ℝ]) {P : ℝ[X]} (h : (1 - X) ∣ P) :
    IsExpSmall V 1 0 (Set.Ici 0) fun t => thetaPair (P.eval (Real.sigmoid (2 * t))) := by
  refine ⟨2, by norm_num, fun j l => ?_⟩
  obtain ⟨C, hC⟩ :=
    exists_abs_eval_sigmoid_le_of_one_sub_X_dvd (one_sub_X_dvd_iterate_sigmoidStep h j)
  refine ⟨Real.sqrt 3 * (2 ^ l * C), fun t ht x _ => ?_⟩
  rw [iterate_timeDeriv_thetaPair, iterate_extendedHessian_one_zero_thetaPair,
    pairNorm_one_thetaPair, abs_mul, abs_pow, abs_neg, abs_two,
    (abs_of_nonneg (Set.mem_Ici.1 ht) : |t| = t), mul_assoc, mul_assoc]
  have h2 := hC (2 * t)
  rw [show -2 * t = -(2 * t) by ring]
  gcongr

/-- The pairs `(0, P(φ(t)) θ)` are exponentially small on the whole line when the polynomial `P`
is divisible by `X` and by `1 - X`. -/
theorem isExpSmall_thetaPair_univ (V : Set ℍ[ℝ]) {P : ℝ[X]} (h0 : X ∣ P) (h1 : (1 - X) ∣ P) :
    IsExpSmall V 1 0 Set.univ fun t => thetaPair (P.eval (Real.sigmoid (2 * t))) := by
  refine ⟨2, by norm_num, fun j l => ?_⟩
  obtain ⟨C, hC⟩ := exists_abs_eval_sigmoid_le_of_X_dvd (X_dvd_iterate_sigmoidStep h0 j)
  obtain ⟨C', hC'⟩ :=
    exists_abs_eval_sigmoid_le_of_one_sub_X_dvd (one_sub_X_dvd_iterate_sigmoidStep h1 j)
  refine ⟨Real.sqrt 3 * (2 ^ l * max C C'), fun t _ x _ => ?_⟩
  rw [iterate_timeDeriv_thetaPair, iterate_extendedHessian_one_zero_thetaPair,
    pairNorm_one_thetaPair, abs_mul, abs_pow, abs_neg, abs_two, mul_assoc, mul_assoc]
  have h2 : |(sigmoidStep^[j] P).eval (Real.sigmoid (2 * t))| ≤
      max C C' * Real.exp (-2 * |t|) := by
    rcases le_total t 0 with ht | ht
    · rw [abs_of_nonpos ht, show -2 * -t = 2 * t by ring]
      exact (hC (2 * t)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · rw [abs_of_nonneg ht, show -2 * t = -(2 * t) by ring]
      exact (hC' (2 * t)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  gcongr

/-! ### The distance of the standard instanton to its ends -/

/-- The difference of the standard instanton and the zero connection, as a path of pairs:
`(0, φ(t) θ)`. -/
theorem pair_standardInstanton_sub_zero :
    (fun t => ((0 : ℍ[ℝ] → ℍ[ℝ]), standardInstanton t - 0)) =
      fun t => thetaPair ((X : ℝ[X]).eval (Real.sigmoid (2 * t))) := by
  funext t
  refine Prod.ext rfl ?_
  funext a x
  simp [thetaPair, standardInstanton]

/-- The difference of the standard instanton and the Maurer-Cartan form, as a path of pairs:
`(0, (φ(t) - 1) θ)`. -/
theorem pair_standardInstanton_sub_theta :
    (fun t => ((0 : ℍ[ℝ] → ℍ[ℝ]), standardInstanton t - fun a _ => imUnit a)) =
      fun t => thetaPair ((X - 1 : ℝ[X]).eval (Real.sigmoid (2 * t))) := by
  funext t
  refine Prod.ext rfl ?_
  funext a x
  simp [thetaPair, standardInstanton, sub_smul]

/-! ### The zero path -/

/-- The zero path of pairs is exponentially small. -/
theorem isExpSmall_zero (V : Set ℍ[ℝ]) (G : Gram) (A₀ : Form) (S : Set ℝ) :
    IsExpSmall V G A₀ S fun _ => 0 := by
  have h1 : timeDeriv (fun _ => (0 : Pair)) = fun _ => 0 := by
    funext t
    refine Prod.ext ?_ ?_
    · funext x
      simp [timeDeriv]
    · funext a x
      simp [timeDeriv]
  have h2 : ∀ j : ℕ, timeDeriv^[j] (fun _ => (0 : Pair)) = fun _ => 0 := fun j =>
    Function.iterate_fixed h1 j
  have h3 : ∀ l : ℕ, (extendedHessian G A₀)^[l] 0 = 0 := fun l =>
    Function.iterate_fixed (extendedHessian_zero G A₀) l
  refine ⟨1, one_pos, fun j l => ⟨0, fun t _ x _ => ?_⟩⟩
  rw [h2, h3, pairNorm_zero, zero_mul]

/-! ### Convergence to the ends, for the round metric -/

/-- A path of pairs `(0, b(t))` that is exponentially small on `[0, ∞)` for the round metric
tends to zero at every point of `V`. -/
theorem IsExpSmall.tendsto_atTop {V : Set ℍ[ℝ]} {A₀ : Form} {b : ℝ → Form}
    (h : IsExpSmall V 1 A₀ (Set.Ici 0) fun t => (0, b t)) (a : Fin 3) {x : ℍ[ℝ]} (hx : x ∈ V) :
    Filter.Tendsto (fun t => b t a x) Filter.atTop (nhds 0) := by
  obtain ⟨δ, hδ, hC⟩ := h
  obtain ⟨C, hC⟩ := hC 0 0
  exact tendsto_atTop_of_pairNorm_le hδ (fun t ht => hC t ht x hx) a

/-- A path of pairs `(0, b(t))` that is exponentially small on `(-∞, 0]` for the round metric
tends to zero at every point of `V`. -/
theorem IsExpSmall.tendsto_atBot {V : Set ℍ[ℝ]} {A₀ : Form} {b : ℝ → Form}
    (h : IsExpSmall V 1 A₀ (Set.Iic 0) fun t => (0, b t)) (a : Fin 3) {x : ℍ[ℝ]} (hx : x ∈ V) :
    Filter.Tendsto (fun t => b t a x) Filter.atBot (nhds 0) := by
  obtain ⟨δ, hδ, hC⟩ := h
  obtain ⟨C, hC⟩ := hC 0 0
  exact tendsto_atBot_of_pairNorm_le hδ (fun t ht => hC t ht x hx) a

/-! ### The linearised operator -/

/-- The linearised operator of the standard instanton on the left-invariant sections: it carries
`g(t) θ` to `(g' + (4 φ - 2) g) θ` on the sphere. -/
theorem linearizedOperator_standardInstanton_thetaPair {g : ℝ → ℝ} {g' t : ℝ}
    (h : HasDerivAt g g' t) :
    linearizedOperator (sphere 0 1) 1 (fun _ => 0) standardInstanton (fun s => thetaPair (g s)) t =
      restrict (sphere 0 1) (thetaPair (g' + (4 * Real.sigmoid (2 * t) - 2) * g t)) := by
  rw [linearizedOperator, timeDeriv_thetaPair h, perturbedHessian_zero_sphere,
    show standardInstanton t = fun a _ => Real.sigmoid (2 * t) • imUnit a from rfl,
    extendedHessian_one_thetaPair,
    thetaPair_add]

/-- The linearised operator of the constant path at the zero connection on the left-invariant
sections: it carries `g(t) θ` to `(g' - 2 g) θ` on the sphere. -/
theorem linearizedOperator_zero_thetaPair {g : ℝ → ℝ} {g' t : ℝ} (h : HasDerivAt g g' t) :
    linearizedOperator (sphere 0 1) 1 (fun _ => 0) (fun _ => 0) (fun s => thetaPair (g s)) t =
      restrict (sphere 0 1) (thetaPair (g' - 2 * g t)) := by
  rw [linearizedOperator, timeDeriv_thetaPair h, perturbedHessian_zero_sphere,
    extendedHessian_one_zero_thetaPair, thetaPair_add, sub_eq_add_neg, neg_mul]

/-- On the sphere, a pair cut off outside the sphere has the values of the pair. -/
theorem restrict_sphere_apply (w : Pair) (y : ℍ[ℝ]) (hy : ‖y‖ = 1) :
    (restrict (sphere 0 1) w).1 y = w.1 y ∧ ∀ a, (restrict (sphere 0 1) w).2 a y = w.2 a y := by
  have hy' : y ∈ sphere (0 : ℍ[ℝ]) 1 := mem_sphere_zero_iff_norm.2 hy
  exact ⟨Set.indicator_of_mem hy' _, fun a => Set.indicator_of_mem hy' _⟩

/-- Cutting a path of pairs off outside a set commutes with the time derivative. -/
theorem timeDeriv_restrict (V : Set ℍ[ℝ]) (w : PairPath) (t : ℝ) :
    timeDeriv (fun s => restrict V (w s)) t = restrict V (timeDeriv w t) := by
  refine Prod.ext ?_ ?_
  · funext x
    by_cases hx : x ∈ V
    · simp [timeDeriv, restrict, hx]
    · simp [timeDeriv, restrict, hx]
  · funext a x
    by_cases hx : x ∈ V
    · simp [timeDeriv, restrict, hx]
    · simp [timeDeriv, restrict, hx]

/-- Cutting a path of pairs off outside a set commutes with the iterated time derivatives. -/
theorem iterate_timeDeriv_restrict (V : Set ℍ[ℝ]) (w : PairPath) (j : ℕ) :
    timeDeriv^[j] (fun s => restrict V (w s)) = fun s => restrict V (timeDeriv^[j] w s) := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext t
    exact timeDeriv_restrict V w t

/-- Two pairs with the same values on a set have the same cut-off outside the set. -/
theorem restrict_congr {V : Set ℍ[ℝ]} {w w' : Pair}
    (h : ∀ y ∈ V, w.1 y = w'.1 y ∧ ∀ a, w.2 a y = w'.2 a y) : restrict V w = restrict V w' := by
  refine Prod.ext ?_ ?_
  · exact Set.indicator_congr fun y hy => (h y hy).1
  · funext a
    exact Set.indicator_congr fun y hy => (h y hy).2 a

/-- Without perturbation, the linearised operator of a path of connections over the whole sphere
only sees the values of a section on the sphere. -/
theorem linearizedOperator_restrict_sphere (G : Gram) (A : ℝ → Form) (w : PairPath) (t : ℝ) :
    linearizedOperator (sphere 0 1) G (fun _ => 0) A (fun s => restrict (sphere 0 1) (w s)) t =
      linearizedOperator (sphere 0 1) G (fun _ => 0) A w t := by
  rw [linearizedOperator, linearizedOperator, timeDeriv_restrict, perturbedHessian_zero_sphere,
    perturbedHessian_zero_sphere]
  refine restrict_congr fun y hy => ?_
  have hy' : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
  have h1 := restrict_sphere_apply (timeDeriv w t) y hy'
  have h2 := extendedHessian_congr_sphere G (A t) (restrict_sphere_apply (w t)) y hy'
  refine ⟨?_, fun a => ?_⟩
  · show (restrict (sphere 0 1) (timeDeriv w t)).1 y +
      (extendedHessian G (A t) (restrict (sphere 0 1) (w t))).1 y =
        (timeDeriv w t).1 y + (extendedHessian G (A t) (w t)).1 y
    rw [h1.1, h2.1]
  · show (restrict (sphere 0 1) (timeDeriv w t)).2 a y +
      (extendedHessian G (A t) (restrict (sphere 0 1) (w t))).2 a y =
        (timeDeriv w t).2 a y + (extendedHessian G (A t) (w t)).2 a y
    rw [h1.2, h2.2]

/-! ### Decaying sections and the translation mode -/

/-- Exponential smallness over the sphere is kept when the pairs are cut off outside the
sphere. -/
theorem IsExpSmall.restrict_sphere {G : Gram} {A₀ : Form} {S : Set ℝ} {w : PairPath}
    (h : IsExpSmall (sphere 0 1) G A₀ S w) :
    IsExpSmall (sphere 0 1) G A₀ S fun t => restrict (sphere 0 1) (w t) := by
  obtain ⟨δ, hδ, hC⟩ := h
  refine ⟨δ, hδ, fun j l => ?_⟩
  obtain ⟨C, hC⟩ := hC j l
  refine ⟨C, fun t ht x hx => ?_⟩
  have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  have h1 := iterate_extendedHessian_congr_sphere G A₀ l
    (restrict_sphere_apply (timeDeriv^[j] w t)) x hx'
  have h2 : pairNorm G
      ((extendedHessian G A₀)^[l] (timeDeriv^[j] (fun s => restrict (sphere 0 1) (w s)) t)) x =
        pairNorm G ((extendedHessian G A₀)^[l] (timeDeriv^[j] w t)) x := by
    rw [iterate_timeDeriv_restrict]
    simp only [pairNorm, h1.1, h1.2]
  rw [h2]
  exact hC t ht x hx

/-- The function of the pair `(0, r θ)` cut off outside a set is zero. -/
theorem restrict_thetaPair_fst (V : Set ℍ[ℝ]) (r : ℝ) : (restrict V (thetaPair r)).1 = 0 := by
  funext x
  simp [restrict, thetaPair]

/-- The 1-form of the pair `(0, r θ)` cut off outside a set, at a point of the set. -/
theorem restrict_thetaPair_snd_of_mem {V : Set ℍ[ℝ]} (r : ℝ) (a : Fin 3) {x : ℍ[ℝ]}
    (hx : x ∈ V) : (restrict V (thetaPair r)).2 a x = r • imUnit a :=
  Set.indicator_of_mem hx _

/-- The 1-form of the pair `(0, r θ)` cut off outside a set vanishes outside the set. -/
theorem restrict_thetaPair_snd_of_notMem {V : Set ℍ[ℝ]} (r : ℝ) (a : Fin 3) {x : ℍ[ℝ]}
    (hx : x ∉ V) : (restrict V (thetaPair r)).2 a x = 0 :=
  Set.indicator_of_notMem hx _

/-- The pair `(0, 0 θ)` cut off outside a set is zero. -/
theorem restrict_thetaPair_zero (V : Set ℍ[ℝ]) : restrict V (thetaPair 0) = 0 := by
  refine Prod.ext (restrict_thetaPair_fst V 0) ?_
  funext a x
  by_cases hx : x ∈ V
  · rw [restrict_thetaPair_snd_of_mem 0 a hx, zero_smul]
    rfl
  · rw [restrict_thetaPair_snd_of_notMem 0 a hx]
    rfl

/-- The paths `t ↦ (0, P(φ(t)) θ)`, cut off outside the sphere, are smooth decaying sections
over the cylinder `ℝ × S³` when the polynomial `P` is divisible by `X` and by `1 - X`. -/
theorem restrict_thetaPair_mem_sections {P : ℝ[X]} (h0 : X ∣ P) (h1 : (1 - X) ∣ P) :
    (fun t => restrict (sphere 0 1) (thetaPair (P.eval (Real.sigmoid (2 * t))))) ∈
      sections (sphere 0 1) 1 0 := by
  refine ⟨?_, fun a => ?_, fun t x => ⟨?_, fun _ => ?_, fun a => ⟨?_, fun hx => ?_⟩⟩,
    (isExpSmall_thetaPair_univ _ h0 h1).restrict_sphere⟩
  · refine contDiffOn_const (c := (0 : ℍ[ℝ])) |>.congr fun p _ => ?_
    exact congrFun (restrict_thetaPair_fst _ _) _
  · have hP : ContDiff ℝ ∞ fun y : ℝ => P.eval y := by
      simpa using P.contDiff_aeval (𝕜 := ℝ) ∞
    have h : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => P.eval (Real.sigmoid (2 * p.1)) • imUnit a :=
      (hP.comp ((contDiff_sigmoid.of_le le_top).comp
        (contDiff_const.mul contDiff_fst))).smul contDiff_const
    refine h.contDiffOn.congr fun p hp => ?_
    exact restrict_thetaPair_snd_of_mem _ a (show ‖p.2‖⁻¹ • p.2 ∈ sphere (0 : ℍ[ℝ]) 1 from hp)
  · show ((restrict (sphere 0 1) (thetaPair (P.eval (Real.sigmoid (2 * t))))).1 x).re = 0
    rw [restrict_thetaPair_fst]
    rfl
  · show (restrict (sphere 0 1) (thetaPair (P.eval (Real.sigmoid (2 * t))))).1 x = 0
    rw [restrict_thetaPair_fst]
    rfl
  · show ((restrict (sphere 0 1) (thetaPair (P.eval (Real.sigmoid (2 * t))))).2 a x).re = 0
    by_cases hx : x ∈ sphere (0 : ℍ[ℝ]) 1
    · rw [restrict_thetaPair_snd_of_mem _ a hx, Quaternion.re_smul, re_imUnit, smul_zero]
    · rw [restrict_thetaPair_snd_of_notMem _ a hx, Quaternion.re_zero]
  · exact restrict_thetaPair_snd_of_notMem _ a hx

/-- The time derivative `(0, ∂A/∂t)` of the standard instanton `A`, cut off outside the sphere:
the generator of the translations of the instanton. -/
def translationMode : PairPath := fun t =>
  restrict (sphere 0 1) (timeDeriv (fun s => (0, standardInstanton s)) t)

/-- The generator of the translations of the standard instanton is `2 φ (1 - φ) θ` on the
sphere. -/
theorem translationMode_eq :
    translationMode = fun t =>
      restrict (sphere 0 1) (thetaPair ((sigmoidStep X).eval (Real.sigmoid (2 * t)))) := by
  funext t
  have h : (fun s => ((0 : ℍ[ℝ] → ℍ[ℝ]), standardInstanton s)) =
      fun s => thetaPair ((X : ℝ[X]).eval (Real.sigmoid (2 * s))) := by
    funext s
    refine Prod.ext rfl ?_
    funext a x
    simp [thetaPair, standardInstanton]
  rw [translationMode, h, timeDeriv_thetaPair (hasDerivAt_eval_sigmoid X t)]

/-- The generator of the translations of the standard instanton is a smooth decaying section. -/
theorem translationMode_mem_sections : translationMode ∈ sections (sphere 0 1) 1 0 := by
  rw [translationMode_eq]
  exact restrict_thetaPair_mem_sections (Dvd.intro_left _ rfl |>.mul_right _ |>.mul_right _)
    ((Dvd.intro_left _ rfl).mul_right _)

/-- The generator of the translations of the standard instanton does not vanish: at the time `0`
its 1-form has the component `u₀ / 2` at the point `1`. -/
theorem translationMode_apply : (translationMode 0).2 0 1 = (1 / 2 : ℝ) • imUnit 0 := by
  rw [translationMode_eq]
  have h : (1 : ℍ[ℝ]) ∈ sphere (0 : ℍ[ℝ]) 1 := by simp
  rw [restrict_thetaPair_snd_of_mem _ 0 h]
  congr 1
  simp only [sigmoidStep, mul_zero, Real.sigmoid_zero, eval_mul, eval_C, eval_X, eval_sub,
    eval_one, derivative_X]
  norm_num

/-- The linearised operator of the standard instanton annihilates the generator of the
translations. -/
theorem linearizedOperator_standardInstanton_translationMode :
    linearizedOperator (sphere 0 1) 1 (fun _ => 0) standardInstanton translationMode =
      fun _ => 0 := by
  funext t
  rw [translationMode_eq, linearizedOperator_restrict_sphere,
    linearizedOperator_standardInstanton_thetaPair (hasDerivAt_eval_sigmoid (sigmoidStep X) t)]
  have h : (sigmoidStep (sigmoidStep X)).eval (Real.sigmoid (2 * t)) +
      (4 * Real.sigmoid (2 * t) - 2) * (sigmoidStep X).eval (Real.sigmoid (2 * t)) = 0 := by
    simp [sigmoidStep]
    ring
  rw [h, restrict_thetaPair_zero]

end SingularInstanton

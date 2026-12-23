/-
Point singularities of anti-self-dual connections of finite energy are removable.
-/
import Canon.Lemmas.Gauge.CurvatureEstimates.AntiSelfDual
import Canon.Lemmas.Gauge.CurvatureEstimates.SpecialUnitary
import Canon.Lemmas.Gauge.MatrixBundle.SpecialUnitaryCurve
import Canon.Lemmas.Gauge.RemovableSingularity.CurvatureBound
import Canon.Lemmas.Gauge.RemovableSingularity.PunctureGauge
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Removable singularities

An anti-self-dual `SU(2)` connection form on a punctured ball of a chart which is orthonormal at
the centre, with integrable squared curvature, becomes smooth over the centre in a gauge defined on
a smaller punctured ball.

## Main results

* `Gauge.RemovableSingularity.exists_gauge_extends_of_bounded`: bounded covariant derivatives
  of the curvature suffice.
* `Gauge.RemovableSingularity.exists_gauge_extends_of_antiSelfDual`: the theorem.
-/

open Set Metric Filter Topology Matrix MeasureTheory
open Gauge.RadialGauge Gauge.CurvatureEstimates
open scoped ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Gauge.RemovableSingularity

/-- The derivative of the determinant of a complex `2 × 2` matrix. -/
theorem fderiv_det_two (g v : Matrix (Fin 2) (Fin 2) ℂ) :
    fderiv ℝ (fun g : Matrix (Fin 2) (Fin 2) ℂ => g.det) g v = (adjugate g * v).trace := by
  have he : ∀ i j, HasFDerivAt (fun g : Matrix (Fin 2) (Fin 2) ℂ => g i j)
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)) g := fun i j =>
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).hasFDerivAt
  have h := ((he 0 0).fun_mul (he 1 1)).fun_sub ((he 0 1).fun_mul (he 1 0))
  rw [show (fun g : Matrix (Fin 2) (Fin 2) ℂ => g.det) =
    fun g => g 0 0 * g 1 1 - g 0 1 * g 1 0 from funext Matrix.det_fin_two, HasFDerivAt.fderiv h]
  simp [adjugate_fin_two, Matrix.trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

/-- The determinant is differentiable. -/
theorem differentiable_det_two :
    Differentiable ℝ fun g : Matrix (Fin 2) (Fin 2) ℂ => g.det := by
  have he : ∀ i j, Differentiable ℝ fun g : Matrix (Fin 2) (Fin 2) ℂ => g i j := fun i j =>
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).differentiable
  rw [show (fun g : Matrix (Fin 2) (Fin 2) ℂ => g.det) =
    fun g => g 0 0 * g 1 1 - g 0 1 * g 1 0 from funext Matrix.det_fin_two]
  exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))

/-- The right action of a traceless matrix preserves the determinant. -/
theorem fderiv_det_two_mul {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.trace = 0)
    (g : Matrix (Fin 2) (Fin 2) ℂ) :
    fderiv ℝ (fun g : Matrix (Fin 2) (Fin 2) ℂ => g.det) g (X * g) = 0 := by
  rw [fderiv_det_two, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_adjugate,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hX, smul_zero]

/-- A change of gauge with values in `SU(2)` keeps the values of a form in the Lie algebra. -/
theorem transformed_mem_lieAlgebra {U : Set (Space 4)} (hU : IsOpen U)
    {u A : Space 4 → Matrix (Fin 2) (Fin 2) ℂ} (hu : DifferentiableOn ℝ u U)
    (huU : ∀ y ∈ U, u y ∈ specialUnitaryGroup (Fin 2) ℂ)
    {x : Space 4} (hx : x ∈ U) (hA : A x ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ))
    (v : Space 4) : transformed u A v x ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  refine Matrix.add_mem_lieAlgebra (Matrix.conj_mem_lieAlgebra (huU x hx) hA) ?_
  have hγ : HasDerivAt (fun t : ℝ => u (x + t • v)) (fderiv ℝ u x v) 0 :=
    ((hu x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt.hasLineDerivAt v
  have hev : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ U :=
    (by fun_prop : Continuous fun t : ℝ => x + t • v).continuousAt.preimage_mem_nhds
      (by simpa using hU.mem_nhds hx)
  simpa using Matrix.logDeriv_mem_lieAlgebra uniqueDiffWithinAt_univ (mem_univ 0)
    hγ.hasDerivWithinAt (by simpa using hev.mono fun t ht => huU _ ht)

/-- The curvature is nearly anti-self-dual near the centre of a chart which is orthonormal
there. -/
theorem exists_isNearlyAsd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {β : InvariantBracket V} {W U : Set (Space 4)} (hW : IsOpen W)
    {G : Fin 4 → Fin 4 → Space 4 → ℝ} {ρ : Space 4 → ℝ} (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) W)
    (hρ : ContDiffOn ℝ ∞ ρ W) {K : Set (Space 4)} (hK : IsCompact K) (hKW : K ⊆ W) (hUK : U ⊆ K)
    {ν : ℝ} (hν : ∀ x ∈ U, ∀ i j r s : Fin 4, |(if i = r ∧ j = s then 1 else 0) -
      ρ x * (G i r x * G j s x)| ≤ ν)
    {a : Fin 4 → Space 4 → V}
    (hASD : ∀ x ∈ U, ∀ p q, ρ x • ∑ r, ∑ s, (G p r x * G q s x) • curv β a r s x =
      -dualForm (fun i j => curv β a i j x) p q) :
    ∃ C, IsNearlyAsd β U a ν C := by
  set j : Fin 3 → Fin 4 := ![1, 2, 3]
  set w : Fin 3 → Fin 4 → Fin 4 → Space 4 → ℝ := fun m p q x =>
    (if 0 = p ∧ j m = q then 1 else 0) - ρ x * (G 0 p x * G (j m) q x) with hw_def
  have hw : ∀ m p q, ContDiffOn ℝ ∞ (w m p q) W := fun m p q =>
    contDiffOn_const.sub (hρ.mul ((hG 0 p).mul (hG (j m) q)))
  have hb : ∀ m p q k, ∃ C, ∀ x ∈ K, ‖pd k (w m p q) x‖ ≤ C := fun m p q k =>
    hK.exists_bound_of_continuousOn ((contDiffOn_pd hW (hw m p q) k).continuousOn.mono hKW)
  choose B hB using hb
  refine ⟨∑ m, ∑ p, ∑ q, ∑ k, |B m p q k|, w, fun m p q => (hw m p q).mono (hUK.trans hKW),
    fun m p q x hx => ⟨hν x hx _ _ _ _, fun k => ?_⟩, fun m x hx => ?_⟩
  · rw [← Real.norm_eq_abs]
    refine (hB m p q k x (hUK hx)).trans ((le_abs_self _).trans ?_)
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun m => ∑ p, ∑ q, ∑ k, |B m p q k|) (fun _ _ => by positivity) (Finset.mem_univ m))
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun p => ∑ q, ∑ k, |B m p q k|) (fun _ _ => by positivity) (Finset.mem_univ p))
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun q => ∑ k, |B m p q k|) (fun _ _ => by positivity) (Finset.mem_univ q))
    exact Finset.single_le_sum (f := fun k => |B m p q k|) (fun _ _ => by positivity)
      (Finset.mem_univ k)
  · have hd : dualForm (fun i l => curv β a i l x) 0 (j m) =
        ![curv β a 2 3, curv β a 3 1, curv β a 1 2] m x := by
      obtain ⟨d1, d2, d3, -⟩ := dualForm_values (F := fun i l => curv β a i l x)
        fun i l => curv_swap l i x
      fin_cases m
      exacts [d1, d2, d3]
    have hF : ![curv β a 0 1, curv β a 0 2, curv β a 0 3] m x = curv β a 0 (j m) x := by
      fin_cases m <;> rfl
    have h := hASD x hx 0 (j m)
    rw [hd] at h
    rw [hF, ← neg_neg (![curv β a 2 3, curv β a 3 1, curv β a 1 2] m x), ← h]
    simp only [hw_def, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, ite_and,
      Finset.smul_sum, smul_smul, ← sub_eq_add_neg]
    simp

/-- An `SU(2)` connection form with bounded covariant derivatives of curvature of every order on
a punctured ball becomes smooth over the centre in a suitable gauge. -/
theorem exists_gauge_extends_of_bounded {r : ℝ} (hr : 0 < r) {a : Fin 4 → Space 4 → Space 3}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) (ball 0 r \ {0}))
    (hM : ∀ k, ∃ M, ∀ x ∈ ball (0 : Space 4) r \ {0}, covNormSq su2Bracket a k x ≤ M) :
    ∃ δ > 0, δ < r ∧ ∃ (u : Space 4 → Matrix (Fin 2) (Fin 2) ℂ)
      (a' : Fin 4 → Space 4 → Space 3),
      ContDiffOn ℝ ∞ u (ball 0 δ \ {0}) ∧
      (∀ x ∈ ball (0 : Space 4) δ \ {0}, u x ∈ specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ e, ContDiffOn ℝ ∞ (a' e) (ball 0 δ)) ∧
      ∀ e, ∀ x ∈ ball (0 : Space 4) δ \ {0},
        transformed u (fun y => su2Matrix (a e y)) (basisVec e) x = su2Matrix (a' e x) := by
  choose M hM using hM
  have ho : IsOpen (ball (0 : Space 4) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hd : ∀ i, ∀ x ∈ ball (0 : Space 4) r \ {0}, DifferentiableAt ℝ (a i) x := fun i x hx =>
    differentiableAt_of_contDiffOn ho (ha i) hx
  have hmat : ∀ {f : Space 4 → Space 3}, ContDiffOn ℝ ∞ f (ball 0 r \ {0}) →
      ContDiffOn ℝ ∞ (fun y => su2Matrix (f y)) (ball 0 r \ {0}) := fun hf =>
    su2Matrix.toContinuousLinearMap.contDiff.comp_contDiffOn hf
  obtain ⟨δ, hδ, hδr, u, g, hu, huU, hg, hgu⟩ :=
    exists_gauge_extends (φ := fun g : Matrix (Fin 2) (Fin 2) ℂ => g.det) differentiable_det_two hr
      (A := fun e y => su2Matrix (a e y)) (ι := Σ k, Fin (k + 2) → Fin 4)
      (T := fun i y => su2Matrix (covTensor su2Bracket a i.1 i.2 y)) (lev := Sigma.fst)
      (succ := fun i e => ⟨i.1 + 1, Fin.cons e i.2⟩) (root := fun p e => ⟨0, ![p, e]⟩)
      (M := fun k => √(M k)) (fun e => hmat (ha e)) (fun e x _ => star_su2Matrix _)
      (fun e x _ g => fderiv_det_two_mul
        ((mem_lieAlgebra_specialUnitaryGroup_iff _).1 (su2Matrix_mem_lieAlgebra _)).2 g)
      (fun i => hmat (contDiffOn_covTensor ho ha _ _)) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i e x hx => by
        rw [covTensor_cons, su2Matrix_covD a
          (differentiableAt_of_contDiffOn ho (contDiffOn_covTensor ho ha _ _) hx)]
        rfl)
      (fun p e x hx => by
        rw [covTensor_pair, su2Matrix_curv (fun i => hd i x hx)]
        rfl)
      (fun i x hx => by
        rw [LinearIsometry.norm_map]
        exact (norm_covTensor_le _ _ x).trans
          (Real.sqrt_le_sqrt (hM i.1 x hx)))
  refine ⟨δ, hδ, hδr, u, fun e x => su2Coord (g e x), hu, fun x hx => ?_,
    fun e => contDiffOn_su2Coord (hg e), fun e x hx => ?_⟩
  · exact mem_specialUnitaryGroup_iff.2 ⟨(huU x hx).1, (huU x hx).2.trans Matrix.det_one⟩
  · have hmem : g e x ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
      rw [← hgu e x hx]
      exact transformed_mem_lieAlgebra (A := fun y => su2Matrix (a e y))
        (isOpen_ball.sdiff isClosed_singleton) (hu.differentiableOn (by simp))
        (fun y hy => mem_specialUnitaryGroup_iff.2
          ⟨(huU y hy).1, (huU y hy).2.trans Matrix.det_one⟩)
        hx (su2Matrix_mem_lieAlgebra _) _
    rw [su2Matrix_su2Coord hmem, hgu e x hx]

/-- **Removable singularities.**  Let `G` be the inverse Gram matrix and `ρ` the volume density
of a chart about the origin which is orthonormal there.  An anti-self-dual connection form on a
punctured ball of the chart with integrable squared curvature becomes, after a smooth change of
gauge on a smaller punctured ball, a form smooth on the whole smaller ball. -/
theorem exists_gauge_extends_of_antiSelfDual {W : Set (Space 4)} (hW : IsOpen W)
    {G H : Fin 4 → Fin 4 → Space 4 → ℝ} {ρ : Space 4 → ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) W) (hH : ∀ i j, ContDiffOn ℝ ∞ (H i j) W)
    (hρ : ContDiffOn ℝ ∞ ρ W) (hρ0 : ∀ x ∈ W, ρ x ≠ 0)
    (hsymm : ∀ i j, ∀ x ∈ W, G i j x = G j i x)
    (hpos : ∀ x ∈ W, ∀ ξ : Fin 4 → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ l, G i l x * ξ i * ξ l)
    (hHG : ∀ x ∈ W, ∀ k p, ∑ j, H k j x * G j p x = if k = p then 1 else 0)
    (hG0 : ∀ i j, G i j 0 = if i = j then 1 else 0) (hρ1 : ρ 0 = 1)
    {R : ℝ} (hR : 0 < R) (hRW : ball 0 R ⊆ W) {a : Fin 4 → Space 4 → Space 3}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) (ball 0 R \ {0}))
    (hASD : ∀ x ∈ ball (0 : Space 4) R \ {0}, ∀ p q,
      ρ x • ∑ r, ∑ s, (G p r x * G q s x) • curv su2Bracket a r s x =
        -dualForm (fun i j => curv su2Bracket a i j x) p q)
    (hint : IntegrableOn (covNormSq su2Bracket a 0) (ball 0 R \ {0})) :
    ∃ δ > 0, δ < R ∧ ∃ (u : Space 4 → Matrix (Fin 2) (Fin 2) ℂ)
      (a' : Fin 4 → Space 4 → Space 3),
      ContDiffOn ℝ ∞ u (ball 0 δ \ {0}) ∧
      (∀ x ∈ ball (0 : Space 4) δ \ {0}, u x ∈ specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ e, ContDiffOn ℝ ∞ (a' e) (ball 0 δ)) ∧
      ∀ e, ∀ x ∈ ball (0 : Space 4) δ \ {0},
        transformed u (fun y => su2Matrix (a e y)) (basisVec e) x = su2Matrix (a' e x) := by
  set ν : ℝ := 1 / 100000 with hνdef
  have h0W : (0 : Space 4) ∈ W := hRW (mem_ball_self hR)
  have hnear : ∀ᶠ x in 𝓝 (0 : Space 4),
      (∀ i j, |G i j x - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ ν) ∧
        ∀ i j r s : Fin 4, |(if i = r ∧ j = s then 1 else 0) - ρ x * (G i r x * G j s x)| ≤ ν := by
    have hGc : ∀ i j, ContinuousAt (G i j) 0 := fun i j =>
      ((hG i j).contDiffAt (hW.mem_nhds h0W)).continuousAt
    have hρc : ContinuousAt ρ 0 := (hρ.contDiffAt (hW.mem_nhds h0W)).continuousAt
    have hν0 : (0 : ℝ) < ν := by rw [hνdef]; norm_num
    refine Eventually.and (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
      (eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun r =>
        eventually_all.2 fun s => ?_)
    · refine ((hGc i j).sub continuousAt_const).abs.eventually (eventually_le_nhds ?_)
      simp [hG0, Matrix.one_apply, hν0]
    · refine (continuousAt_const.sub (hρc.mul ((hGc i r).mul (hGc j s)))).abs.eventually
        (eventually_le_nhds ?_)
      by_cases h1 : i = r <;> by_cases h2 : j = s <;> simp [hG0, hρ1, h1, h2, hν0]
  obtain ⟨R', hR', hnear⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set R₁ : ℝ := min R' R / 2
  have hR₁ : 0 < R₁ := half_pos (lt_min hR' hR)
  have hR₁R : R₁ < R := (half_lt_self (lt_min hR' hR)).trans_le (min_le_right _ _)
  have hR₁R' : R₁ < R' := (half_lt_self (lt_min hR' hR)).trans_le (min_le_left _ _)
  set U : Set (Space 4) := ball 0 R₁ \ {0} with hUdef
  have hUR : U ⊆ ball 0 R \ {0} := sdiff_subset_sdiff_left (ball_subset_ball hR₁R.le)
  have hUR' : U ⊆ ball 0 R' := sdiff_subset.trans (ball_subset_ball hR₁R'.le)
  have hKW : closedBall (0 : Space 4) R₁ ⊆ W := (closedBall_subset_ball hR₁R).trans hRW
  have hUK : U ⊆ closedBall 0 R₁ := sdiff_subset.trans ball_subset_closedBall
  obtain ⟨μ, hs⟩ := exists_isSystem_of_antiSelfDual (β := su2Bracket) hW
    (isOpen_ball.sdiff isClosed_singleton) (isCompact_closedBall 0 R₁) hUK hKW hG hH hρ hρ0 hsymm
    hpos hHG (a := fun _ : Unit => a) (fun _ i => (ha i).mono hUR)
    (fun _ x hx => hASD x (hUR hx))
  have hs' : IsSystem su2Bracket U (fun _ : Unit => G) (fun _ => divCoeff G H ρ) (fun _ => a)
      (99 / 100) :=
    { hs with
      pos := by norm_num
      elliptic := fun _ x hx ξ => by
        have h := (abs_le.1 (abs_sum_mul_sub_le (H := fun i l => G i l x)
          (hnear x (hUR' hx)).1 ξ)).1
        have h0 : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        rw [hνdef] at h
        norm_num at h
        linarith }
  obtain ⟨C, hasd⟩ := exists_isNearlyAsd (ν := ν) hW hG hρ (isCompact_closedBall 0 R₁) hKW hUK
    (fun x hx => (hnear x (hUR' hx)).2) fun x hx => hASD x (hUR hx)
  obtain ⟨r, hr, hrR, hM⟩ := exists_covNormSq_le_punctured hs' () hR₁ le_rfl le_rfl
    (fun x hx => (hnear x (hUR' hx)).1) hasd (hint.mono_set hUR)
  obtain ⟨δ, hδ, hδr, h⟩ := exists_gauge_extends_of_bounded hr
    (fun i => (ha i).mono (sdiff_subset_sdiff_left (ball_subset_ball (hrR.le.trans hR₁R.le))))
    fun k => (hM k).imp fun _ hM x hx => hM x hx.2 (mem_ball_zero_iff.1 hx.1).le
  exact ⟨δ, hδ, (hδr.trans hrR).trans hR₁R, h⟩

end Gauge.RemovableSingularity

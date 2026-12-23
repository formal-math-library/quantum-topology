/-
Every flat connection on the flat three-torus is reducible.
-/
import Canon.Lemmas.Analysis.FlatPrimitive
import Canon.Lemmas.InstantonFloer.ClosedModels
import Canon.InstantonFloer.UnitQuaternion

/-!
# Flat connections on the torus are reducible

The pull-back of a flat connection to a large ball of `ℝ³` has a primitive `g`; its values at the
lattice points commute, so a unit imaginary quaternion `u` commutes with them and `g⁻¹ u g` is a
periodic gauge transformation which fixes the connection.

* `InstantonFloer.Closed.not_isIrreducible_of_flat_torus`: the statement.
-/

open scoped Manifold ContDiff Quaternion
open Set Metric Filter Topology
open Manifold.FlatTorus (proj)

noncomputable section

namespace InstantonFloer.Closed

/-- The pull-back of a form on the torus to `ℝ³`, as a one-form. -/
def pullForm (A : Form (Manifold.FlatTorus 3)) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] :=
  ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (A i (proj z))

theorem pullForm_apply (A : Form (Manifold.FlatTorus 3)) (z v : EuclideanSpace ℝ (Fin 3)) :
    pullForm A z v = ∑ i, v i • A i (proj z) := by
  simp [pullForm]

variable {A : Form (Manifold.FlatTorus 3)}

theorem contDiff_pullForm (hA : IsConnection A) : ContDiff ℝ ∞ (pullForm A) := by
  refine ContDiff.sum fun i _ => ?_
  have h := (Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj (A i)).1 (hA i).1
  exact (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3)) ℍ[ℝ]
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).contDiff.comp h

/-- The pull-back of a flat connection is flat. -/
theorem pullForm_flat (hA : IsConnection A) (hF : starCurvature torusModel A = 0)
    (z u v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (pullForm A) z u v - fderiv ℝ (pullForm A) z v u +
      (pullForm A z u * pullForm A z v - pullForm A z v * pullForm A z u) = 0 := by
  have hd : ∀ i, DifferentiableAt ℝ (A i ∘ proj) z := fun i =>
    (((Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj (A i)).1 (hA i).1).differentiable
      (by simp)) z
  have hder : fderiv ℝ (pullForm A) z = ∑ i,
      (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3)) ℍ[ℝ]
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).comp
        (fderiv ℝ (A i ∘ proj) z) :=
    (HasFDerivAt.fun_sum fun i _ => (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3))
      ℍ[ℝ] (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).hasFDerivAt.comp z
        (hd i).hasFDerivAt).fderiv
  have hexp : ∀ w : EuclideanSpace ℝ (Fin 3), w = ∑ b, w b • EuclideanSpace.single b (1 : ℝ) := by
    intro w
    ext j
    simp [Fin.sum_univ_three]
    fin_cases j <;> simp
  have hu : ∀ w i, fderiv ℝ (A i ∘ proj) z w = ∑ b, w b • torusModel.deriv b (A i) (proj z) := by
    intro w i
    conv_lhs => rw [hexp w]
    simp [map_sum, torusModel_deriv_proj]
  have hsum : ∀ w w', fderiv ℝ (pullForm A) z w w' =
      ∑ i, w' i • ∑ b, w b • torusModel.deriv b (A i) (proj z) := fun w w' => by
    simp [hder, hu, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => smul_comm _ _ _
  have h0 := congrFun (congrFun hF 0) (proj z)
  have h1 := congrFun (congrFun hF 1) (proj z)
  have h2 := congrFun (congrFun hF 2) (proj z)
  simp only [starCurvature, torusModel_structureFunction, Ring.lie_def, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero, sub_zero] at h0 h1 h2
  rw [hsum, hsum, pullForm_apply, pullForm_apply]
  simp only [Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    add_mul, mul_add, smul_mul_smul_comm] at h0 h1 h2 ⊢
  linear_combination (norm := module) (u 1 * v 2 - v 1 * u 2) • h0 +
    (u 2 * v 0 - v 2 * u 0) • h1 + (u 0 * v 1 - v 0 * u 1) • h2

/-- A function with `h' = h a` on a convex set is determined by its value at one point. -/
theorem eq_of_hasFDerivAt_mul {a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ]}
    (ha : Continuous a) {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : Convex ℝ s)
    {h h' : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]}
    (hh : ∀ y ∈ s, HasFDerivAt h ((ContinuousLinearMap.mul ℝ ℍ[ℝ] (h y)).comp (a y)) y)
    (hh' : ∀ y ∈ s, HasFDerivAt h' ((ContinuousLinearMap.mul ℝ ℍ[ℝ] (h' y)).comp (a y)) y)
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ s) (hy : y ∈ s) (e : h x = h' x) : h y = h' y := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ s := fun t ht =>
    hs.add_smul_sub_mem hx hy ht
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hzero := FlatPrimitive.eq_zero_of_hasDerivAt_mul
    (P := fun t => h (x + t • (y - x)) - h' (x + t • (y - x)))
    (c := fun t => a (x + t • (y - x)) (y - x))
    ((ha.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const).continuousOn
    (fun t ht => by
      refine (((hh _ (hseg t ht)).comp_hasDerivAt t (hline t)).sub
        ((hh' _ (hseg t ht)).comp_hasDerivAt t (hline t))).congr_deriv ?_
      simp [sub_mul])
    (by simp [e])
  simpa [sub_eq_zero] using hzero

/-- An element which commutes with a nonreal quaternion commutes with its imaginary part. -/
theorem commute_im_of_commute {p q : ℍ[ℝ]} (h : Commute p q) : Commute q.im p := by
  have e : q.im = q - (q.re : ℍ[ℝ]) := by ext <;> simp
  rw [e]
  exact h.symm.sub_left (Quaternion.coe_commute q.re p)

/-- Pairwise commuting quaternions commute with a unit imaginary quaternion. -/
theorem exists_unit_imaginary_commute {s : Set ℍ[ℝ]}
    (hs : ∀ p ∈ s, ∀ q ∈ s, Commute p q) :
    ∃ u : ℍ[ℝ], u.re = 0 ∧ ‖u‖ = 1 ∧ ∀ p ∈ s, Commute u p := by
  by_cases h : ∃ q ∈ s, q.im ≠ 0
  · obtain ⟨q, hq, hne⟩ := h
    refine ⟨‖q.im‖⁻¹ • q.im, by simp, by rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)], fun p hp => ?_⟩
    exact (commute_im_of_commute (hs p hp q hq)).smul_left _
  · refine ⟨SingularInstanton.imUnit 0, rfl, ?_, fun p hp => ?_⟩
    · have hn : Quaternion.normSq (SingularInstanton.imUnit 0) = 1 := by
        rw [Quaternion.normSq_def']; simp [SingularInstanton.imUnit]
      rw [Quaternion.normSq_eq_norm_mul_self] at hn
      nlinarith [norm_nonneg (SingularInstanton.imUnit 0)]
    · simp only [not_exists, not_and, not_not] at h
      have e : p = (p.re : ℍ[ℝ]) := by
        conv_lhs => rw [← Quaternion.re_add_im p, h p hp, add_zero]
      rw [e]
      exact (Quaternion.coe_commute p.re _).symm

/-- A point of the torus has a lift of norm at most two. -/
theorem exists_lift_norm_le (x : Manifold.FlatTorus 3) :
    ∃ z : EuclideanSpace ℝ (Fin 3), proj z = x ∧ ‖z‖ ≤ 2 := by
  obtain ⟨w, rfl⟩ := Manifold.FlatTorus.proj_surjective x
  refine ⟨WithLp.toLp 2 fun i => Int.fract (w i), ?_, ?_⟩
  · rw [Manifold.FlatTorus.proj_eq_proj_iff]
    intro i
    exact ⟨⌊w i⌋, Int.self_sub_fract (w i)⟩
  · rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have : ∀ i, ‖Int.fract (w i)‖ ^ 2 ≤ 1 := fun i => by
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [Int.fract_nonneg (w i), Int.fract_lt_one (w i)]
    calc ∑ i, ‖Int.fract (w i)‖ ^ 2 ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ => this i
      _ ≤ 2 ^ 2 := by norm_num

/-- A conjugate by a nonvanishing smooth function is smooth. -/
theorem contDiffAt_conj {g : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]} {z : EuclideanSpace ℝ (Fin 3)}
    (u : ℍ[ℝ]) (hg : ContDiffAt ℝ ∞ g z) (h : g z ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => (g y)⁻¹ * u * g y) z := by
  have hi : ContDiffAt ℝ ∞ (Inv.inv : ℍ[ℝ] → ℍ[ℝ]) (g z) := by
    simpa only [Ring.inverse_eq_inv'] using! contDiffAt_ringInverse ℝ (Units.mk0 (g z) h)
  exact ((hi.comp z hg).mul contDiffAt_const).mul hg

/-- **A flat connection on the flat torus is reducible.** -/
theorem not_isIrreducible_of_flat_torus (hA : IsConnection A)
    (hF : starCurvature torusModel A = 0) : ¬ IsIrreducible torusModel A := by
  intro hirr
  have hsm := contDiff_pullForm hA
  obtain ⟨g, hg, hg0, hd⟩ := FlatPrimitive.exists_primitive (c := 0)
    (show (20 : ℝ) < 21 by norm_num) hsm.contDiffOn (fun x _ => pullForm_flat hA hF x)
  let L : Set (EuclideanSpace ℝ (Fin 3)) :=
    {n | proj n = proj 0}
  have hper : ∀ n ∈ L, ∀ z, pullForm A (z + n) = pullForm A z := fun n hn z => by
    have e : proj (z + n) = proj z := by
      have hn' : proj n = proj 0 := hn
      rw [Manifold.FlatTorus.proj_eq_proj_iff] at hn' ⊢
      intro i
      obtain ⟨k, hk⟩ := hn' i
      exact ⟨k, by simp only [PiLp.add_apply, PiLp.zero_apply] at hk ⊢; linarith⟩
    simp only [pullForm, e]
  -- translation by a lattice vector multiplies on the left
  have htr : ∀ n ∈ L, ‖n‖ < 14 → ∀ z, ‖z‖ < 6 → g (z + n) = g n * g z := by
    intro n hn hnn z hz
    refine eq_of_hasFDerivAt_mul (h := fun w => g (w + n)) (h' := fun w => g n * g w)
      hsm.continuous (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 6) (fun y hy => ?_)
      (fun y hy => ?_) (mem_ball_self (by norm_num)) (by simpa using hz) (by simp [hg0])
    · rw [mem_ball_zero_iff] at hy
      have hyn : y + n ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 20 := by
        rw [mem_ball_zero_iff]
        linarith [norm_add_le y n]
      have := (hd _ hyn).comp y ((hasFDerivAt_id y).add_const n)
      simpa [hper n hn, Function.comp_def] using this
    · rw [mem_ball_zero_iff] at hy
      refine ((hd y (mem_ball_zero_iff.2 (by linarith))).const_mul (g n)).congr_fderiv ?_
      ext v <;> simp [mul_assoc]
  obtain ⟨u, hu0, hu1, hu⟩ := exists_unit_imaginary_commute
    (s := g '' {n | n ∈ L ∧ ‖n‖ < 6}) (by
      rintro _ ⟨n, ⟨hn, hn'⟩, rfl⟩ _ ⟨m, ⟨hm, hm'⟩, rfl⟩
      show g n * g m = g m * g n
      rw [← htr n hn (by linarith) m hm', ← htr m hm (by linarith) n hn', add_comm])
  have hne : ∀ z, ‖z‖ < 20 → g z ≠ 0 := fun z hz e => by
    have := eq_of_hasFDerivAt_mul (h := g) (h' := fun _ => 0) hsm.continuous
      (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 20) hd
      (fun y _ => by simpa using hasFDerivAt_const (0 : ℍ[ℝ]) y)
      (mem_ball_zero_iff.2 hz) (mem_ball_self (by norm_num)) e
    simp [hg0] at this
  let s : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] := fun z => (g z)⁻¹ * u * g z
  choose lift hlift hlnorm using exists_lift_norm_le
  let G : Manifold.FlatTorus 3 → ℍ[ℝ] := fun x => s (lift x)
  -- near a lift of norm at most two `G` is `s`
  have hloc : ∀ w, ‖w‖ < 3 → G (proj w) = s w := by
    intro w hw
    have hz := hlnorm (proj w)
    set z := lift (proj w) with hzdef
    have hn : w - z ∈ L := by
      show proj (w - z) = proj 0
      have e := hlift (proj w)
      rw [← hzdef, Manifold.FlatTorus.proj_eq_proj_iff] at e
      rw [Manifold.FlatTorus.proj_eq_proj_iff]
      intro i
      obtain ⟨k, hk⟩ := e i
      exact ⟨-k, by push_cast; simp only [PiLp.sub_apply, PiLp.zero_apply] at hk ⊢; linarith⟩
    have hnn : ‖w - z‖ < 6 := by linarith [norm_sub_le w z]
    have e : g w = g (w - z) * g z := by
      rw [← htr _ hn (by linarith) z (by linarith), add_sub_cancel]
    have hc : Commute u (g (w - z)) := hu _ ⟨w - z, ⟨hn, hnn⟩, rfl⟩
    show (g z)⁻¹ * u * g z = (g w)⁻¹ * u * g w
    rw [e, mul_inv_rev]
    have h0 : g (w - z) ≠ 0 := hne _ (by linarith)
    calc (g z)⁻¹ * u * g z
        = (g z)⁻¹ * ((g (w - z))⁻¹ * (g (w - z) * u)) * g z := by
          rw [inv_mul_cancel_left₀ h0]
      _ = _ := by rw [← hc.eq]; simp only [mul_assoc]
  have hsd : ∀ z, ‖z‖ < 3 → ContDiffAt ℝ ∞ s z := fun z hz =>
    contDiffAt_conj u hg.contDiffAt (hne z (by linarith))
  have hev : ∀ x, G ∘ proj =ᶠ[𝓝 (lift x)] s := fun x => by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2
      (lt_of_le_of_lt (hlnorm x) (show (2 : ℝ) < 3 by norm_num)))] with w hw
    exact hloc w (mem_ball_zero_iff.1 hw)
  have hG : G ∈ gaugeGroup (Manifold.FlatTorus 3) := by
    refine ⟨(Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj G).2
      (contDiff_iff_contDiffAt.2 fun w => ?_), fun x => ?_⟩
    · set z := lift (proj w) with hzdef
      have hpz : ∀ y, proj (y + (z - w)) = proj y := fun y => by
        have e := hlift (proj w)
        rw [← hzdef, Manifold.FlatTorus.proj_eq_proj_iff] at e
        rw [Manifold.FlatTorus.proj_eq_proj_iff]
        intro i
        obtain ⟨k, hk⟩ := e i
        exact ⟨k, by simp only [PiLp.add_apply, PiLp.sub_apply]; linarith⟩
      have h1 : ContDiffAt ℝ ∞ (G ∘ proj) z :=
        (hsd z (by linarith [hlnorm (proj w)])).congr_of_eventuallyEq (hev _)
      have h2 : G ∘ proj = (G ∘ proj) ∘ fun y => y + (z - w) := funext fun y => by simp [hpz]
      rw [h2]
      exact ContDiffAt.comp (g := G ∘ proj) (f := fun y => y + (z - w)) w (by simpa using h1)
        (contDiffAt_id.add contDiffAt_const)
    · have h := hne (lift x) (by linarith [hlnorm x])
      show ‖(g (lift x))⁻¹ * u * g (lift x)‖ = 1
      rw [norm_mul, norm_mul, norm_inv, hu1, mul_one, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  have hfix : gaugeTransform torusModel G A = A := by
    funext a x
    have hz : ‖lift x‖ < 20 := by linarith [hlnorm x]
    have hne' := hne _ hz
    have hgd := hd (lift x) (mem_ball_zero_iff.2 hz)
    have hsder : fderiv ℝ s (lift x) (EuclideanSpace.single a 1) =
        s (lift x) * A a x - A a x * s (lift x) := by
      have h := (((hasFDerivAt_inv' hne').comp (lift x) hgd).mul_const' u).mul' hgd
      rw [show s = (fun y => (g y)⁻¹ * u) * g from rfl]
      refine (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] =>
        T (EuclideanSpace.single a 1)) h.fderiv).trans ?_
      have ha : pullForm A (lift x) (EuclideanSpace.single a 1) = A a x := by
        rw [pullForm_apply, hlift x, Fin.sum_univ_three]
        fin_cases a <;> simp
      simp [ha, mul_assoc, inv_mul_cancel_left₀ hne', sub_eq_add_neg]
    have hd' : torusModel.deriv a G x = s (lift x) * A a x - A a x * s (lift x) := by
      conv_lhs => rw [← hlift x]
      rw [torusModel_deriv_proj, (hev x).fderiv_eq, hsder]
    have hGx : G x = s (lift x) := rfl
    have hGne : G x ≠ 0 := norm_ne_zero_iff.1 (by rw [hG.2 x]; exact one_ne_zero)
    simp only [gaugeTransform, hd', ← hGx, mul_sub, inv_mul_cancel_left₀ hGne, mul_assoc]
    abel
  have h0 : G (proj 0) = u := by
    rw [hloc 0 (by simp)]
    simp [s, hg0]
  rcases hirr G hG hfix with e | e
  all_goals
    have h := congrArg QuaternionAlgebra.re (congrFun e (proj 0))
    rw [h0, hu0] at h
    simp at h

end InstantonFloer.Closed

/-
An orthonormal frame along a knot in the three-sphere.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Manifold.QuaternionFrame
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Frames along knots in the three-sphere

Along a closed immersed curve `γ` in the unit sphere of `ℝ⁴` there are periodic smooth fields
`T, e₁, e₂` that with `γ` form an orthonormal basis, `T` being the unit velocity.  In the
quaternion frame at `γ` the velocity is a nowhere vanishing curve `u` in `ℝ³`; a fixed vector off
the cone over this curve gives the first normal, and the cross product the second.

## Main definitions

* `ConifoldTransition.IsKnotFrame`: such a frame.

## Main results

* `ConifoldTransition.exists_isKnotFrame`: its existence for every knot.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Real

noncomputable section

namespace ConifoldTransition

/-- The smooth `2π`-periodic fields `T, e₁, e₂` and the immersed curve `γ` in the unit sphere form
an orthonormal frame along the curve, with `T` the unit velocity. -/
structure IsKnotFrame (γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop where
  contDiff_curve : ContDiff ℝ ∞ γ
  contDiff_tangent : ContDiff ℝ ∞ T
  contDiff_normal₁ : ContDiff ℝ ∞ e₁
  contDiff_normal₂ : ContDiff ℝ ∞ e₂
  periodic_curve : Function.Periodic γ (2 * π)
  periodic_tangent : Function.Periodic T (2 * π)
  periodic_normal₁ : Function.Periodic e₁ (2 * π)
  periodic_normal₂ : Function.Periodic e₂ (2 * π)
  orthonormal : ∀ t, Orthonormal ℝ ![γ t, T t, e₁ t, e₂ t]
  deriv_eq : ∀ t, deriv γ t = ‖deriv γ t‖ • T t
  deriv_ne_zero : ∀ t, deriv γ t ≠ 0
  injective : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * π)

/-- The curve of a knot in the sphere, in `ℝ⁴`, is smooth with nowhere vanishing velocity. -/
theorem contDiff_knot (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ContDiff ℝ ∞ (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) ∧
      ∀ t, deriv (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) t ≠ 0 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun t => (K 0 t : EuclideanSpace ℝ (Fin 4)) := contMDiff_coe_sphere.comp (K.contMDiff 0)
  refine ⟨contMDiff_iff_contDiff.1 hs, fun t h => K.mfderiv_ne_zero 0 t ?_⟩
  have hc := mfderiv_comp t ((contMDiff_coe_sphere (n := 3) (E := EuclideanSpace ℝ (Fin 4))
    (m := ∞)).mdifferentiableAt (by simp) (x := K 0 t))
    ((K.contMDiff 0).mdifferentiableAt (by simp) (x := t))
  have h0 : fderiv ℝ (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) t = 0 :=
    ContinuousLinearMap.ext_ring (by simpa using h)
  rw [mfderiv_eq_fderiv, show (Subtype.val ∘ K 0) =
    fun t => (K 0 t : EuclideanSpace ℝ (Fin 4)) from rfl, h0] at hc
  refine ContinuousLinearMap.ext fun v => ?_
  refine injective_mvfderiv_subtypeVal_sphere (n := 3) (K 0 t) ?_
  refine (DFunLike.congr_fun hc v).symm.trans ?_
  exact (map_zero (mvfderiv (𝓡 3)
    (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
    (K 0 t))).symm

/-- The cross product of `ℝ³` on the Euclidean space. -/
def cross₃ (u a : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[u 1 * a 2 - u 2 * a 1, u 2 * a 0 - u 0 * a 2, u 0 * a 1 - u 1 * a 0]

theorem inner_cross₃ (u a : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, cross₃ u a⟫ = 0 ∧ ⟪a, cross₃ u a⟫ = 0 ∧
      ⟪cross₃ u a, cross₃ u a⟫ = ⟪u, u⟫ * ⟪a, a⟫ - ⟪u, a⟫ ^ 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, cross₃, RCLike.inner_apply, conj_trivial]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

/-- A smooth curve in `ℝ³` misses some line through the origin, up to scalars. -/
theorem exists_forall_ne_smul {u : ℝ → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) :
    ∃ v, ∀ r t : ℝ, r • u t ≠ v := by
  have h : ContDiff ℝ 1 fun p : ℝ × ℝ => p.1 • u p.2 :=
    contDiff_fst.smul ((hu.of_le (by simp)).comp contDiff_snd)
  have hd := h.dense_compl_range_of_finrank_lt_finrank (by simp)
  obtain ⟨v, hv⟩ := hd.nonempty
  exact ⟨v, fun r t e => hv ⟨(r, t), e⟩⟩

/-- **Frames along knots.** -/
theorem exists_isKnotFrame
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ T e₁ e₂, IsKnotFrame (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) T e₁ e₂ := by
  set γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => (K 0 t : EuclideanSpace ℝ (Fin 4)) with hγdef
  obtain ⟨hγ, hne⟩ := contDiff_knot K
  have hunit : ∀ t, ‖γ t‖ = 1 := fun t => norm_eq_of_mem_sphere (K 0 t)
  have hper : Function.Periodic γ (2 * π) := fun t => congrArg Subtype.val (K.periodic 0 t)
  have hdper : Function.Periodic (deriv γ) (2 * π) := fun t => by
    rw [← deriv_comp_add_const, show (fun x => γ (x + 2 * π)) = γ from funext hper]
  have hperp : ∀ t, ⟪γ t, deriv γ t⟫ = 0 := fun t => by
    have hd := (hγ.differentiable (by simp) t).hasDerivAt
    have h := hd.inner ℝ hd
    rw [show (fun s => ⟪γ s, γ s⟫) = fun _ => (1 : ℝ) from funext fun s => by
      rw [real_inner_self_eq_norm_sq, hunit, one_pow]] at h
    have h2 := h.unique (hasDerivAt_const t 1)
    rw [real_inner_comm (γ t) (deriv γ t)] at h2
    linarith
  set T : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => ‖deriv γ t‖⁻¹ • deriv γ t with hTdef
  have hdγ : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have hT : ContDiff ℝ ∞ T :=
    ((hdγ.norm ℝ hne).inv fun t => norm_ne_zero_iff.2 (hne t)).smul hdγ
  have hTn : ∀ t, ‖T t‖ = 1 := fun t => norm_smul_inv_norm (𝕜 := ℝ) (hne t)
  have hγT : ∀ t, ⟪γ t, T t⟫ = 0 := fun t => by simp [hTdef, inner_smul_right, hperp t]
  -- the velocity in the quaternion frame
  set b : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1
  set u : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    !₂[⟪Manifold.quatMul (γ t) (b 0), T t⟫, ⟪Manifold.quatMul (γ t) (b 1), T t⟫,
      ⟪Manifold.quatMul (γ t) (b 2), T t⟫] with hudef
  have hq : ∀ t, Manifold.quatMul (γ t) (u t) = T t := fun t => by
    have h1 : ‖γ t‖ ^ 2 = 1 := by rw [hunit, one_pow]
    have h2 := hγT t
    rw [EuclideanSpace.norm_sq_eq] at h1
    simp [Fin.sum_univ_four] at h1
    simp [PiLp.inner_apply, Fin.sum_univ_four] at h2
    ext i
    fin_cases i <;> simp [hudef, b, PiLp.inner_apply, Fin.sum_univ_four, Manifold.quatMul]
    · linear_combination T t 0 * h1 - γ t 0 * h2
    · linear_combination T t 1 * h1 - γ t 1 * h2
    · linear_combination T t 2 * h1 - γ t 2 * h2
    · linear_combination T t 3 * h1 - γ t 3 * h2
  have hqsm : ∀ {a : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ a →
      ContDiff ℝ ∞ fun t => Manifold.quatMul (γ t) (a t) := fun {a} ha => by
    have hg : ∀ j, ContDiff ℝ ∞ fun t => γ t j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hγ
    have hj : ∀ j, ContDiff ℝ ∞ fun t => a t j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp ha
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp only [Manifold.quatMul_apply_zero, Manifold.quatMul_apply_one,
      Manifold.quatMul_apply_two, Manifold.quatMul_apply_three, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> fun_prop
  have hu : ContDiff ℝ ∞ u := by
    have h : ∀ i, ContDiff ℝ ∞ fun t => ⟪Manifold.quatMul (γ t) (b i), T t⟫ := fun i =>
      (hqsm contDiff_const).inner ℝ hT
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [h 0, h 1, h 2]
  have hiso : ∀ t (x y : EuclideanSpace ℝ (Fin 3)),
      ⟪Manifold.quatMul (γ t) x, Manifold.quatMul (γ t) y⟫ = ⟪x, y⟫ := fun t x y => by
    rw [Manifold.inner_quatMul_quatMul, hunit, one_pow, one_mul]
  have huu : ∀ t, ⟪u t, u t⟫ = 1 := fun t => by
    rw [← hiso t, hq, real_inner_self_eq_norm_sq, hTn, one_pow]
  have huper : Function.Periodic u (2 * π) := fun t => by simp [hudef, hTdef, hper t, hdper t]
  obtain ⟨v, hv⟩ := exists_forall_ne_smul hu
  set a₀ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => v - ⟪v, u t⟫ • u t with ha₀
  have ha₀ne : ∀ t, a₀ t ≠ 0 := fun t h => hv _ t (sub_eq_zero.1 h).symm
  have ha₀c : ContDiff ℝ ∞ a₀ := contDiff_const.sub ((contDiff_const.inner ℝ hu).smul hu)
  set a : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => ‖a₀ t‖⁻¹ • a₀ t with hadef
  have ha : ContDiff ℝ ∞ a :=
    ((ha₀c.norm ℝ ha₀ne).inv fun t => norm_ne_zero_iff.2 (ha₀ne t)).smul ha₀c
  have haa : ∀ t, ⟪a t, a t⟫ = 1 := fun t => by
    rw [real_inner_self_eq_norm_sq, show ‖a t‖ = 1 from norm_smul_inv_norm (𝕜 := ℝ) (ha₀ne t),
      one_pow]
  have hua : ∀ t, ⟪u t, a t⟫ = 0 := fun t => by
    simp only [hadef, ha₀, inner_smul_right, inner_sub_right, huu, real_inner_comm (u t) v]
    ring
  have haper : Function.Periodic a (2 * π) := fun t => by simp [hadef, ha₀, huper t]
  have hc : ContDiff ℝ ∞ fun t => cross₃ (u t) (a t) := by
    have h1 : ∀ j, ContDiff ℝ ∞ fun t => u t j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu
    have h2 : ∀ j, ContDiff ℝ ∞ fun t => a t j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp ha
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [cross₃] <;> fun_prop
  refine ⟨T, fun t => Manifold.quatMul (γ t) (a t),
    fun t => Manifold.quatMul (γ t) (cross₃ (u t) (a t)), hγ, hT, hqsm ha, hqsm hc, hper,
    fun t => by simp [hTdef, hdper t], fun t => by simp [hper t, haper t],
    fun t => by simp [hper t, huper t, haper t], fun t => ?_, fun t => ?_, hne,
    fun s t h => (K.injective (Subtype.ext h)).2⟩
  · obtain ⟨c1, c2, c3⟩ := inner_cross₃ (u t) (a t)
    rw [huu, haa, hua] at c3
    set X := Manifold.quatMul (γ t) (a t)
    set Y := Manifold.quatMul (γ t) (cross₃ (u t) (a t))
    have gX : ⟪γ t, X⟫ = 0 := Manifold.inner_quatMul_self _ _
    have gY : ⟪γ t, Y⟫ = 0 := Manifold.inner_quatMul_self _ _
    have TX : ⟪T t, X⟫ = 0 := by rw [← hq t, hiso, hua]
    have TY : ⟪T t, Y⟫ = 0 := by rw [← hq t, hiso, c1]
    have XY : ⟪X, Y⟫ = 0 := by rw [hiso, c2]
    have nX : ‖X‖ = 1 := by
      rw [← sqrt_sq (norm_nonneg X), ← real_inner_self_eq_norm_sq, hiso, haa, sqrt_one]
    have nY : ‖Y‖ = 1 := by
      rw [← sqrt_sq (norm_nonneg Y), ← real_inner_self_eq_norm_sq, hiso, c3]
      norm_num
    have sym : ∀ {x y : EuclideanSpace ℝ (Fin 4)}, ⟪x, y⟫ = 0 → ⟪y, x⟫ = 0 := fun {x y} h => by
      rwa [real_inner_comm]
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hunit, hTn, hγT t, sym (hγT t), gX, sym gX, gY, sym gY, TX, sym TX, TY, sym TY, XY,
        sym XY, nX, nY]
  · show deriv γ t = ‖deriv γ t‖ • (‖deriv γ t‖⁻¹ • deriv γ t)
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hne t)), one_smul]

end ConifoldTransition

/-
Rational functions as maps of the sphere.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.LimitMap
import Canon.Lemmas.GromovWitten.VirtualClass.PolynomialMap
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.LinearAlgebra.Lagrange

/-!
# Rational functions as maps of the sphere

A quotient of polynomials of degree `d` without common roots is a holomorphic map of the sphere.  A
fibre with `d` points in the plane has no other points, and these depend holomorphically on
parameters if the coefficients do.

## Main definitions

* `GromovWitten.ratio`: the point `u / v` of the sphere.
* `GromovWitten.rationalMap`, `GromovWitten.IsFraction`: the quotient of two polynomials.

## Main results

* `GromovWitten.IsFraction.mdifferentiable`: the map is holomorphic.
* `GromovWitten.IsFraction.preimage_eq`, `GromovWitten.IsFraction.finite_ncard_ne`: its fibres.
* `GromovWitten.exists_analyticAt_fibre`: the fibres depend holomorphically on parameters.
-/

open Function Set OnePoint Filter Topology Polynomial
open Canon.Models.RiemannSphereOnePoint GromovWitten.FixedMaps
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-! ### The points of the sphere as ratios -/

section Ratio

variable {u v u' v' : ℂ}

/-- The point `u / v` of the sphere, which is `∞` for `v = 0`. -/
def ratio (u v : ℂ) : OnePoint ℂ :=
  if v = 0 then ∞ else ((u / v : ℂ) : OnePoint ℂ)

theorem ratio_of_ne (hv : v ≠ 0) : ratio u v = ((u / v : ℂ) : OnePoint ℂ) :=
  if_neg hv

@[simp]
theorem coordinate_ratio : coordinate (ratio u v) = u / v := by
  by_cases h : v = 0 <;> simp [ratio, h]

/-- Two ratios are equal when their cross products are. -/
theorem ratio_eq_ratio_iff (h : u ≠ 0 ∨ v ≠ 0) (h' : u' ≠ 0 ∨ v' ≠ 0) :
    ratio u v = ratio u' v' ↔ u * v' = u' * v := by
  by_cases hv : v = 0 <;> by_cases hv' : v' = 0 <;> simp_all [ratio, div_eq_div_iff]

/-- Every point of the sphere is a ratio. -/
theorem exists_ratio_eq (q : OnePoint ℂ) : ∃ u v, (u ≠ 0 ∨ v ≠ 0) ∧ ratio u v = q := by
  induction q using OnePoint.rec with
  | infty => exact ⟨1, 0, by simp [ratio]⟩
  | coe z => exact ⟨z, 1, by simp [ratio]⟩

/-- A Möbius transformation is linear in the numerator and the denominator. -/
theorem smul_ratio (A : GL (Fin 2) ℂ) (h : u ≠ 0 ∨ v ≠ 0) :
    A • ratio u v = ratio (A 0 0 * u + A 0 1 * v) (A 1 0 * u + A 1 1 * v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · have hu : u ≠ 0 := by simpa using h
    simp [ratio, smul_infty_eq_ite, hu, mul_div_mul_right]
  · have h1 (x y : ℂ) : x * (u / v) + y = (x * u + y * v) / v := by field_simp
    rw [ratio_of_ne hv, smul_some_eq_ite]
    simp [ratio, h1, hv, div_div_div_cancel_right₀]

/-- The ratio of two holomorphic functions without common zeros is holomorphic. -/
theorem mdifferentiableAt_ratio {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {u v : X → ℂ}
    {x : X} (hu : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u x) (hv : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) v x)
    (h : u x ≠ 0 ∨ v x ≠ 0) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => ratio (u y) (v y)) x := by
  by_cases hv0 : v x = 0
  · have hu0 : u x ≠ 0 := h.resolve_right (not_not.2 hv0)
    refine ((mdifferentiable_sphereInv _).comp x ((CFT.mdifferentiable_coe_onePoint _).comp x
      (hv.div hu hu0))).congr_of_eventuallyEq ?_
    filter_upwards [hu.continuousAt.eventually_ne hu0] with y hy
    by_cases hy' : v y = 0 <;> simp [ratio, hy', sphereInv_coe, hy]
  · refine ((CFT.mdifferentiable_coe_onePoint _).comp x (hu.div hv hv0)).congr_of_eventuallyEq ?_
    filter_upwards [hv.continuousAt.eventually_ne hv0] with y hy using ratio_of_ne hy

end Ratio

/-! ### Quotients of polynomials -/

variable {d : ℕ} {N D : ℂ[X]} {t : Fin d → ℂ} {q : OnePoint ℂ} {u v : ℂ}

/-- The quotient of two polynomials of degree at most `d`, as a map of the sphere. -/
def rationalMap (d : ℕ) (N D : ℂ[X]) (x : OnePoint ℂ) : OnePoint ℂ :=
  x.elim (ratio (N.coeff d) (D.coeff d)) fun z => ratio (N.eval z) (D.eval z)

theorem rationalMap_coe (z : ℂ) : rationalMap d N D z = ratio (N.eval z) (D.eval z) :=
  rfl

/-- The polynomials `N` and `D` are **numerator and denominator** of a rational function of degree
`d`: they have no common root, and one of them has the degree `d`. -/
structure IsFraction (d : ℕ) (N D : ℂ[X]) : Prop where
  natDegree_num_le : N.natDegree ≤ d
  natDegree_den_le : D.natDegree ≤ d
  eval_ne_zero (z : ℂ) : N.eval z ≠ 0 ∨ D.eval z ≠ 0
  coeff_ne_zero : N.coeff d ≠ 0 ∨ D.coeff d ≠ 0

/-- The reflected polynomial in the coordinate `1 / z`. -/
theorem eval_reflect {P : ℂ[X]} (hP : P.natDegree ≤ d) {w : ℂ} (hw : w ≠ 0) :
    (P.reflect d).eval w = w ^ d * P.eval w⁻¹ := by
  let := invertibleOfNonzero (inv_ne_zero hw)
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) w⁻¹ d P hP
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at h
  rw [← h, mul_comm, mul_assoc, ← mul_pow, inv_mul_cancel₀ hw, one_pow, mul_one]

theorem coeff_nodal (t : Fin d → ℂ) : (Lagrange.nodal Finset.univ t).coeff d = 1 := by
  simpa using (Lagrange.nodal_monic (s := Finset.univ) (v := t)).coeff_natDegree

/-- A polynomial of degree at most `d` with `d` roots is determined by them, up to a factor. -/
theorem eq_C_mul_nodal {Q : ℂ[X]} (hQ : Q.natDegree ≤ d) (ht : Injective t)
    (h : ∀ j, Q.eval (t j) = 0) : Q = C (Q.coeff d) * Lagrange.nodal Finset.univ t := by
  have h1 : (Lagrange.nodal Finset.univ t).natDegree = d := by simp
  refine eq_of_degree_sub_lt_of_eval_index_eq Finset.univ ht.injOn ?_ fun j _ => by
    rw [h, eval_mul, Lagrange.eval_nodal_at_node (Finset.mem_univ j), mul_zero]
  rw [Finset.card_fin, degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_sub, coeff_C_mul]
  obtain rfl | hm := hm.eq_or_lt
  · rw [coeff_nodal, mul_one, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hm),
      coeff_eq_zero_of_natDegree_lt (h1.trans_lt hm), mul_zero, sub_zero]

namespace IsFraction

theorem symm (h : IsFraction d N D) : IsFraction d D N :=
  ⟨h.2, h.1, fun z => (h.3 z).symm, h.4.symm⟩

variable (h : IsFraction d N D)
include h

/-- **A rational function is a holomorphic map of the sphere.** -/
theorem mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (rationalMap d N D) := by
  have h0 (P : ℂ[X]) : (P.reflect d).eval 0 = P.coeff d := by
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le d), Nat.sub_zero]
  have hd (P : ℂ[X]) (z : ℂ) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => P.eval z) z :=
    P.differentiableAt.mdifferentiableAt
  have h1 : (fun w : ℂ => rationalMap d N D (sphereInv w)) =
      fun w => ratio ((N.reflect d).eval w) ((D.reflect d).eval w) := by
    funext w
    rcases eq_or_ne w 0 with rfl | hw
    · rw [sphereInv_zero, h0, h0]
      rfl
    · rw [sphereInv_coe_of_ne hw, eval_reflect h.natDegree_num_le hw,
        eval_reflect h.natDegree_den_le hw]
      refine (ratio_eq_ratio_iff (h.eval_ne_zero _) ?_).2 (by ring)
      simpa [hw] using h.eval_ne_zero w⁻¹
  refine mdifferentiable_of_coordinates (fun z => mdifferentiableAt_ratio (hd N z) (hd D z)
    (h.eval_ne_zero z)) (h1 ▸ mdifferentiableAt_ratio (hd _ 0) (hd _ 0) ?_)
  rw [h0, h0]
  exact h.coeff_ne_zero

/-- The equation of a fibre in the plane. -/
theorem apply_coe_eq_iff (huv : u ≠ 0 ∨ v ≠ 0) (z : ℂ) :
    rationalMap d N D z = ratio u v ↔ (C v * N - C u * D).eval z = 0 := by
  refine (ratio_eq_ratio_iff (h.eval_ne_zero z) huv).trans ?_
  rw [eval_sub, eval_C_mul, eval_C_mul, sub_eq_zero, mul_comm v]

/-- The equation of a fibre at `∞`. -/
theorem apply_infty_eq_iff (huv : u ≠ 0 ∨ v ≠ 0) :
    rationalMap d N D ∞ = ratio u v ↔ (C v * N - C u * D).coeff d = 0 := by
  refine (ratio_eq_ratio_iff h.coeff_ne_zero huv).trans ?_
  rw [coeff_sub, coeff_C_mul, coeff_C_mul, sub_eq_zero, mul_comm v]

variable (hd : 0 < d)
include hd

/-- The equation of a fibre is not trivial. -/
theorem sub_ne_zero (huv : u ≠ 0 ∨ v ≠ 0) : C v * N - C u * D ≠ 0 := by
  have key {N D : ℂ[X]} {u v : ℂ} (h : IsFraction d N D) (hN : N.coeff d ≠ 0)
      (h0 : C v * N = C u * D) : u = 0 ∧ v = 0 := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root N fun hN' => hN
      (coeff_eq_zero_of_degree_lt (hN' ▸ by exact_mod_cast hd))
    have h1 : u * D.eval z = 0 := by
      simpa [hz.eq_zero] using (congrArg (Polynomial.eval z) h0).symm
    obtain rfl := (mul_eq_zero.1 h1).resolve_right ((h.eval_ne_zero z).resolve_left (not_not.2 hz))
    exact ⟨rfl, by simpa [hN] using congrArg (coeff · d) h0⟩
  intro h0
  rw [sub_eq_zero] at h0
  rcases h.coeff_ne_zero with hN | hD
  · have := key h hN h0
    tauto
  · have := key h.symm hD h0.symm
    tauto

variable (ht : Injective t)
include ht

/-- The equation of a fibre with `d` points in the plane. -/
theorem exists_sub_eq (huv : u ≠ 0 ∨ v ≠ 0) (hq : ∀ j, rationalMap d N D (t j) = ratio u v) :
    ∃ c ≠ 0, C v * N - C u * D = C c * Lagrange.nodal Finset.univ t := by
  have h1 := eq_C_mul_nodal (Q := C v * N - C u * D) ((natDegree_sub_le_of_le
    ((natDegree_C_mul_le _ _).trans h.natDegree_num_le)
    ((natDegree_C_mul_le _ _).trans h.natDegree_den_le)).trans_eq (max_self d)) ht fun j =>
      (h.apply_coe_eq_iff huv _).1 (hq j)
  refine ⟨_, fun h0 => h.sub_ne_zero hd huv ?_, h1⟩
  rw [h1, h0, C_0, zero_mul]

/-- The points of such a fibre are simple. -/
theorem eval_derivative_ne_zero (huv : u ≠ 0 ∨ v ≠ 0)
    (hq : ∀ j, rationalMap d N D (t j) = ratio u v) (j : Fin d) :
    (derivative (C v * N - C u * D)).eval (t j) ≠ 0 := by
  obtain ⟨c, hc, h1⟩ := h.exists_sub_eq hd ht huv hq
  have h2 := Lagrange.nodalWeight_ne_zero (s := Finset.univ) ht.injOn (Finset.mem_univ j)
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ j)] at h2
  rw [h1, derivative_C_mul, eval_C_mul]
  exact mul_ne_zero hc fun h0 => h2 (by rw [h0, inv_zero])

/-- **A fibre with `d` points** in the plane has no other points. -/
theorem preimage_eq (hq : ∀ j, rationalMap d N D (t j) = q) :
    rationalMap d N D ⁻¹' {q} = range fun j => (t j : OnePoint ℂ) := by
  obtain ⟨u, v, huv, rfl⟩ := exists_ratio_eq q
  refine (range_subset_iff.2 hq).antisymm' fun x hx => ?_
  obtain ⟨c, hc, h1⟩ := h.exists_sub_eq hd ht huv hq
  induction x using OnePoint.rec with
  | infty =>
    have h2 := (h.apply_infty_eq_iff huv).1 hx
    rw [h1, coeff_C_mul, coeff_nodal, mul_one] at h2
    exact absurd h2 hc
  | coe z =>
    have h2 := (h.apply_coe_eq_iff huv z).1 hx
    rw [h1, eval_C_mul, mul_eq_zero, or_iff_right hc, Lagrange.eval_nodal,
      Finset.prod_eq_zero_iff] at h2
    obtain ⟨j, -, hj⟩ := h2
    exact ⟨j, congrArg _ (sub_eq_zero.1 hj).symm⟩

/-- If there are `d` poles, they are simple. -/
theorem order_eq_neg_one (hq : ∀ j, rationalMap d N D (t j) = ∞) (j : Fin d) :
    RiemannSurface.order (fun x => coordinate (rationalMap d N D x)) (t j) = -1 := by
  have hinf : (∞ : OnePoint ℂ) = ratio 1 0 := (if_pos rfl).symm
  have h0 := (h.apply_coe_eq_iff (.inl one_ne_zero) _).1 ((hq j).trans hinf)
  have h1 := h.eval_derivative_ne_zero hd ht (.inl one_ne_zero) (fun j => (hq j).trans hinf) j
  simp only [C_0, C_1, zero_mul, one_mul, zero_sub, eval_neg, derivative_neg, neg_ne_zero,
    neg_eq_zero] at h0 h1
  have hN := (h.eval_ne_zero (t j)).resolve_right (not_not.2 h0)
  have ha (P : ℂ[X]) : AnalyticAt ℂ (fun z => P.eval z) (t j) := P.differentiable.analyticAt _
  have hc : chartAt ℂ (t j : OnePoint ℂ) (t j : OnePoint ℂ) = t j := chartZero_coe _
  rw [RiemannSurface.order, hc]
  change meromorphicOrderAt (fun z : ℂ => coordinate (ratio (N.eval z) (D.eval z))) (t j) = -1
  simp only [coordinate_ratio]
  rw [fun_meromorphicOrderAt_div (ha N).meromorphicAt (ha D).meromorphicAt,
    (ha N).meromorphicOrderAt_eq, (ha D).meromorphicOrderAt_eq,
    (ha N).analyticOrderAt_eq_zero.2 hN,
    (ha D).analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 (by simpa using h1)]
  rfl

/-- **All but finitely many fibres have `d` points** if the fibre over `∞` has. -/
theorem finite_ncard_ne (hq : ∀ j, rationalMap d N D (t j) = ∞) :
    {q | (rationalMap d N D ⁻¹' {q}).ncard ≠ d}.Finite := by
  have h1 := RiemannSurfaceFibre.finite_ncard_preimage_ne h.mdifferentiable (q := ∞) fun x hx => by
    obtain ⟨j, rfl⟩ := (h.preimage_eq hd ht hq).subset hx
    exact exists_injOn_of_order_coordinate hx (h.order_eq_neg_one hd ht hq j)
  have h2 : Injective fun j => (t j : OnePoint ℂ) := coe_injective.comp ht
  rwa [h.preimage_eq hd ht hq, ← image_univ, ncard_image_of_injective _ h2, ncard_univ,
    Nat.card_fin] at h1

end IsFraction

/-! ### Parameters -/

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {b : E}

open scoped ContDiff in
/-- **Simple zeros depend holomorphically on parameters.** -/
theorem exists_analyticAt_zero {F : E × ℂ → ℂ} {z F' : ℂ} (hF : AnalyticAt ℂ F (b, z))
    (h0 : F (b, z) = 0) (hF' : HasDerivAt (fun w => F (b, w)) F' z) (hne : F' ≠ 0) :
    ∃ T : E → ℂ, AnalyticAt ℂ T b ∧ T b = z ∧ ∀ᶠ x in 𝓝 (b, z), F x = 0 ↔ T x.1 = x.2 := by
  have hf : ContDiffAt ℂ ω F (b, z) := hF.contDiffAt
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hinv : (fderiv ℂ F (b, z) ∘L .inr ℂ E ℂ).IsInvertible := by
    have h1 : HasDerivAt (fun w => F (b, w)) (fderiv ℂ F (b, z) (0, 1)) z :=
      hF.differentiableAt.hasFDerivAt.comp_hasDerivAt z
        ((hasDerivAt_const z b).prodMk (hasDerivAt_id z))
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hne),
      ContinuousLinearMap.ext_ring ?_⟩
    simp [← h1.unique hF']
  refine ⟨hf.implicitFunction hω hinv, (hf.contDiffAt_implicitFunction hω hinv).analyticAt,
    hf.implicitFunction_apply_self hω hinv, ?_⟩
  filter_upwards [hf.eventually_apply_eq_iff_implicitFunction hω hinv] with x hx
  rw [← hx, h0]

/-- **The points of a fibre depend holomorphically on parameters.** -/
theorem exists_analyticAt_fibre {N D : E → ℂ[X]} (h : ∀ᶠ x in 𝓝 b, IsFraction d (N x) (D x))
    (hN : ∀ z, AnalyticAt ℂ (fun x : E × ℂ => (N x.1).eval x.2) (b, z))
    (hD : ∀ z, AnalyticAt ℂ (fun x : E × ℂ => (D x.1).eval x.2) (b, z)) (hd : 0 < d)
    (ht : Injective t) (hq : ∀ j, rationalMap d (N b) (D b) (t j) = q) (j : Fin d) :
    ∃ T : E → ℂ, AnalyticAt ℂ T b ∧ T b = t j ∧
      ∀ᶠ x in 𝓝 (b, t j), rationalMap d (N x.1) (D x.1) (x.2 : ℂ) = q ↔ T x.1 = x.2 := by
  obtain ⟨u, v, huv, rfl⟩ := exists_ratio_eq q
  have hF : AnalyticAt ℂ (fun x : E × ℂ => (C v * N x.1 - C u * D x.1).eval x.2) (b, t j) := by
    simpa using ((analyticAt_const (v := v)).fun_mul (hN (t j))).fun_sub
      ((analyticAt_const (v := u)).fun_mul (hD (t j)))
  obtain ⟨T, hT, hTb, hTF⟩ := exists_analyticAt_zero hF
    ((h.self_of_nhds.apply_coe_eq_iff huv _).1 (hq j)) ((C v * N b - C u * D b).hasDerivAt (t j))
    (h.self_of_nhds.eval_derivative_ne_zero hd ht huv hq j)
  refine ⟨T, hT, hTb, ?_⟩
  filter_upwards [hTF, continuousAt_fst.eventually h] with x hx hx'
  rw [← hx, hx'.apply_coe_eq_iff huv]

end Family

end GromovWitten

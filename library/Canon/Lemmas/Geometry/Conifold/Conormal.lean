import Canon.Geometry.Conifold.SolidTorus
import Canon.Lemmas.Geometry.Conifold.Basic
import Canon.Lemmas.Geometry.Conifold.Chart
import Canon.Lemmas.Geometry.Conifold.LagrangianSubspace

/-!
# The conormal of a knot and its shift along the velocity

For a frame `γ, T, e₁, e₂` along a knot the covectors `c T + v₁ e₁ + v₂ e₂` over the knot form a
Lagrangian solid torus in the cotangent bundle of the three-sphere.  For `c = 0` it is the
conormal, an exact torus that is a cone off the knot; for `c = 1` it is the shift of the conormal
along the one-form `|γ'| dt`, which is not exact and is asymptotic to the cone over the unit
conormal.

## Main definitions

* `ConifoldTransition.displacedTorus`: the parametrised solid torus.

## Main results

* `ConifoldTransition.IsKnotFrame.conormal_spec`: the properties of the conormal.
* `ConifoldTransition.IsKnotFrame.displacedTorus_spec`: the properties of the shifted conormal.
-/

open scoped ContDiff RealInnerProductSpace
open Real

noncomputable section

namespace ConifoldTransition

/-- The covectors `c T + v₁ e₁ + v₂ e₂` over the points of the knot. -/
def displacedTorus (γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)) (c : ℝ) (x : ℝ × ℂ) :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  (γ x.1, c • T x.1 + x.2.re • e₁ x.1 + x.2.im • e₂ x.1)

/-- The unit conormal, parametrised by the parameter of the knot and an angle. -/
def unitConormalTorus (γ e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)) (x : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  (γ x.1, cos x.2 • e₁ x.1 + sin x.2 • e₂ x.1)

namespace IsKnotFrame

variable {γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)} (hF : IsKnotFrame γ T e₁ e₂)
include hF

/-- The coordinates in the frame of a covector over the knot. -/
theorem eq_combination {t : ℝ} {p : EuclideanSpace ℝ (Fin 4)} (hp : ⟪γ t, p⟫ = 0) :
    p = ⟪T t, p⟫ • T t + ⟪e₁ t, p⟫ • e₁ t + ⟪e₂ t, p⟫ • e₂ t := by
  have hs := (hF.orthonormal t).linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  have h := (OrthonormalBasis.mk (hF.orthonormal t) hs.ge).sum_repr' p
  simp [Fin.sum_univ_four, OrthonormalBasis.coe_mk, hp] at h
  exact h.symm

/-- The value on the velocity is the first coordinate times the speed. -/
theorem inner_deriv (t : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    ⟪p, deriv γ t⟫ = ⟪T t, p⟫ * ‖deriv γ t‖ := by
  rw [hF.deriv_eq t, real_inner_smul_right, real_inner_comm, ← hF.deriv_eq t, mul_comm]

/-- The scalar products of a combination of the normal fields and the velocity. -/
theorem inner_combination (t a b c : ℝ) :
    ⟪γ t, a • T t + b • e₁ t + c • e₂ t⟫ = 0 ∧ ⟪T t, a • T t + b • e₁ t + c • e₂ t⟫ = a ∧
      ⟪a • T t + b • e₁ t + c • e₂ t, deriv γ t⟫ = a * ‖deriv γ t‖ ∧
      ⟪e₁ t, a • T t + b • e₁ t + c • e₂ t⟫ = b ∧ ⟪e₂ t, a • T t + b • e₁ t + c • e₂ t⟫ = c := by
  obtain ⟨-, n1, n2, n3, h01, h02, h03, h12, h13, h23⟩ := hF.inner_table t
  have hT : ⟪T t, a • T t + b • e₁ t + c • e₂ t⟫ = a := by
    simp [inner_add_right, real_inner_smul_right, h12, h13, n1]
  refine ⟨by simp [inner_add_right, real_inner_smul_right, h01, h02, h03], hT, ?_, ?_, ?_⟩
  · rw [hF.inner_deriv, hT]
  · simp [inner_add_right, real_inner_smul_right, real_inner_comm (T t) (e₁ t), h12, h23,
      n2]
  · simp [inner_add_right, real_inner_smul_right, real_inner_comm (T t) (e₂ t),
      real_inner_comm (e₁ t) (e₂ t), h13, h23, n3]

/-- The velocity is orthogonal to a normal vector. -/
theorem inner_normal_deriv (t a b : ℝ) : ⟪a • e₁ t + b • e₂ t, deriv γ t⟫ = 0 := by
  simpa using (hF.inner_combination t 0 a b).2.2.1

theorem contDiff_displacedTorus (c : ℝ) : ContDiff ℝ ∞ (displacedTorus γ T e₁ e₂ c) := by
  have ht : ContDiff ℝ ∞ fun x : ℝ × ℂ => x.1 := contDiff_fst
  have hre : ContDiff ℝ ∞ fun x : ℝ × ℂ => x.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun x : ℝ × ℂ => x.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have h0 : ContDiff ℝ ∞ fun x : ℝ × ℂ => γ x.1 := hF.contDiff_curve.comp ht
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℂ => T x.1 := hF.contDiff_tangent.comp ht
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℂ => e₁ x.1 := hF.contDiff_normal₁.comp ht
  have h3 : ContDiff ℝ ∞ fun x : ℝ × ℂ => e₂ x.1 := hF.contDiff_normal₂.comp ht
  exact h0.prodMk (((h1.const_smul c).add (hre.smul h2)).add (him.smul h3))

theorem displacedTorus_periodic (c t : ℝ) (v : ℂ) :
    displacedTorus γ T e₁ e₂ c (t + 2 * π, v) = displacedTorus γ T e₁ e₂ c (t, v) := by
  simp [displacedTorus, hF.periodic_curve t, hF.periodic_tangent t, hF.periodic_normal₁ t,
    hF.periodic_normal₂ t]

/-- The differential of the solid torus. -/
theorem fderiv_displacedTorus (c : ℝ) (x u : ℝ × ℂ) :
    fderiv ℝ (displacedTorus γ T e₁ e₂ c) x u =
      (u.1 • deriv γ x.1, u.1 • (c • deriv T x.1 + x.2.re • deriv e₁ x.1 + x.2.im • deriv e₂ x.1) +
        u.2.re • e₁ x.1 + u.2.im • e₂ x.1) := by
  have hf : ∀ f : ℝ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ f →
      HasFDerivAt (fun y : ℝ × ℂ => f y.1)
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv f x.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℂ)) x := fun f hf =>
    (hf.differentiable (by simp) x.1).hasDerivAt.hasFDerivAt.comp x hasFDerivAt_fst
  have hre : HasFDerivAt (fun y : ℝ × ℂ => y.2.re)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) x :=
    Complex.reCLM.hasFDerivAt.comp x hasFDerivAt_snd
  have him : HasFDerivAt (fun y : ℝ × ℂ => y.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) x :=
    Complex.imCLM.hasFDerivAt.comp x hasFDerivAt_snd
  have h := (hf γ hF.contDiff_curve).prodMk ((((hf T hF.contDiff_tangent).const_smul c).add
    (hre.smul (hf e₁ hF.contDiff_normal₁))).add (him.smul (hf e₂ hF.contDiff_normal₂)))
  rw [show fderiv ℝ (displacedTorus γ T e₁ e₂ c) x = _ from HasFDerivAt.fderiv h]
  refine Prod.ext ?_ ?_ <;> simp
  module

theorem injective_fderiv_displacedTorus (c : ℝ) (x : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (displacedTorus γ T e₁ e₂ c) x) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  rw [hF.fderiv_displacedTorus, Prod.mk_eq_zero] at hu
  obtain ⟨h1, h2⟩ := hu
  have hu1 : u.1 = 0 := (smul_eq_zero.1 h1).resolve_right (hF.deriv_ne_zero x.1)
  rw [hu1, zero_smul, zero_add] at h2
  obtain ⟨-, -, -, h3, h4⟩ := hF.inner_combination x.1 0 u.2.re u.2.im
  rw [zero_smul, zero_add, h2, inner_zero_right] at h3 h4
  exact Prod.ext hu1 (Complex.ext h3.symm h4.symm)

/-- A point of the torus determines the coordinates. -/
theorem displacedTorus_eq {c d : ℝ} {x y : ℝ × ℂ}
    (h : displacedTorus γ T e₁ e₂ c x = displacedTorus γ T e₁ e₂ d y) :
    c = d ∧ x.2 = y.2 ∧ ∃ k : ℤ, x.1 - y.1 = k * (2 * π) := by
  obtain ⟨k, hk⟩ := hF.injective x.1 y.1 (congrArg Prod.fst h)
  have h2 := congrArg Prod.snd h
  have hx : x.1 = y.1 + k * (2 * π) := by linarith
  simp only [displacedTorus, hx, hF.periodic_tangent.int_mul k y.1,
    hF.periodic_normal₁.int_mul k y.1, hF.periodic_normal₂.int_mul k y.1] at h2
  obtain ⟨-, a1, -, a2, a3⟩ := hF.inner_combination y.1 c x.2.re x.2.im
  obtain ⟨-, b1, -, b2, b3⟩ := hF.inner_combination y.1 d y.2.re y.2.im
  rw [h2] at a1 a2 a3
  exact ⟨a1.symm.trans b1, Complex.ext (a2.symm.trans b2) (a3.symm.trans b3), k, hk⟩

/-- The norm of the covector. -/
theorem norm_sq_displacedTorus_snd (c : ℝ) (x : ℝ × ℂ) :
    ‖(displacedTorus γ T e₁ e₂ c x).2‖ ^ 2 = c ^ 2 + ‖x.2‖ ^ 2 := by
  have h := hF.norm_sq_combination x.1 0 c x.2.re x.2.im
  simp only [zero_smul, zero_add] at h
  rw [displacedTorus, h, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem displacedTorus_isProperSolidTorus (c : ℝ) :
    IsProperSolidTorus (displacedTorus γ T e₁ e₂ c) := by
  refine ⟨hF.contDiff_displacedTorus c, hF.displacedTorus_periodic c,
    hF.injective_fderiv_displacedTorus c, fun x y h => (hF.displacedTorus_eq h).2, fun r => ?_⟩
  refine ((Metric.isBounded_Icc (0 : ℝ) (2 * π)).prod
    (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := r))).subset ?_
  rintro x ⟨hx, hn⟩
  refine ⟨hx, mem_closedBall_zero_iff.2 (le_trans ?_ hn)⟩
  refine le_trans ?_ (norm_snd_le _)
  have h := hF.norm_sq_displacedTorus_snd c x
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (h ▸ le_add_of_nonneg_left (sq_nonneg c))

/-- The torus is the set of covectors over the knot whose value on the velocity is `c` times the
speed. -/
theorem range_displacedTorus (c : ℝ) :
    Set.range (displacedTorus γ T e₁ e₂ c) =
      displacedConormal γ (fun t => c * ‖deriv γ t‖) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨h0, -, h2, -⟩ := hF.inner_combination y.1 c y.2.re y.2.im
    exact ⟨⟨(hF.inner_table y.1).1, h0⟩, y.1, rfl, h2⟩
  · rintro ⟨⟨-, hperp⟩, t, hq, hval⟩
    rw [hF.inner_deriv] at hval
    have hc : ⟪T t, x.2⟫ = c :=
      mul_right_cancel₀ (norm_ne_zero_iff.2 (hF.deriv_ne_zero t)) hval
    refine ⟨(t, ⟨⟪e₁ t, x.2⟫, ⟪e₂ t, x.2⟫⟩), Prod.ext hq.symm ?_⟩
    have h := hF.eq_combination (p := x.2) (t := t) (hq ▸ hperp)
    rw [hc] at h
    exact h.symm

theorem displacedTorus_isLagrangianImmersion (c : ℝ) :
    IsLagrangianImmersion cotangentSphereTangent canonicalForm (displacedTorus γ T e₁ e₂ c) := by
  refine isLagrangianImmersion_cotangentSphere (hF.contDiff_displacedTorus c) (fun x => ?_)
    (hF.injective_fderiv_displacedTorus c) fun x u v => ?_
  · exact ⟨(hF.inner_table x.1).1, (hF.inner_combination x.1 c x.2.re x.2.im).1⟩
  rw [canonicalForm_apply, hF.fderiv_displacedTorus, hF.fderiv_displacedTorus]
  have h : ∀ w : ℝ × ℂ, ⟪w.2.re • e₁ x.1 + w.2.im • e₂ x.1, deriv γ x.1⟫ = 0 := fun w =>
    hF.inner_normal_deriv _ _ _
  simp only [inner_add_left, real_inner_smul_right, real_inner_smul_left] at h ⊢
  linear_combination v.1 * h u - u.1 * h v

/-- The pullback of the Liouville form. -/
theorem liouvilleOneForm_displacedTorus (c : ℝ) (x u : ℝ × ℂ) :
    liouvilleOneForm (displacedTorus γ T e₁ e₂ c x)
        ![fderiv ℝ (displacedTorus γ T e₁ e₂ c) x u] = u.1 * (c * ‖deriv γ x.1‖) := by
  have h : ∀ y v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      liouvilleOneForm y ![v] = ⟪y.2, v.1⟫ := fun y v => by simp [liouvilleOneForm]
  rw [h, hF.fderiv_displacedTorus, real_inner_smul_right]
  exact congrArg (u.1 * ·) (hF.inner_combination x.1 c x.2.re x.2.im).2.2.1

/-- **The conormal of a knot.** -/
theorem conormal_spec :
    ∃ iN : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      IsProperSolidTorus iN ∧ Set.range iN = conormal γ ∧
        IsLagrangianImmersion cotangentSphereTangent canonicalForm iN ∧ IsExactPullback liouvilleOneForm iN ∧
        {x | x ∈ conormal γ ∧ x.2 = 0} = Set.range (fun t => (γ t, 0)) ∧
        {x | x ∈ conormal γ ∧ x.2 ≠ 0} = ⋃ s, liouvilleFlow s '' unitConormal γ := by
  refine ⟨displacedTorus γ T e₁ e₂ 0, hF.displacedTorus_isProperSolidTorus 0, ?_,
    hF.displacedTorus_isLagrangianImmersion 0, ?_, ?_, ?_⟩
  · rw [hF.range_displacedTorus]
    simp [displacedConormal, conormal]
  · refine ⟨fun _ => 0, fun _ _ => rfl, differentiable_const 0, fun x u => ?_⟩
    rw [hF.liouvilleOneForm_displacedTorus]
    simp
  · refine Set.Subset.antisymm ?_ ?_
    · rintro x ⟨⟨-, t, ht, -⟩, h0⟩
      exact ⟨t, Prod.ext ht.symm h0.symm⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨⟨⟨(hF.inner_table t).1, inner_zero_right _⟩, t, rfl, inner_zero_left _⟩, rfl⟩
  · refine Set.Subset.antisymm ?_ ?_
    · rintro x ⟨⟨⟨hq, hperp⟩, t, ht, hv⟩, hne⟩
      refine Set.mem_iUnion.2 ⟨log ‖x.2‖, (x.1, ‖x.2‖⁻¹ • x.2), ⟨⟨⟨hq, ?_⟩, t, ht, ?_⟩, ?_⟩, ?_⟩
      · simp [real_inner_smul_right, hperp]
      · simp [real_inner_smul_left, hv]
      · exact norm_smul_inv_norm (𝕜 := ℝ) hne
      · simp [liouvilleFlow, exp_log (norm_pos_iff.2 hne), smul_smul, norm_ne_zero_iff.2 hne]
    · intro x hx
      obtain ⟨s, y, ⟨⟨⟨hq, hperp⟩, t, ht, hv⟩, hn⟩, rfl⟩ := Set.mem_iUnion.1 hx
      refine ⟨⟨⟨hq, ?_⟩, t, ht, ?_⟩, ?_⟩
      · simp [liouvilleFlow, real_inner_smul_right, hperp]
      · simp [liouvilleFlow, real_inner_smul_left, hv]
      · refine smul_ne_zero (exp_pos s).ne' fun h => ?_
        simp [h] at hn

theorem contDiff_unitConormalTorus : ContDiff ℝ ∞ (unitConormalTorus γ e₁ e₂) :=
  (hF.contDiff_curve.comp contDiff_fst).prodMk
    ((contDiff_snd.cos.smul (hF.contDiff_normal₁.comp contDiff_fst)).add
      (contDiff_snd.sin.smul (hF.contDiff_normal₂.comp contDiff_fst)))

/-- The parametrised unit conormal is the unit conormal. -/
theorem range_unitConormalTorus :
    Set.range (unitConormalTorus γ e₁ e₂) = unitConormal γ := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    have h := hF.norm_sq_combination y.1 0 0 (cos y.2) (sin y.2)
    simp only [zero_smul, zero_add, zero_pow two_ne_zero, cos_sq_add_sin_sq,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h
    obtain ⟨h0, -, -, -⟩ := hF.inner_combination y.1 0 (cos y.2) (sin y.2)
    rw [zero_smul, zero_add] at h0
    exact ⟨⟨⟨(hF.inner_table y.1).1, h0⟩, y.1, rfl, hF.inner_normal_deriv _ _ _⟩, h⟩
  · rintro ⟨⟨⟨-, hperp⟩, t, hq, hv⟩, hn⟩
    rw [hF.inner_deriv] at hv
    have hT : ⟪T t, x.2⟫ = 0 :=
      (mul_eq_zero.1 hv).resolve_right (norm_ne_zero_iff.2 (hF.deriv_ne_zero t))
    have h := hF.eq_combination (p := x.2) (t := t) (hq ▸ hperp)
    rw [hT, zero_smul, zero_add] at h
    set w : ℂ := ⟨⟪e₁ t, x.2⟫, ⟪e₂ t, x.2⟫⟩ with hw
    have hnw : ‖w‖ = 1 := by
      have h1 := hF.norm_sq_combination t 0 0 w.re w.im
      simp only [zero_smul, zero_add, zero_pow two_ne_zero] at h1
      rw [← h, hn, one_pow] at h1
      rw [Complex.norm_def, sqrt_eq_one, Complex.normSq_apply]
      linear_combination -h1
    have hw0 : w ≠ 0 := fun h => by simp [h] at hnw
    refine ⟨(t, Complex.arg w), Prod.ext hq.symm ?_⟩
    show cos (Complex.arg w) • e₁ t + sin (Complex.arg w) • e₂ t = x.2
    rw [Complex.cos_arg hw0, Complex.sin_arg, hnw, div_one, div_one]
    exact h.symm

/-- The parametrised unit conormal is an injective immersion of the torus. -/
theorem unitConormalTorus_facts :
    (∀ a b, unitConormalTorus γ e₁ e₂ (a + 2 * π, b) = unitConormalTorus γ e₁ e₂ (a, b) ∧
        unitConormalTorus γ e₁ e₂ (a, b + 2 * π) = unitConormalTorus γ e₁ e₂ (a, b)) ∧
      (∀ x, Function.Injective (fderiv ℝ (unitConormalTorus γ e₁ e₂) x)) ∧
      ∀ x y, unitConormalTorus γ e₁ e₂ x = unitConormalTorus γ e₁ e₂ y →
        ∃ k l : ℤ, x.1 - y.1 = k * (2 * π) ∧ x.2 - y.2 = l * (2 * π) := by
  have hZ : ∀ a b, unitConormalTorus γ e₁ e₂ (a, b) =
      displacedTorus γ T e₁ e₂ 0 (a, Complex.exp (b * Complex.I)) := fun a b => by
    simp [unitConormalTorus, displacedTorus, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  refine ⟨fun a b => ⟨by rw [hZ, hZ, hF.displacedTorus_periodic],
    by simp [unitConormalTorus]⟩, fun x => ?_, fun x y h => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro u hu
    have he : HasFDerivAt (fun z : ℝ × ℝ => (z.1, Complex.exp (z.2 * Complex.I)))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (Complex.exp (x.2 * Complex.I) • ((Complex.ofRealCLM.comp
            (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight Complex.I))) x := by
      refine (hasFDerivAt_fst.prodMk (((Complex.ofRealCLM.comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt (x := x)).mul_const
          Complex.I).cexp).congr_fderiv ?_
      ext <;> simp [mul_comm]
    have hd := ((hF.contDiff_displacedTorus 0).differentiable (by simp)
      (x.1, Complex.exp (x.2 * Complex.I))).hasFDerivAt.comp x he
    rw [show unitConormalTorus γ e₁ e₂ = _ from funext fun z => hZ z.1 z.2,
      show fderiv ℝ (fun z : ℝ × ℝ => displacedTorus γ T e₁ e₂ 0
        (z.1, Complex.exp (z.2 * Complex.I))) x = _ from hd.fderiv,
      ContinuousLinearMap.comp_apply] at hu
    have h := (injective_iff_map_eq_zero _).1 (hF.injective_fderiv_displacedTorus 0 _) _ hu
    simp [Complex.exp_ne_zero, Complex.I_ne_zero] at h
    exact Prod.ext h.1 h.2
  · rw [← Prod.eta x, ← Prod.eta y, hZ, hZ] at h
    obtain ⟨-, he, k, hk⟩ := hF.displacedTorus_eq h
    obtain ⟨l, hl⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    refine ⟨k, l, hk, ?_⟩
    have := congrArg Complex.im hl
    simp at this
    linarith

/-- The parametrised unit conormal consists of unit covectors. -/
theorem unitConormalTorus_mem (x : ℝ × ℝ) :
    unitConormalTorus γ e₁ e₂ x ∈ cotangentSphere ∧ ‖(unitConormalTorus γ e₁ e₂ x).2‖ = 1 :=
  have h : unitConormalTorus γ e₁ e₂ x ∈ unitConormal γ :=
    hF.range_unitConormalTorus ▸ Set.mem_range_self x
  ⟨h.1.1, h.2⟩

/-- The parametrised unit conormal is Legendrian. -/
theorem liouvilleOneForm_unitConormalTorus (x u : ℝ × ℝ) :
    liouvilleOneForm (unitConormalTorus γ e₁ e₂ x)
      ![fderiv ℝ (unitConormalTorus γ e₁ e₂) x u] = 0 := by
  have hd := hF.contDiff_unitConormalTorus.differentiable (by simp) x
  have hu : (fderiv ℝ (unitConormalTorus γ e₁ e₂) x u).1 = u.1 • deriv γ x.1 := by
    have h := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp x hd.hasFDerivAt
    have h' := ((hF.contDiff_curve.differentiable (by simp) x.1).hasDerivAt).hasFDerivAt.comp x
      (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
    exact (DFunLike.congr_fun (h.unique h') u).trans (by simp)
  simp only [liouvilleOneForm, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    Matrix.cons_val_zero, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.coe_fst', hu, real_inner_smul_right]
  exact mul_eq_zero_of_right _ (hF.inner_normal_deriv _ _ _)

omit hF in
/-- The deviation of the moved back torus from the cone. -/
theorem displacedTorus_deviation (c θ φ s : ℝ) :
    liouvilleFlow (-s) (displacedTorus γ T e₁ e₂ c (θ, Complex.exp (s + φ * Complex.I))) -
        unitConormalTorus γ e₁ e₂ (θ, φ) = exp (-s) • (0, c • T θ) := by
  have hs : exp (-s) * exp s = 1 := by rw [← exp_add]; simp
  refine Prod.ext (by simp [liouvilleFlow, displacedTorus, unitConormalTorus]) ?_
  simp [liouvilleFlow, displacedTorus, unitConormalTorus, Complex.exp_re, Complex.exp_im]
  match_scalars
  · ring
  · linear_combination cos φ * hs
  · linear_combination sin φ * hs

theorem displacedTorus_isAsymptoticToCone (c : ℝ) :
    IsAsymptoticToCone (unitConormal γ) (displacedTorus γ T e₁ e₂ c) := by
  obtain ⟨hper, himm, hinj⟩ := hF.unitConormalTorus_facts
  refine ⟨_, fun r => ⟨r, subset_rfl, subset_rfl⟩, 1, one_pos, fun x hx => ?_,
    fun t v _ => hF.displacedTorus_periodic c t v, (hF.contDiff_displacedTorus c).contDiffOn,
    1, unitConormalTorus γ e₁ e₂, one_pos, hF.contDiff_unitConormalTorus,
    hper, himm, hinj,
    hF.unitConormalTorus_mem, hF.liouvilleOneForm_unitConormalTorus,
    hF.range_unitConormalTorus, fun k => ?_⟩
  · refine ⟨⟨(hF.inner_table x.1).1, (hF.inner_combination x.1 c x.2.re x.2.im).1⟩, fun h0 => ?_⟩
    have h := hF.norm_sq_displacedTorus_snd c x
    rw [h0, norm_zero] at h
    nlinarith [sq_nonneg c]
  let G : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun x =>
    exp (-x.2.2) • ((0 : EuclideanSpace ℝ (Fin 4)), c • T x.1)
  have hG : ContDiff ℝ ∞ G := by
    have hT : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => T x.1 := hF.contDiff_tangent.comp contDiff_fst
    exact contDiff_snd.snd.neg.exp.smul (contDiff_const.prodMk (hT.const_smul c))
  have hscale : ∀ s : ℝ, ∀ x : ℝ × ℝ × ℝ,
      iteratedFDeriv ℝ k G (x + (0, 0, s)) = exp (-s) • iteratedFDeriv ℝ k G x := fun s x => by
    rw [← iteratedFDeriv_comp_add_right k (0, 0, s) x,
      ← iteratedFDeriv_const_smul_apply' (hG.of_le (by exact_mod_cast le_top)).contDiffAt]
    congr 1
    funext y
    simp [G, smul_smul, ← mul_assoc, ← exp_add, neg_add_rev, add_comm]
  have hinv : ∀ (n : ℤ) (φ : ℝ) (x : ℝ × ℝ × ℝ),
      iteratedFDeriv ℝ k G (x + (n * (2 * π), φ, 0)) = iteratedFDeriv ℝ k G x := fun n φ x => by
    rw [← iteratedFDeriv_comp_add_right k ((n : ℝ) * (2 * π), φ, (0 : ℝ)) x]
    congr 1
    funext y
    simp [G, hF.periodic_tangent.int_mul n y.1]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).bddAbove_image
    (f := fun θ : ℝ => ‖iteratedFDeriv ℝ k G (θ, 0, 0)‖)
    ((hG.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.comp
      (continuous_id.prodMk continuous_const)).continuousOn
  refine ⟨C, fun θ φ s _ => ?_⟩
  rw [show (fun x : ℝ × ℝ × ℝ => liouvilleFlow (-x.2.2) (displacedTorus γ T e₁ e₂ c
      (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I))) - unitConormalTorus γ e₁ e₂ (x.1, x.2.1)) = G
    from funext fun x => displacedTorus_deviation c x.1 x.2.1 x.2.2]
  have h0 := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
  rw [zero_add] at h0
  have hpt : (θ, φ, s) = ((toIcoMod Real.two_pi_pos 0 θ, (0 : ℝ), (0 : ℝ)) +
      ((toIcoDiv Real.two_pi_pos 0 θ : ℝ) * (2 * π), φ, 0)) + (0, 0, s) := by
    have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 θ
    rw [zsmul_eq_mul] at h
    simp [h]
  rw [hpt, hscale, hinv, norm_smul, norm_of_nonneg (exp_nonneg _), mul_comm]
  simpa using mul_le_mul_of_nonneg_right
    (hC (Set.mem_image_of_mem _ (Set.Ico_subset_Icc_self h0))) (exp_nonneg (-s))

/-- **The shifted conormal of a knot.** -/
theorem displacedTorus_spec :
    ContDiff ℝ ∞ (fun t => ‖deriv γ t‖) ∧ Function.Periodic (fun t => ‖deriv γ t‖) (2 * π) ∧
      (∫ t in (0 : ℝ)..(2 * π), ‖deriv γ t‖) ≠ 0 ∧
      IsProperSolidTorus (displacedTorus γ T e₁ e₂ 1) ∧
      Set.range (displacedTorus γ T e₁ e₂ 1) = displacedConormal γ (fun t => ‖deriv γ t‖) ∧
      IsLagrangianImmersion cotangentSphereTangent canonicalForm (displacedTorus γ T e₁ e₂ 1) ∧
      ¬ IsExactPullback liouvilleOneForm (displacedTorus γ T e₁ e₂ 1) ∧
      (∃ c > 0, ∀ x, c ≤ ‖(displacedTorus γ T e₁ e₂ 1 x).2‖) ∧
      (∀ R : ℝ, ∃ x ∈ Set.range (displacedTorus γ T e₁ e₂ 1), R ≤ ‖x.2‖ ∧
        ∃ s, 0 < s ∧ liouvilleFlow s x ∉ Set.range (displacedTorus γ T e₁ e₂ 1)) ∧
      IsAsymptoticToCone (unitConormal γ) (displacedTorus γ T e₁ e₂ 1) := by
  have hdγ : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hF.contDiff_curve).2
  have hf : ContDiff ℝ ∞ fun t => ‖deriv γ t‖ := hdγ.norm ℝ hF.deriv_ne_zero
  refine ⟨hf, fun t => ?_, ?_, hF.displacedTorus_isProperSolidTorus 1, ?_,
    hF.displacedTorus_isLagrangianImmersion 1, ?_, ⟨1, one_pos, fun x => ?_⟩, fun R => ?_,
    hF.displacedTorus_isAsymptoticToCone 1⟩
  · show ‖deriv γ (t + 2 * π)‖ = ‖deriv γ t‖
    rw [← deriv_comp_add_const, show (fun x => γ (x + 2 * π)) = γ from funext hF.periodic_curve]
  · exact (intervalIntegral.intervalIntegral_pos_of_pos (hf.continuous.intervalIntegrable _ _)
      (fun t => norm_pos_iff.2 (hF.deriv_ne_zero t)) two_pi_pos).ne'
  · rw [hF.range_displacedTorus]
    simp
  · rintro ⟨g, hper, hg, h⟩
    have hd : ∀ t, HasDerivAt (fun r => g (r, 0)) ‖deriv γ t‖ t := fun t => by
      have h1 := (hg (t, 0)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
      rw [h, hF.liouvilleOneForm_displacedTorus] at h1
      simp only [one_mul] at h1
      exact h1
    have hmono : StrictMono fun r => g (r, 0) :=
      strictMono_of_deriv_pos fun t => by
        rw [(hd t).deriv]
        exact norm_pos_iff.2 (hF.deriv_ne_zero t)
    have := hmono (lt_add_of_pos_right (0 : ℝ) two_pi_pos)
    simp only [hper] at this
    exact lt_irrefl _ this
  · have h := hF.norm_sq_displacedTorus_snd 1 x
    nlinarith [norm_nonneg (displacedTorus γ T e₁ e₂ 1 x).2, sq_nonneg ‖x.2‖]
  · refine ⟨_, ⟨(0, (R : ℂ)), rfl⟩, ?_, 1, one_pos, ?_⟩
    · have h := hF.norm_sq_displacedTorus_snd 1 (0, (R : ℂ))
      rw [show ‖((0, (R : ℂ)) : ℝ × ℂ).2‖ = |R| from Complex.norm_real R, sq_abs] at h
      nlinarith [norm_nonneg (displacedTorus γ T e₁ e₂ 1 (0, (R : ℂ))).2]
    · rintro ⟨y, hy⟩
      have h : displacedTorus γ T e₁ e₂ 1 y =
          displacedTorus γ T e₁ e₂ (exp 1) (0, ((exp 1 * R : ℝ) : ℂ)) := by
        rw [hy]
        simp [liouvilleFlow, displacedTorus, smul_smul, -Complex.ofReal_exp, -Complex.ofReal_mul]
      exact (one_lt_exp_iff.2 one_pos).ne (hF.displacedTorus_eq h).1

end IsKnotFrame

end ConifoldTransition

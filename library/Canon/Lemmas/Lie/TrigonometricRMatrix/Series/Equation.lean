import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Kernel
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# The functional equations of the kernel of a family of operators

For negative real parts of `x` and `y` the left side of the equation of the kernel is the series of
`exp (i x / N) exp (j y / N)` times the defect of the family in the degrees `(i - j, j)`. The
defect vanishes outside finitely many degrees, so the equation holds exactly when it vanishes. The
same holds for the unitarity of the kernel and the equation of the form.

## Main definitions

* `LieAlgebra.BelavinDrinfeld.LoopEquation`: the equation of a unitary kernel at two arguments.

## Main results

* `LieAlgebra.BelavinDrinfeld.IsLoopCayley.loopEquation`,
  `LieAlgebra.BelavinDrinfeld.IsLoopCayley.form_loopKernel`: the kernel of a family satisfies the
  equations.
* `LieAlgebra.BelavinDrinfeld.isLoopCayley_of_loopKernel`: the converse.
-/

noncomputable section

open Module Complex Set Filter Topology

namespace LieAlgebra.BelavinDrinfeld

section Defs

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- The equation of a unitary kernel at one pair of arguments. -/
def LoopEquation (R : ℂ → Module.End ℂ g) (x y : ℂ) : Prop :=
  ∀ η ζ : g, ⁅R x η, R (x + y) ζ⁆ + R x ⁅R y ζ, η⁆ - R (x + y) ⁅R (-y) η, ζ⁆ = 0

/-- The failure of the equation of the family in two degrees. -/
def loopDefect (F : ℤ → Module.End ℂ g) (m n : ℤ) (x y : g) : g :=
  ⁅F m x, F n y⁆ - F (m + n) (⁅F m x, y⁆ + ⁅x, F n y⁆ - ⁅x, y⁆)

/-- The defect is supported in a square. -/
theorem loopDefect_eq_zero {B : LinearMap.BilinForm ℂ g} {N : ℕ} {V : ℤ → Submodule ℂ g}
    {F : ℤ → Module.End ℂ g} {D : ℕ} (hV : IsPeriodicGrading B N V)
    (hmem : ∀ {n : ℤ} {x : g}, x ∈ V n → F n x ∈ V n)
    (hD : ∀ (n : ℤ) (x : g), x ∈ V n → ((D : ℤ) < n → F n x = x) ∧ (n < -(D : ℤ) → F n x = 0))
    {m n : ℤ} {x y : g} (hx : x ∈ V m) (hy : y ∈ V n)
    (h : 2 * (D : ℤ) < |m| ∨ 2 * (D : ℤ) < |n|) : loopDefect F m n x y = 0 := by
  have hxy : ⁅F m x, y⁆ ∈ V (m + n) := hV.lie_mem (hmem hx) hy
  have hxy' : ⁅x, F n y⁆ ∈ V (m + n) := hV.lie_mem hx (hmem hy)
  have hxy'' : ⁅x, y⁆ ∈ V (m + n) := hV.lie_mem hx hy
  have hw : ⁅F m x, y⁆ + ⁅x, F n y⁆ - ⁅x, y⁆ ∈ V (m + n) := sub_mem (add_mem hxy hxy') hxy''
  rw [loopDefect]
  rw [lt_abs, lt_abs] at h
  by_cases hm : (D : ℤ) < m
  · rw [(hD m x hx).1 hm] at hw ⊢
    by_cases hn : n < -(D : ℤ)
    · simp [(hD n y hy).2 hn]
    · by_cases hmn : (D : ℤ) < m + n
      · rw [(hD _ _ hw).1 hmn]
        abel
      · have hn' : (D : ℤ) < n := by omega
        omega
  by_cases hm' : m < -(D : ℤ)
  · rw [(hD m x hx).2 hm'] at hw ⊢
    by_cases hn : (D : ℤ) < n
    · simp [(hD n y hy).1 hn]
    · rw [(hD _ _ hw).2 (by omega)]
      simp
  by_cases hn : (D : ℤ) < n
  · rw [(hD n y hy).1 hn] at hw ⊢
    rw [(hD _ _ hw).1 (by omega)]
    abel
  · rw [(hD n y hy).2 (by omega)] at hw ⊢
    rw [(hD _ _ hw).2 (by omega)]
    simp

end Defs

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

/-- The exponential of a number with negative real part is not one. -/
theorem exp_ne_one_of_re_neg {u : ℂ} (hu : u.re < 0) : exp u ≠ 1 := fun h ↦ by
  have h' := congrArg (fun c : ℂ ↦ ‖c‖) h
  rw [norm_exp, norm_one, Real.exp_eq_one_iff] at h'
  linarith

/-- An entire function that vanishes for negative real part vanishes. -/
theorem eq_zero_of_eqOn_re_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} (hf : Differentiable ℂ f) (h : ∀ u : ℂ, u.re < 0 → f u = 0)
    (u : ℂ) : f u = 0 := by
  have hev : f =ᶠ[𝓝 (-1)] 0 :=
    eventually_of_mem ((isOpen_lt continuous_re continuous_const).mem_nhds (by simp)) h
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ ↦ hf.analyticAt z)
    analyticOnNhd_const hev) u

/-- A finite combination of monomials in `exp (u / N)` that vanishes for negative real part has
zero coefficients. -/
theorem eq_zero_of_sum_loopExp {N : ℕ} (hN : N ≠ 0) {M : Type*} [AddCommGroup M] [Module ℂ M]
    {s : Finset ℤ} {v : ℤ → M}
    (h : ∀ u : ℂ, u.re < 0 → ∑ n ∈ s, loopExp N n u • v n = 0) {n : ℤ} (hn : n ∈ s) : v n = 0 := by
  let χ : ℤ → Multiplicative ℕ →* ℂ := fun n ↦ powersHom ℂ (loopExp N n (-1))
  have hinj : Function.Injective χ := fun m n hmn ↦ by
    have := congrArg (fun c ↦ ‖c‖) (DFunLike.congr_fun hmn (Multiplicative.ofAdd 1))
    simp [χ, loopExp, norm_exp, hN] at this
    exact this
  refine (Module.forall_dual_apply_eq_zero_iff ℂ (v n)).1 fun ξ ↦ ?_
  have hli := (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp χ hinj
  have h0 := linearIndependent_iff'.1 hli s (fun n ↦ loopExp N n (-1) * ξ (v n)) ?_ n hn
  · exact (mul_eq_zero.1 h0).resolve_left (exp_ne_zero _)
  funext k
  have hk := congrArg ξ (h (-((k.toAdd + 1 : ℕ) : ℂ)) (by
    rw [neg_re, natCast_re, neg_lt_zero]
    exact_mod_cast Nat.succ_pos _))
  rw [map_sum, map_zero] at hk
  rw [Finset.sum_apply, Pi.zero_apply]
  refine Eq.trans (Finset.sum_congr rfl fun m _ ↦ ?_) hk
  rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Function.comp_apply, powersHom_apply,
    loopExp, loopExp, ← exp_nat_mul, mul_right_comm, ← exp_add]
  push_cast
  ring_nf

variable {B : LinearMap.BilinForm ℂ g} {N : ℕ} {V : ℤ → Submodule ℂ g} {F : ℤ → Module.End ℂ g}
  {D : ℕ}

section Family

variable (hV : IsPeriodicGrading B N V) (hB : B.Nondegenerate)
  (hmem : ∀ {n : ℤ} {x : g}, x ∈ V n → F n x ∈ V n)
  (hD : ∀ (n : ℤ) (x : g), x ∈ V n → ((D : ℤ) < n → F n x = x) ∧ (n < -(D : ℤ) → F n x = 0))

include hV hB hmem hD in
/-- The series of the left side of the equation. -/
theorem hasSum_loopEquation {x y : ℂ} (hx : x.re < 0) (hy : y.re < 0) (η ζ : g) :
    HasSum (fun p : ℤ × ℤ ↦ (loopExp N p.1 x * loopExp N p.2 y) •
        loopDefect F (p.1 - p.2) p.2 (gradingProj N V (p.1 - p.2) η) (gradingProj N V p.2 ζ))
      (⁅loopKernel N V F x η, loopKernel N V F (x + y) ζ⁆ +
        loopKernel N V F x ⁅loopKernel N V F y ζ, η⁆ -
        loopKernel N V F (x + y) ⁅loopKernel N V F (-y) η, ζ⁆) := by
  have hxy : (x + y).re < 0 := by simp only [add_re]; linarith
  have hny : 0 < (-y).re := by simpa using hy
  have sx := hasSum_loopKernel_of_re_neg hD hV hB hx
  have sy := hasSum_loopKernel_of_re_neg hD hV hB hy
  have sxy := hasSum_loopKernel_of_re_neg hD hV hB hxy
  have sny := hasSum_loopKernel_of_re_pos hD hV hB hny
  have app : ∀ {f : ℤ → g →L[ℂ] g} {a : g →L[ℂ] g} (w : g), HasSum f a →
      HasSum (fun n ↦ f n w) (a w) := fun w h ↦ (ContinuousLinearMap.apply ℂ g w).hasSum h
  let e₁ : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun p ↦ (p.1 - p.2, p.2), fun p ↦ (p.1 + p.2, p.2), fun p ↦ by simp, fun p ↦ by simp⟩
  let e₃ : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun p ↦ (p.1, p.1 - p.2), fun p ↦ (p.1, p.1 - p.2), fun p ↦ by simp, fun p ↦ by simp⟩
  have h1 := e₁.hasSum_iff.2 (hasSum_bilinear
    adCLM (app η sx) (app ζ sxy))
  have h2 := hasSum_bilinear (ContinuousLinearMap.id ℂ (g →L[ℂ] g)) sx
    ((LinearMap.toContinuousLinearMap (-ad ℂ g η : g →ₗ[ℂ] g)).hasSum (app ζ sy))
  have h3 := e₃.hasSum_iff.2 (hasSum_bilinear (ContinuousLinearMap.id ℂ (g →L[ℂ] g)) sxy
    ((LinearMap.toContinuousLinearMap (-ad ℂ g ζ : g →ₗ[ℂ] g)).hasSum (app η sny)))
  convert h1.add (h2.add h3) using 1
  swap
  · simp only [ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap',
      adCLM_apply,
      ad_apply, neg_apply, map_neg, neg_neg]
    rw [← lie_skew η, ← lie_skew ζ, map_neg, map_neg]
    abel
  funext p
  obtain ⟨i, j⟩ := p
  simp only [e₁, e₃, Equiv.coe_fn_mk, Function.comp_apply, ContinuousLinearMap.id_apply,
    smul_apply, LinearMap.coe_toContinuousLinearMap', adCLM_apply,
    ad_apply, neg_apply,
    Module.End.mul_apply, map_smul, smul_neg, map_neg]
  have hm := gradingProj_mem N V (i - j) η
  have hn := gradingProj_mem N V j ζ
  have h2' : gradingProj N V i ⁅η, F j (gradingProj N V j ζ)⁆ =
      ⁅gradingProj N V (i - j) η, F j (gradingProj N V j ζ)⁆ := by
    rw [← lie_skew η, map_neg, hV.gradingProj_lie hB (hmem hn), lie_skew]
  have h3' : gradingProj N V i ⁅ζ, (1 - F (i - j)) (gradingProj N V (i - j) η)⁆ =
      -⁅(1 - F (i - j)) (gradingProj N V (i - j) η), gradingProj N V j ζ⁆ := by
    have hm' : (1 - F (i - j)) (gradingProj N V (i - j) η) ∈ V (i - j) := sub_mem hm (hmem hm)
    rw [← lie_skew ζ, map_neg, hV.gradingProj_lie hB hm', sub_sub_cancel]
  rw [h2', h3', map_neg]
  simp only [smul_neg, neg_neg, loopDefect, sub_add_cancel, LinearMap.sub_apply,
    Module.End.one_apply, sub_lie, map_sub, map_add]
  rw [← loopExp_neg (i - j), loopExp_add_arg j, loopExp_add_arg i,
    show loopExp N i x = loopExp N (i - j) x * loopExp N j x by
      rw [← loopExp_add, sub_add_cancel],
    show loopExp N j y = loopExp N i y * loopExp N (-(i - j)) y by
      rw [← loopExp_add]; congr 1; ring]
  module

include hV hB hmem hD in
/-- The equation of the family gives the equation of the kernel off its poles. -/
theorem loopEquation_of_lie_map
    (h : ∀ {m n : ℤ} {x y : g}, x ∈ V m → y ∈ V n → loopDefect F m n x y = 0)
    {x y : ℂ} (hx : exp x ≠ 1) (hy : exp y ≠ 1) (hxy : exp (x + y) ≠ 1) :
    LoopEquation (loopKernel N V F) x y := by
  intro η ζ
  let R₀ := loopNumerator N V F
  let Φ : ℂ → ℂ → g := fun x y ↦ (exp y - 1) • ⁅R₀ x η, R₀ (x + y) ζ⁆ +
    (exp (x + y) - 1) • R₀ x ⁅R₀ y ζ, η⁆ +
    ((exp x - 1) * exp y) • R₀ (x + y) ⁅R₀ (-y) η, ζ⁆
  have hΦ : ∀ x y : ℂ, exp x ≠ 1 → exp y ≠ 1 → exp (x + y) ≠ 1 → Φ x y =
      ((exp x - 1) * (exp y - 1) * (exp (x + y) - 1)) •
        (⁅loopKernel N V F x η, loopKernel N V F (x + y) ζ⁆ +
          loopKernel N V F x ⁅loopKernel N V F y ζ, η⁆ -
          loopKernel N V F (x + y) ⁅loopKernel N V F (-y) η, ζ⁆) := by
    intro x y hx hy hxy
    have hny : exp (-y) ≠ 1 := by rwa [exp_neg, ne_eq, inv_eq_one]
    simp only [Φ, R₀, loopNumerator_eq_smul hx, loopNumerator_eq_smul hy,
      loopNumerator_eq_smul hxy, loopNumerator_eq_smul hny, LinearMap.smul_apply, smul_lie,
      lie_smul, map_smul, exp_neg]
    match_scalars
    all_goals field_simp [exp_ne_zero]
    all_goals ring
  have hzero : ∀ x y : ℂ, x.re < 0 → y.re < 0 → Φ x y = 0 := fun x y hx hy ↦ by
    rw [hΦ x y (exp_ne_one_of_re_neg hx) (exp_ne_one_of_re_neg hy)
      (exp_ne_one_of_re_neg (by simp only [add_re]; linarith))]
    have hs := (hasSum_loopEquation hV hB hmem hD hx hy η ζ).congr_fun
      (g := fun _ ↦ (0 : g)) fun p ↦ by
        rw [h (gradingProj_mem _ _ _ _) (gradingProj_mem _ _ _ _), smul_zero]
    rw [hs.unique hasSum_zero, smul_zero]
  have hw : ∀ {a : ℂ → ℂ} {w : ℂ → g}, Differentiable ℂ a → Differentiable ℂ w →
      Differentiable ℂ fun u ↦ R₀ (a u) (w u) := differentiable_loopNumerator_apply hD
  have hlie : ∀ {u v : ℂ → g}, Differentiable ℂ u → Differentiable ℂ v →
      Differentiable ℂ fun t ↦ ⁅u t, v t⁆ := fun hu hv ↦
    (adCLM.differentiable.comp hu).clm_apply hv
  have hd₁ : ∀ y, Differentiable ℂ fun x ↦ Φ x y := fun y ↦ by
    exact (((differentiable_const _).fun_smul (hlie (hw differentiable_id (differentiable_const η))
      (hw (differentiable_id.add_const y) (differentiable_const ζ)))).fun_add
      (((differentiable_id.add_const y).cexp.sub_const 1).fun_smul
        (hw differentiable_id (differentiable_const _)))).fun_add
      (((differentiable_exp.sub_const 1).mul_const _).fun_smul
        (hw (differentiable_id.add_const y) (differentiable_const _)))
  have hd₂ : ∀ x, Differentiable ℂ fun y ↦ Φ x y := fun x ↦ by
    exact (((differentiable_exp.sub_const 1).fun_smul (hlie (differentiable_const _)
      (hw (differentiable_id.const_add x) (differentiable_const ζ)))).fun_add
      (((differentiable_id.const_add x).cexp.sub_const 1).fun_smul
        (hw (differentiable_const x)
          (hlie (hw differentiable_id (differentiable_const ζ)) (differentiable_const η))))).fun_add
      ((differentiable_exp.const_mul _).fun_smul
        (hw (differentiable_id.const_add x)
          (hlie (hw differentiable_id.fun_neg (differentiable_const η)) (differentiable_const ζ))))
  have hall : Φ x y = 0 := eq_zero_of_eqOn_re_neg (hd₂ x)
    (fun v hv ↦ eq_zero_of_eqOn_re_neg (hd₁ v) (fun u hu ↦ hzero u v hu hv) x) y
  rw [hΦ x y hx hy hxy, smul_eq_zero] at hall
  exact hall.resolve_left (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy))
    (sub_ne_zero.mpr hxy))

include hV hB hmem hD in
/-- The equation of the kernel for negative real parts gives that of the family. -/
theorem loopDefect_eq_zero_of_loopEquation
    (h : ∀ x y : ℂ, x.re < 0 → y.re < 0 → LoopEquation (loopKernel N V F) x y)
    {m n : ℤ} {η ζ : g} (hη : η ∈ V m) (hζ : ζ ∈ V n) : loopDefect F m n η ζ = 0 := by
  by_cases hbox : 2 * (D : ℤ) < |m| ∨ 2 * (D : ℤ) < |n|
  · exact loopDefect_eq_zero hV hmem hD hη hζ hbox
  simp only [not_or, not_lt, abs_le] at hbox
  let C : ℤ → ℤ → g := fun i j ↦
    loopDefect F (i - j) j (gradingProj N V (i - j) η) (gradingProj N V j ζ)
  have hsum : ∀ x y : ℂ, x.re < 0 → y.re < 0 → ∑ i ∈ Finset.Icc (-(4 * D : ℤ)) (4 * D),
      loopExp N i x • ∑ j ∈ Finset.Icc (-(2 * D : ℤ)) (2 * D), loopExp N j y • C i j = 0 := by
    intro x y hx hy
    have hs := hasSum_loopEquation hV hB hmem hD hx hy η ζ
    rw [h x y hx hy η ζ] at hs
    refine Eq.trans ?_ ((hasSum_sum_of_ne_finset_zero
      (s := Finset.Icc (-(4 * D : ℤ)) (4 * D) ×ˢ Finset.Icc (-(2 * D : ℤ)) (2 * D))
      fun p hp ↦ ?_).unique hs)
    · simp only [Finset.sum_product, Finset.smul_sum, smul_smul, C]
    · simp only [Finset.mem_product, Finset.mem_Icc, not_and_or, not_le] at hp
      rw [loopDefect_eq_zero hV hmem hD (gradingProj_mem _ _ _ _) (gradingProj_mem _ _ _ _),
        smul_zero]
      simp only [lt_abs]
      omega
  have hi : m + n ∈ Finset.Icc (-(4 * D : ℤ)) (4 * D) := Finset.mem_Icc.mpr (by omega)
  have hj : n ∈ Finset.Icc (-(2 * D : ℤ)) (2 * D) := Finset.mem_Icc.mpr (by omega)
  have h0 : C (m + n) n = 0 := eq_zero_of_sum_loopExp hV.ne_zero
    (fun y hy ↦ eq_zero_of_sum_loopExp hV.ne_zero (fun x hx ↦ hsum x y hx hy) hi) hj
  simpa [C, hV.gradingProj_apply_self hB hη, hV.gradingProj_apply_self hB hζ] using h0

include hV hB hmem hD in
/-- The series of the unitarity of the kernel. -/
theorem hasSum_form_loopKernel {u : ℂ} (hu : u.re < 0) (η θ : g) :
    HasSum (fun n : ℤ ↦ loopExp N n u *
      (B (gradingProj N V n η) (gradingProj N V (-n) θ) -
        B (F n (gradingProj N V n η)) (gradingProj N V (-n) θ) -
        B (gradingProj N V n η) (F (-n) (gradingProj N V (-n) θ))))
      (B (loopKernel N V F u η) θ + B η (loopKernel N V F (-u) θ)) := by
  have h1 := (LinearMap.toContinuousLinearMap (B.flip θ)).hasSum
    ((ContinuousLinearMap.apply ℂ g η).hasSum (hasSum_loopKernel_of_re_neg hD hV hB hu))
  have h2 := (Equiv.neg ℤ).hasSum_iff.2 ((LinearMap.toContinuousLinearMap (B η)).hasSum
    ((ContinuousLinearMap.apply ℂ g θ).hasSum
      (hasSum_loopKernel_of_re_pos hD hV hB (show 0 < (-u).re by simpa using hu))))
  convert h2.sub h1 using 1
  case e'_3 => rfl
  swap
  · simp only [ContinuousLinearMap.apply_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.BilinForm.flip_apply, map_neg]
    ring
  funext n
  have hη := gradingProj_mem N V n η
  have hθ := gradingProj_mem N V (-n) θ
  have e1 : B (F n (gradingProj N V n η)) θ =
      B (F n (gradingProj N V n η)) (gradingProj N V (-n) θ) := by
    rw [← hV.form_gradingProj hB, hV.gradingProj_apply_self hB (hmem hη)]
  have e2 : ∀ w ∈ V (-n), B η w = B (gradingProj N V n η) w := fun w hw ↦ by
    rw [hV.form_gradingProj hB, hV.gradingProj_apply_self hB hw]
  simp only [Function.comp_apply, Equiv.neg_apply, ContinuousLinearMap.apply_apply,
    LinearMap.coe_toContinuousLinearMap', map_smul, smul_eq_mul,
    LinearMap.BilinForm.flip_apply, Module.End.mul_apply, e1,
    LinearMap.sub_apply, Module.End.one_apply]
  rw [e2 _ (sub_mem hθ (hmem hθ)), map_sub, ← loopExp_neg, neg_neg]
  ring

include hV hB hmem hD in
/-- The equation of the form gives the unitarity of the kernel. -/
theorem form_loopKernel_of_form_map
    (h : ∀ {n : ℤ} {x y : g}, x ∈ V n → y ∈ V (-n) → B (F n x) y + B x (F (-n) y) = B x y)
    {u : ℂ} (hu : exp u ≠ 1) (η θ : g) :
    B (loopKernel N V F u η) θ + B η (loopKernel N V F (-u) θ) = 0 := by
  let Ψ : ℂ → ℂ := fun u ↦ (exp (-u) - 1) * B (loopNumerator N V F u η) θ +
    (exp u - 1) * B η (loopNumerator N V F (-u) θ)
  have hΨ : ∀ u : ℂ, exp u ≠ 1 → Ψ u = (exp u - 1) * (exp (-u) - 1) *
      (B (loopKernel N V F u η) θ + B η (loopKernel N V F (-u) θ)) := fun u hu ↦ by
    have hnu : exp (-u) ≠ 1 := by rwa [exp_neg, ne_eq, inv_eq_one]
    simp only [Ψ, loopNumerator_eq_smul hu, loopNumerator_eq_smul hnu, LinearMap.smul_apply,
      map_smul, smul_eq_mul]
    ring
  have hd : Differentiable ℂ Ψ :=
    ((differentiable_id.fun_neg.cexp.sub_const 1).fun_mul
      ((LinearMap.toContinuousLinearMap (B.flip θ)).differentiable.comp
        (differentiable_loopNumerator_apply hD differentiable_id (differentiable_const η)))).fun_add
      ((differentiable_exp.sub_const 1).fun_mul
        ((LinearMap.toContinuousLinearMap (B η)).differentiable.comp
          (differentiable_loopNumerator_apply hD differentiable_id.fun_neg
            (differentiable_const θ))))
  have hzero : ∀ v : ℂ, v.re < 0 → Ψ v = 0 := fun v hv ↦ by
    have h1 : exp v ≠ 1 := exp_ne_one_of_re_neg hv
    have hs := (hasSum_form_loopKernel hV hB hmem hD hv η θ).congr_fun
      (g := fun _ ↦ (0 : ℂ)) fun n ↦ by
        rw [← h (gradingProj_mem N V n η) (gradingProj_mem N V (-n) θ)]
        ring
    rw [hΨ v h1, hs.unique hasSum_zero, mul_zero]
  have h0 := eq_zero_of_eqOn_re_neg hd hzero u
  rw [hΨ u hu] at h0
  refine (mul_eq_zero.1 h0).resolve_left (mul_ne_zero (sub_ne_zero.mpr hu) (sub_ne_zero.mpr ?_))
  rwa [exp_neg, ne_eq, inv_eq_one]

include hV hB hmem hD in
/-- The unitarity of the kernel for negative real part gives the equation of the form. -/
theorem form_map_of_form_loopKernel
    (h : ∀ u : ℂ, u.re < 0 → ∀ η θ, B (loopKernel N V F u η) θ + B η (loopKernel N V F (-u) θ) = 0)
    {n : ℤ} {x y : g} (hx : x ∈ V n) (hy : y ∈ V (-n)) :
    B (F n x) y + B x (F (-n) y) = B x y := by
  by_cases hn : n ∈ Finset.Icc (-(D : ℤ)) D
  · let c : ℤ → ℂ := fun k ↦ B (gradingProj N V k x) (gradingProj N V (-k) y) -
      B (F k (gradingProj N V k x)) (gradingProj N V (-k) y) -
      B (gradingProj N V k x) (F (-k) (gradingProj N V (-k) y))
    have h0 : c n = 0 := eq_zero_of_sum_loopExp hV.ne_zero (fun u hu ↦ ?_) hn
    · simp only [c, hV.gradingProj_apply_self hB hx, hV.gradingProj_apply_self hB hy] at h0
      linear_combination -h0
    have hs := hasSum_form_loopKernel hV hB hmem hD hu x y
    rw [h u hu x y] at hs
    refine Eq.trans ?_ ((hasSum_sum_of_ne_finset_zero (s := Finset.Icc (-(D : ℤ)) D)
      fun k hk ↦ ?_).unique hs)
    · exact Finset.sum_congr rfl fun k _ ↦ smul_eq_mul ..
    have hxk := gradingProj_mem N V k x
    have hyk := gradingProj_mem N V (-k) y
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    rcases hk with hk | hk
    · rw [(hD k _ hxk).2 hk, (hD (-k) _ hyk).1 (by omega)]
      simp
    · rw [(hD k _ hxk).1 hk, (hD (-k) _ hyk).2 (by omega)]
      simp
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
  rcases hn with hk | hk
  · rw [(hD n x hx).2 hk, (hD (-n) y hy).1 (by omega)]
    simp
  · rw [(hD n x hx).1 hk, (hD (-n) y hy).2 (by omega)]
    simp

end Family

/-- The kernel of a family with the loop equations satisfies the equation off its poles. -/
theorem IsLoopCayley.loopEquation (hF : IsLoopCayley B N V F) (hB : B.Nondegenerate) {x y : ℂ}
    (hx : exp x ≠ 1) (hy : exp y ≠ 1) (hxy : exp (x + y) ≠ 1) :
    LoopEquation (loopKernel N V F) x y := by
  obtain ⟨D, hD⟩ := hF.eventually
  exact loopEquation_of_lie_map hF.grading hB hF.map_mem hD
    (fun hu hv ↦ sub_eq_zero.2 (hF.lie_map hu hv)) hx hy hxy

/-- The kernel of a family with the loop equations is unitary. -/
theorem IsLoopCayley.form_loopKernel (hF : IsLoopCayley B N V F) (hB : B.Nondegenerate) {u : ℂ}
    (hu : exp u ≠ 1) (η θ : g) :
    B (loopKernel N V F u η) θ + B η (loopKernel N V F (-u) θ) = 0 := by
  obtain ⟨D, hD⟩ := hF.eventually
  exact form_loopKernel_of_form_map hF.grading hB hF.map_mem hD hF.form_map hu η θ

/-- A family whose kernel is unitary and satisfies the equation for negative real parts satisfies
the loop equations. -/
theorem isLoopCayley_of_loopKernel (hV : IsPeriodicGrading B N V) (hB : B.Nondegenerate)
    (hmem : ∀ {n : ℤ} {x : g}, x ∈ V n → F n x ∈ V n)
    (hev : ∃ D : ℕ, ∀ (n : ℤ) (x : g), x ∈ V n →
      ((D : ℤ) < n → F n x = x) ∧ (n < -(D : ℤ) → F n x = 0))
    (heq : ∀ x y : ℂ, x.re < 0 → y.re < 0 → LoopEquation (loopKernel N V F) x y)
    (hunit : ∀ u : ℂ, u.re < 0 →
      ∀ η θ, B (loopKernel N V F u η) θ + B η (loopKernel N V F (-u) θ) = 0) :
    IsLoopCayley B N V F := by
  obtain ⟨D, hD⟩ := hev
  exact ⟨hV, hmem, fun hx hy ↦
    sub_eq_zero.1 (loopDefect_eq_zero_of_loopEquation hV hB hmem hD heq hx hy),
    form_map_of_form_loopKernel hV hB hmem hD hunit, D, hD⟩

end LieAlgebra.BelavinDrinfeld

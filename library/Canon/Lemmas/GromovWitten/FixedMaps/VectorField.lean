/-
Holomorphic vector fields on Riemann surfaces and their Lie derivatives.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Forms

/-!
# Holomorphic vector fields

A vector field on a Riemann surface is given by its coefficients in the charts, as a differential is
in `RiemannSurface.holomorphicOneForms`.  A tensor of degree `k` has coefficients that are
multiplied by the `k`-th power of the derivative of a change of charts: functions have the degree
`0`, differentials `1`, quadratic differentials `2` and vector fields `-1`.  A vector field moves
tensors by its Lie derivative.

## Main definitions

* `RiemannSurface.vectorFields X`: the holomorphic vector fields.
* `RiemannSurface.lieDerivative k v`: the Lie derivative of tensors of degree `k` along `v`.

## Main results

* `RiemannSurface.lieDerivative_transition`: it is a tensor of the same degree.
-/

open Filter Set StableMappingClass.Moduli
open scoped Topology

noncomputable section

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

variable (X) in
/-- The **holomorphic vector fields** on `X`: families of coefficients `v_e`, one for each chart `e`
of the atlas, holomorphic on the target of the chart and `0` off it, with
`v_e(w(z)) = v_{e'}(z) w'(z)` for the transition `w = e ∘ e'⁻¹`. -/
def vectorFields : Submodule ℂ (atlas ℂ X → ℂ → ℂ) where
  carrier := {v | ∀ e e' : atlas ℂ X, DifferentiableOn ℂ (v e) e.1.target ∧
    EqOn (v e) 0 e.1.targetᶜ ∧ ∀ z ∈ (e'.1.symm.trans e.1).source,
      v e ((e'.1.symm.trans e.1) z) = v e' z * deriv (e'.1.symm.trans e.1) z}
  zero_mem' e e' := ⟨differentiableOn_const 0, fun _ _ => rfl, fun z _ => by
    simp only [Pi.zero_apply, zero_mul]⟩
  add_mem' {a b} ha hb e e' := by
    refine ⟨(ha e e').1.add (hb e e').1, fun z hz => ?_, fun z hz => ?_⟩
    · simp only [Pi.add_apply, (ha e e').2.1 hz, (hb e e').2.1 hz, Pi.zero_apply, add_zero]
    · simp only [Pi.add_apply, (ha e e').2.2 z hz, (hb e e').2.2 z hz]
      ring
  smul_mem' c a ha e e' := by
    refine ⟨(ha e e').1.const_smul c, fun z hz => ?_, fun z hz => ?_⟩
    · simp only [Pi.smul_apply, (ha e e').2.1 hz, Pi.zero_apply, smul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, (ha e e').2.2 z hz]
      ring

/-- The **Lie derivative** along the vector field `v` of the tensor `t` of degree `k`: the
coefficients are `v t' + k v' t`. -/
def lieDerivative (k : ℤ) (v t : atlas ℂ X → ℂ → ℂ) : atlas ℂ X → ℂ → ℂ :=
  fun e z => v e z * deriv (t e) z + k * deriv (v e) z * t e z

/-- The Lie derivative of a tensor is a tensor of the same degree. -/
theorem lieDerivative_transition [RiemannSurface X] {k : ℤ} {v t : atlas ℂ X → ℂ → ℂ}
    (hv : v ∈ vectorFields X) {e e' : atlas ℂ X} {z : ℂ} (hz : z ∈ (e'.1.symm.trans e.1).source)
    (ht : DifferentiableAt ℂ (t e) ((e'.1.symm.trans e.1) z))
    (htr : ∀ᶠ w in 𝓝 z, t e' w = t e ((e'.1.symm.trans e.1) w) *
      deriv (e'.1.symm.trans e.1) w ^ k) :
    lieDerivative k v t e' z =
      lieDerivative k v t e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z ^ k := by
  set T := e'.1.symm.trans e.1
  have hT : ∀ᶠ w in 𝓝 z, w ∈ T.source := T.open_source.mem_nhds hz
  have hTd := (differentiableOn_transition e e').analyticAt (T.open_source.mem_nhds hz)
  have h0 : deriv T z ≠ 0 := deriv_transition_ne_zero e e' hz
  have hz' : z ∈ e'.1.target := hz.1
  have hTz : T z ∈ e.1.target := T.map_source hz |>.1
  have hve : DifferentiableAt ℂ (v e) (T z) :=
    (hv e e').1.differentiableAt (e.1.open_target.mem_nhds hTz)
  have hve' : DifferentiableAt ℂ (v e') z :=
    (hv e' e).1.differentiableAt (e'.1.open_target.mem_nhds hz')
  have h1 := (hv e e').2.2 z hz
  have h2 : deriv (v e) (T z) * deriv T z = deriv (v e') z * deriv T z +
      v e' z * deriv (deriv T) z := by
    rw [← deriv_comp z hve hTd.differentiableAt, ← deriv_fun_mul hve' hTd.deriv.differentiableAt]
    exact Filter.EventuallyEq.deriv_eq (hT.mono fun w hw => (hv e e').2.2 w hw)
  have h3 : deriv (t e') z = deriv (t e) (T z) * deriv T z * deriv T z ^ k +
      t e (T z) * (k * deriv T z ^ (k - 1) * deriv (deriv T) z) := by
    have h4 := ((ht.hasDerivAt.comp z hTd.differentiableAt.hasDerivAt).mul
      ((hasDerivAt_zpow k _ (Or.inl h0)).comp z hTd.deriv.differentiableAt.hasDerivAt)).deriv
    exact (Filter.EventuallyEq.deriv_eq htr).trans h4
  have h5 : deriv (v e') z = deriv (v e) (T z) - v e' z * deriv (deriv T) z / deriv T z := by
    field_simp
    linear_combination -h2
  have h6 := htr.self_of_nhds
  simp only [lieDerivative]
  rw [h3, h6, h1, h5, zpow_sub_one₀ h0]
  field_simp
  ring

end RiemannSurface

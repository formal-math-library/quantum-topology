/-
Holomorphic vector fields on the sphere.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.EntirePair
import Canon.Lemmas.GromovWitten.FixedMaps.VectorField
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# Holomorphic vector fields on the sphere

They are the fields `(a + b z + c z²) ∂/∂z`.  A torus that turns the sphere by the field `u z ∂/∂z`
acts on them with the weights `u`, `0` and `-u`.

## Main definitions

* `GromovWitten.FixedMaps.sphereField`: the field `(a + b z + c z²) ∂/∂z`.

## Main results

* `GromovWitten.FixedMaps.exists_eq_sphereField`: there are no others.
* `GromovWitten.FixedMaps.lieDerivative_sphereField`: the action of the torus.
-/

open Filter Set Canon.Models.RiemannSphereOnePoint OnePoint
open scoped Topology Manifold

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

open Classical in
/-- The **vector field `(a + b z + c z²) ∂/∂z`** on the sphere.  In the coordinate `w = 1 / z` it is
`-(c + b w + a w²) ∂/∂w`. -/
def sphereField (a b c : ℂ) : atlas ℂ (OnePoint ℂ) → ℂ → ℂ := fun e z =>
  if e.1 = chartZero then a + b * z + c * z ^ 2 else -(c + b * z + a * z ^ 2)

variable {a b c : ℂ}

/-- The sphere has two coordinates. -/
theorem chartInfty_ne_chartZero : chartInfty ≠ chartZero := fun h => by
  have h1 : (∞ : OnePoint ℂ) ∈ chartZero.source := by
    rw [← h, chartInfty_source]
    exact ⟨0, by simp⟩
  rw [chartZero_source] at h1
  exact infty_notMem_range_coe h1

/-- The field in the coordinate `z`. -/
theorem sphereField_zero (h : chartZero ∈ atlas ℂ (OnePoint ℂ)) (z : ℂ) :
    sphereField a b c ⟨chartZero, h⟩ z = a + b * z + c * z ^ 2 :=
  if_pos rfl

/-- The field in the coordinate `1 / z`. -/
theorem sphereField_infty (h : chartInfty ∈ atlas ℂ (OnePoint ℂ)) (z : ℂ) :
    sphereField a b c ⟨chartInfty, h⟩ z = -(c + b * z + a * z ^ 2) :=
  if_neg chartInfty_ne_chartZero

/-- The change of the coordinates of the sphere. -/
theorem sphere_transition {e e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e = chartZero ∧ e' = chartInfty ∨ e = chartInfty ∧ e' = chartZero) {z : ℂ}
    (hz : z ∈ (e'.symm.trans e).source) :
    z ≠ 0 ∧ (e'.symm.trans e) z = z⁻¹ ∧ deriv (e'.symm.trans e) z = -(z ^ 2)⁻¹ := by
  have h1 : ∀ w ∈ (e'.symm.trans e).source, w ≠ 0 ∧ (e'.symm.trans e) w = w⁻¹ := by
    intro w hw
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact chartZero_sphereInv (by simpa [chartZero_source, chartInfty_symm_apply] using hw.2)
    · exact chartZero_sphereInv (by simpa [chartInfty_source] using hw.2)
  refine ⟨(h1 z hz).1, (h1 z hz).2, ?_⟩
  have h2 : (e'.symm.trans e) =ᶠ[𝓝 z] fun w => w⁻¹ := by
    filter_upwards [(e'.symm.trans e).open_source.mem_nhds hz] with w hw
    exact (h1 w hw).2
  rw [h2.deriv_eq, deriv_inv]

/-- The fields are holomorphic. -/
theorem sphereField_mem : sphereField a b c ∈ RiemannSurface.vectorFields (OnePoint ℂ) := by
  have hself {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ} {z : ℂ} (hz : z ∈ (e.symm.trans e).source) :
      (e.symm.trans e) z = z ∧ deriv (e.symm.trans e) z = 1 := by
    have h1 : (e.symm.trans e) =ᶠ[𝓝 z] id := by
      filter_upwards [(e.symm.trans e).open_source.mem_nhds hz] with w hw
      exact e.right_inv hw.1
    exact ⟨h1.self_of_nhds, h1.deriv_eq.trans (deriv_id z)⟩
  have hcases {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ} (he : e ∈ atlas ℂ (OnePoint ℂ)) :
      e = chartZero ∨ e = chartInfty := he
  rintro ⟨e, he⟩ ⟨e', he'⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases hcases he with rfl | rfl
    · exact (show Differentiable ℂ fun z => a + b * z + c * z ^ 2 by
        fun_prop).differentiableOn.congr fun z _ => sphereField_zero he z
    · exact (show Differentiable ℂ fun z => -(c + b * z + a * z ^ 2) by
        fun_prop).differentiableOn.congr fun z _ => sphereField_infty he z
  · rcases hcases he with rfl | rfl
    · simp [chartZero_target]
    · simp [chartInfty_target]
  · rcases hcases he with rfl | rfl <;> rcases hcases he' with rfl | rfl <;> intro z hz
    · rw [(hself hz).1, (hself hz).2, mul_one]
    · obtain ⟨h0, h1, h2⟩ := sphere_transition (Or.inl ⟨rfl, rfl⟩) hz
      rw [h1, h2, sphereField_zero, sphereField_infty]
      field_simp
      ring
    · obtain ⟨h0, h1, h2⟩ := sphere_transition (Or.inr ⟨rfl, rfl⟩) hz
      rw [h1, h2, sphereField_zero, sphereField_infty]
      field_simp
      ring
    · rw [(hself hz).1, (hself hz).2, mul_one]

/-- **The holomorphic vector fields on the sphere.** -/
theorem exists_eq_sphereField {v : atlas ℂ (OnePoint ℂ) → ℂ → ℂ}
    (hv : v ∈ RiemannSurface.vectorFields (OnePoint ℂ)) : ∃ a b c, v = sphereField a b c := by
  have hz : chartZero ∈ atlas ℂ (OnePoint ℂ) := Or.inl rfl
  have hi : chartInfty ∈ atlas ℂ (OnePoint ℂ) := Or.inr rfl
  have hd (e : atlas ℂ (OnePoint ℂ)) (he : e.1.target = univ) : Differentiable ℂ (v e) :=
    differentiableOn_univ.1 (he ▸ (hv e e).1)
  have h1 (z : ℂ) (h0 : z ≠ 0) : v ⟨chartZero, hz⟩ z = z ^ (2 : ℤ) * -v ⟨chartInfty, hi⟩ z⁻¹ := by
    have hs : z ∈ (chartZero.symm.trans chartInfty).source := by
      simp [chartZero_target, chartInfty_source, chartZero_symm_apply, sphereInv_coe_of_ne h0]
    obtain ⟨-, h2, h3⟩ := sphere_transition (Or.inr ⟨rfl, rfl⟩) hs
    have h4 := (hv ⟨chartInfty, hi⟩ ⟨chartZero, hz⟩).2.2 z hs
    simp only [h2, h3] at h4
    rw [h4]
    field_simp
  obtain ⟨p, hp, hc⟩ := exists_polynomial_of_entire_pair (hd _ chartZero_target)
    (hd _ chartInfty_target).neg h1
  have hp3 : p.natDegree < 3 := Nat.lt_succ_of_le
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => hc k (by exact_mod_cast hk))
  have h5 (z : ℂ) : v ⟨chartZero, hz⟩ z = p.coeff 0 + p.coeff 1 * z + p.coeff 2 * z ^ 2 := by
    rw [hp, Polynomial.eval_eq_sum_range' hp3]
    simp [Finset.sum_range_succ]
  have h6 : v ⟨chartInfty, hi⟩ = fun w =>
      -(p.coeff 2 + p.coeff 1 * w + p.coeff 0 * w ^ 2) := by
    refine (hd _ chartInfty_target).continuous.ext_on (dense_compl_singleton (0 : ℂ))
      (by fun_prop) fun w (hw : w ≠ 0) => ?_
    have h7 := h1 w⁻¹ (inv_ne_zero hw)
    rw [inv_inv, h5] at h7
    field_simp at h7
    linear_combination h7
  refine ⟨p.coeff 0, p.coeff 1, p.coeff 2, funext fun ⟨e, he⟩ => ?_⟩
  rcases show e = chartZero ∨ e = chartInfty from he with rfl | rfl
  · exact funext fun z => (h5 z).trans (sphereField_zero he z).symm
  · exact h6.trans (funext fun w => (sphereField_infty he w).symm)

/-- The torus acts on the vector fields on the sphere. -/
theorem lieDerivative_sphereField (u : ℂ) : RiemannSurface.lieDerivative (-1) (sphereField 0 u 0)
    (sphereField a b c) = sphereField (-u * a) 0 (u * c) := by
  have hd (p q r z : ℂ) : HasDerivAt (fun z => p + q * z + r * z ^ 2) (q + r * (2 * z)) z := by
    simpa using (((hasDerivAt_id z).const_mul q).const_add p).fun_add
      ((hasDerivAt_pow 2 z).const_mul r)
  funext ⟨e, he⟩ z
  rcases show e = chartZero ∨ e = chartInfty from he with rfl | rfl
  · rw [RiemannSurface.lieDerivative, funext (sphereField_zero (a := 0) (b := u) (c := 0) he),
      funext (sphereField_zero (a := a) (b := b) (c := c) he), (hd ..).deriv, (hd ..).deriv,
      sphereField_zero]
    push_cast
    ring
  · rw [RiemannSurface.lieDerivative, funext (sphereField_infty (a := 0) (b := u) (c := 0) he),
      funext (sphereField_infty (a := a) (b := b) (c := c) he), (hd ..).fun_neg.deriv,
      (hd ..).fun_neg.deriv, sphereField_infty]
    push_cast
    ring

/-- The vector fields on the sphere have three coefficients. -/
theorem sphereField_injective {a b c a' b' c' : ℂ} (h : sphereField a b c = sphereField a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h1 (z : ℂ) : a + b * z + c * z ^ 2 = a' + b' * z + c' * z ^ 2 := by
    have := congrFun (congrFun h ⟨chartZero, chartZero_mem_atlas⟩) z
    rwa [sphereField_zero, sphereField_zero] at this
  have h2 := h1 0
  have h3 := h1 1
  have h4 := h1 (-1)
  norm_num at h2 h3 h4
  subst h2
  refine ⟨rfl, ?_, ?_⟩
  · linear_combination h3 / 2 - h4 / 2
  · linear_combination h3 / 2 + h4 / 2

/-- Multiples of the vector fields on the sphere. -/
theorem smul_sphereField (r a b c : ℂ) :
    r • sphereField a b c = sphereField (r * a) (r * b) (r * c) := by
  funext ⟨e, he⟩ z
  rcases show e = chartZero ∨ e = chartInfty from he with rfl | rfl
  · simp only [Pi.smul_apply, smul_eq_mul, sphereField_zero]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul, sphereField_infty]
    ring

end GromovWitten.FixedMaps

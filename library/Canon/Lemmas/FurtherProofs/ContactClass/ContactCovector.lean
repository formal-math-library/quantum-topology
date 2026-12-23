/-
The contact field of a function, applied to another function.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.ContactField
import Canon.Lemmas.FurtherProofs.ContactClass.TurningForm

/-!
# Covectors on contact fields

The derivative of a function along the contact field of another one, written with the contact form,
its exterior derivative and the contact volume on a frame.

## Main results

* `ContactClass.IsContactField.re_dC_mul_contactVolume`: the derivative of the real part of a
  complex function along the contact field of its imaginary part.
* `ContactClass.eq_zero_of_isContactForm`: a contact form and its exterior derivative do not vanish
  on a common vector.
-/

open Set Filter Module GaugeAnalysis.ContactExistence Manifold3
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace ContactClass

/-- A covector on the contact vector of a number and a covector, in terms of three vectors. -/
theorem contact_covector_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {a g l : E →ₗ[ℝ] ℝ}
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : ∀ u, B u u = 0) {s : Fin 3 → E} {e : E}
    (hs : e ∈ Submodule.span ℝ (range s)) {c m : ℝ} (hc : a e = c)
    (hm : ∀ v, B e v + l v = m * a v) :
    g e * (a (s 0) * B (s 1) (s 2) - a (s 1) * B (s 0) (s 2) + a (s 2) * B (s 0) (s 1)) =
      c * (g (s 0) * B (s 1) (s 2) - g (s 1) * B (s 0) (s 2) + g (s 2) * B (s 0) (s 1)) -
      (a (s 0) * (g (s 1) * l (s 2) - g (s 2) * l (s 1)) -
        a (s 1) * (g (s 0) * l (s 2) - g (s 2) * l (s 0)) +
        a (s 2) * (g (s 0) * l (s 1) - g (s 1) * l (s 0))) := by
  have hanti : ∀ u v, B u v = -B v u := fun u v => by
    have h := hB (u + v)
    simp only [map_add, LinearMap.add_apply, hB] at h
    linarith
  obtain ⟨k, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hs
  have h0 := hm (s 0)
  have h1 := hm (s 1)
  have h2 := hm (s 2)
  simp only [Fin.sum_univ_three, map_add, map_smul, smul_eq_mul, LinearMap.add_apply,
    LinearMap.smul_apply, hB, hanti (s 1) (s 0), hanti (s 2) (s 0), hanti (s 2) (s 1)] at *
  rw [← hc]
  have e0 : l (s 0) = m * a (s 0) + k 1 * B (s 0) (s 1) + k 2 * B (s 0) (s 2) := by linarith
  have e1 : l (s 1) = m * a (s 1) - k 0 * B (s 0) (s 1) + k 2 * B (s 1) (s 2) := by linarith
  have e2 : l (s 2) = m * a (s 2) - k 0 * B (s 0) (s 2) - k 1 * B (s 1) (s 2) := by linarith
  rw [e0, e1, e2]
  ring

/-- The real part of a complex covector on the contact vector of its imaginary part. -/
theorem contact_covector_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E [⋀^Fin 1]→L[ℝ] ℝ} {D : E [⋀^Fin 2]→L[ℝ] ℝ} {f : E →L[ℝ] ℂ} {s : Fin 3 → E} {e : E}
    (hs : e ∈ Submodule.span ℝ (range s)) {c m : ℝ} (hc : a ![e] = c)
    (hm : ∀ v, D ![e, v] + (f v).im = m * a ![v]) :
    (f e).re * (a ![s 0] * D ![s 1, s 2] - a ![s 1] * D ![s 0, s 2] + a ![s 2] * D ![s 0, s 1]) =
      c * ((f (s 0)).re * D ![s 1, s 2] - (f (s 1)).re * D ![s 0, s 2] +
        (f (s 2)).re * D ![s 0, s 1]) -
      (a ![s 0] * (conj (f (s 1)) * f (s 2)).im - a ![s 1] * (conj (f (s 0)) * f (s 2)).im +
        a ![s 2] * (conj (f (s 0)) * f (s 1)).im) := by
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := (ContinuousLinearMap.coeLM ℝ).comp
    ((GrayTrick.toLinear (E := E)).toLinearEquiv.toLinearMap.comp D.curryLeft.toLinearMap)
  have hB : ∀ u v, D ![u, v] = B u v := fun u v => (GrayTrick.toLinear_apply (D.curryLeft u) v).symm
  have ha : ∀ u, a ![u] = (GrayTrick.toLinear a).toLinearMap u := fun u =>
    (GrayTrick.toLinear_apply a u).symm
  simp only [hB, ha] at hc hm ⊢
  have := contact_covector_apply (g := Complex.reLm.comp f.toLinearMap)
    (l := Complex.imLm.comp f.toLinearMap)
    (fun u => (hB u u).symm.trans (D.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by simp))) hs hc hm
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Complex.reLm_coe,
    Complex.imLm_coe] at this
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, this, ContinuousLinearMap.coe_coe]
  ring

/-- A one-form and a two-form with non-zero product do not vanish on a common vector. -/
theorem eq_zero_of_contact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : E [⋀^Fin 1]→L[ℝ] ℝ} {D : E [⋀^Fin 2]→L[ℝ] ℝ} {s : Fin 3 → E} {v : E}
    (hs : v ∈ Submodule.span ℝ (range s))
    (hV : a ![s 0] * D ![s 1, s 2] - a ![s 1] * D ![s 0, s 2] + a ![s 2] * D ![s 0, s 1] ≠ 0)
    (h0 : a ![v] = 0) (h1 : ∀ w, D ![v, w] = 0) : v = 0 := by
  let f : E →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ v)
  have hf : ∀ w, f w = (inner ℝ v w : ℝ) := fun w => rfl
  have key := contact_covector_form (f := f) (m := 0) hs h0 fun w => by
    rw [h1, hf, Complex.ofReal_im, zero_mul, add_zero]
  simp only [hf, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im, zero_mul, mul_zero,
    sub_self, add_zero, Complex.ofReal_re] at key
  exact inner_self_eq_zero.1 ((mul_eq_zero.1 key).resolve_right hV)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {m : M → ℝ} {e : (x : M) → TangentSpace (𝓡 3) x}

/-- The derivative of the real part of a complex function along the contact field of its imaginary
part, on a frame. -/
theorem IsContactField.re_dC_mul_contactVolume {F : M → ℂ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F)
    (he : IsContactField α (fun y => (F y).im) m e) {x : M}
    (b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x)) :
    (dC F x (e x)).re * contactVolume α x (frame b) =
      (F x).im * ((dC F x (frame b 0)).re * Manifold.extDeriv (𝓡 3) α x ![frame b 1, frame b 2] -
        (dC F x (frame b 1)).re * Manifold.extDeriv (𝓡 3) α x ![frame b 0, frame b 2] +
        (dC F x (frame b 2)).re * Manifold.extDeriv (𝓡 3) α x ![frame b 0, frame b 1]) -
      (α x ![frame b 0] * (conj (dC F x (frame b 1)) * dC F x (frame b 2)).im -
        α x ![frame b 1] * (conj (dC F x (frame b 0)) * dC F x (frame b 2)).im +
        α x ![frame b 2] * (conj (dC F x (frame b 0)) * dC F x (frame b 1)).im) := by
  rw [show frame b = ![frame b 0, frame b 1, frame b 2] by funext i; fin_cases i <;> rfl,
    contactVolume, Manifold.wedgeOne_apply_two]
  refine contact_covector_form (E := Space3) (f := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F x) (s := frame b)
    (m := m x) ?_ (he.apply_eq x) fun v => ?_
  · have hr : range (frame b) = range b :=
      (finCongr finrank_euclideanSpace_fin.symm).surjective.range_comp b
    have ht : Submodule.span ℝ (range (frame b)) = ⊤ := by rw [hr, b.span_eq]
    exact ht.ge Submodule.mem_top
  · refine Eq.trans (congrArg (Manifold.extDeriv (𝓡 3) α x ![e x, v] + ·) ?_) (he.extDeriv_add x v)
    exact (differential_im_apply hF x v).symm.trans
      (Manifold.differential_apply ((contMDiff_im hF).mdifferentiable (by simp) x) v)

/-- A contact form and its exterior derivative do not vanish on a common vector. -/
theorem eq_zero_of_isContactForm (hα : IsContactForm o α) {x : M} {v : TangentSpace (𝓡 3) x}
    (h0 : α x ![v] = 0) (h1 : ∀ w, Manifold.extDeriv (𝓡 3) α x ![v, w] = 0) : v = 0 := by
  obtain ⟨b, hb⟩ := exists_positive_basis o x
  have hV : 0 < contactVolume α x (frame b) := (isContactForm_iff.1 hα).2 x b hb
  rw [show frame b = ![frame b 0, frame b 1, frame b 2] by funext i; fin_cases i <;> rfl,
    contactVolume, Manifold.wedgeOne_apply_two] at hV
  have hr : range (frame b) = range b :=
    (finCongr finrank_euclideanSpace_fin.symm).surjective.range_comp b
  have ht : Submodule.span ℝ (range (frame b)) = ⊤ := by rw [hr, b.span_eq]
  exact eq_zero_of_contact (E := Space3) (s := frame b) (ht.ge Submodule.mem_top) hV.ne' h0 h1

end ContactClass

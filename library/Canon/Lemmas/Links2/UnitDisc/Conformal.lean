import Canon.Algebra.Vertex.Conformal.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Conformal

/-!
# Conformal maps between regions of the plane

A conformal transformation is an injective holomorphic function on an open set. Its derivative
vanishes nowhere, and its inverse is holomorphic on its image, which is open.
-/

open Set

namespace Published2.UnitDisc

variable {U : Set ℂ} {f : ℂ → ℂ}

/-- A conformal transformation of an open set is an injective holomorphic function on it. -/
theorem isConformalTransformation_iff :
    IsConformalTransformation U f ↔ IsOpen U ∧ DifferentiableOn ℂ f U ∧ InjOn f U := by
  refine ⟨fun h => ⟨h.1, fun z hz => (h.2.2 z hz).2.differentiableWithinAt, h.2.1⟩,
    fun ⟨hU, hf, hinj⟩ => ⟨hU, hinj, fun z hz => ?_⟩⟩
  have hd := hf.differentiableAt (hU.mem_nhds hz)
  exact ⟨hd.conformalAt (StableMappingClass.Moduli.deriv_ne_zero_of_injOn hU hf hinj hz), hd⟩

/-- The derivative of a conformal transformation does not vanish. -/
theorem deriv_ne_zero (h : IsConformalTransformation U f) {z : ℂ} (hz : z ∈ U) : deriv f z ≠ 0 := by
  obtain ⟨hU, hf, hinj⟩ := isConformalTransformation_iff.1 h
  exact StableMappingClass.Moduli.deriv_ne_zero_of_injOn hU hf hinj hz

/-- The image of a conformal transformation is open and the inverse function is holomorphic on it.
-/
theorem exists_inverse (h : IsConformalTransformation U f) :
    IsOpen (f '' U) ∧ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (f '' U) ∧ LeftInvOn g f U ∧
      ∀ z ∈ U, HasDerivAt g (deriv f z)⁻¹ (f z) := by
  obtain ⟨hU, hf, hinj⟩ := isConformalTransformation_iff.1 h
  have key : ∀ z ∈ U, HasStrictDerivAt f (deriv f z) z ∧ deriv f z ≠ 0 := fun z hz =>
    ⟨(hf.analyticAt (hU.mem_nhds hz)).hasStrictDerivAt, deriv_ne_zero h hz⟩
  have hg : ∀ z ∈ U, HasDerivAt (Function.invFunOn f U) (deriv f z)⁻¹ (f z) := fun z hz =>
    (HasStrictDerivAt.to_local_left_inverse (key z hz).1 (key z hz).2 (Filter.eventually_of_mem (hU.mem_nhds hz)
      fun w hw => hinj.leftInvOn_invFunOn hw)).hasDerivAt
  refine ⟨isOpen_iff_mem_nhds.2 ?_, Function.invFunOn f U, ?_, hinj.leftInvOn_invFunOn, hg⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [← HasStrictDerivAt.map_nhds_eq (key z hz).1 (key z hz).2]
    exact Filter.image_mem_map (hU.mem_nhds hz)
  · rintro _ ⟨z, hz, rfl⟩
    exact (hg z hz).differentiableAt.differentiableWithinAt

end Published2.UnitDisc

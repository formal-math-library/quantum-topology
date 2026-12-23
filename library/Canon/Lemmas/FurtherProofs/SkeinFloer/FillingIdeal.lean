/-
Functionals on a module over the boundary torus which descend to a filling.
-/
import Canon.Lemmas.Skein.LensSpace

/-!
# Functionals killing the relations of a filling

Let the skein algebra of the torus act on a module `V`, and let a solid torus be glued to the
boundary by a matrix `(a p; b q)` of determinant minus one.  A skein of the torus dies in the solid
torus when its image under the gluing lies in the left ideal of Frohman and Gelca.  The gluing
reverses products, so these skeins form a right ideal with two generators, and a linear map on `V`
vanishes on the whole ideal applied to `V` as soon as it vanishes on the two generators applied to
`V`.

## Main results

* `FurtherProofs.SkeinFloer.apply_eq_zero_of_solidTorusClass_eq_zero`: this statement.
-/

noncomputable section

open Skein QuantumTorus

namespace FurtherProofs.SkeinFloer

variable {R : Type*} [CommRing R] {A : Rˣ} {V W : Type*} [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] (ρ : symmetricSubalgebra A detForm →ₐ[R] Module.End R V)
  (φ : V →ₗ[R] W) {a b p q : ℤ}

/-- The gluing by the inverse matrix is a left inverse of the gluing by a matrix of determinant
minus one. -/
theorem torusGluing_torusGluing (hdet : a * q - b * p = -1) (x : symmetricSubalgebra A detForm) :
    torusGluing R A (-q) b p (-a) (torusGluing R A a b p q x) = x := by
  refine LinearMap.congr_fun (f := torusGluing R A (-q) b p (-a) ∘ₗ torusGluing R A a b p q)
    (g := LinearMap.id) (LinearMap.ext_on (span_threaded_pair R A) ?_) x
  rintro k (rfl | ⟨⟨m, n⟩, rfl⟩)
  · rw [LinearMap.comp_apply, torusGluing_one, torusGluing_one, LinearMap.id_apply]
  · rw [LinearMap.comp_apply, torusGluing_threaded, torusGluing_threaded, LinearMap.id_apply]
    congr 2
    · linear_combination (-m) * hdet
    · linear_combination (-n) * hdet

/-- **Two relations suffice.**  A linear map on a module over the skein algebra of the torus which
kills the two relations of a glued solid torus, applied to any vector, kills every skein which dies
in the solid torus, applied to any vector. -/
theorem apply_eq_zero_of_solidTorusClass_eq_zero (hdet : a * q - b * p = -1)
    (h₁ : ∀ v, φ (ρ (threaded A detForm (p, -a)) v) = -((A : R) ^ 2 + (A⁻¹ : Rˣ) ^ 2) • φ v)
    (h₂ : ∀ v, φ (ρ (threaded A detForm (p - q, b - a)) v) =
      -((A⁻¹ : Rˣ) : R) ^ 3 • φ (ρ (threaded A detForm (-q, b)) v))
    {x : symmetricSubalgebra A detForm} (hx : solidTorusClass R A (torusGluing R A a b p q x) = 0)
    (v : V) : φ (ρ x v) = 0 := by
  have hdet' : -q * -a - b * p = -1 := by linarith
  rw [solidTorusClass_eq_zero_iff, solidTorusIdeal, Submodule.mem_span_pair] at hx
  obtain ⟨y, z, hyz⟩ := hx
  have e₁ : torusGluing R A (-q) b p (-a) (threaded A detForm (0, 1) +
      algebraMap R _ ((A : R) ^ 2 + (A⁻¹ : Rˣ) ^ 2)) =
      threaded A detForm (p, -a) + algebraMap R _ ((A : R) ^ 2 + (A⁻¹ : Rˣ) ^ 2) := by
    rw [map_add, torusGluing_threaded, torusGluing_algebraMap]
    simp
  have e₂ : torusGluing R A (-q) b p (-a) (threaded A detForm (1, 1) +
      (((A⁻¹ : Rˣ) : R) ^ 3) • threaded A detForm (1, 0)) =
      threaded A detForm (p - q, b - a) +
        (((A⁻¹ : Rˣ) : R) ^ 3) • threaded A detForm (-q, b) := by
    rw [map_add, map_smul, torusGluing_threaded, torusGluing_threaded,
      show -q * 1 + p * 1 = p - q by ring, show b * 1 + -a * 1 = b - a by ring]
    simp
  rw [← torusGluing_torusGluing hdet x, ← hyz, map_add, smul_eq_mul, smul_eq_mul,
    torusGluing_mul R A _ _ _ _ hdet', torusGluing_mul R A _ _ _ _ hdet', e₁, e₂]
  simp only [map_add, map_mul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.mul_apply, AlgHom.commutes, Module.algebraMap_end_apply, h₁, h₂]
  module

end FurtherProofs.SkeinFloer

end

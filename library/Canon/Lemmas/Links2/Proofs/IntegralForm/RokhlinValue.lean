/-
Rokhlin values of integral forms: the version of the proofs is the official one.
-/
import Canon.Bridge.Proofs.Export.Surgery.MatrixSignature
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Links2.IntegralForm.Unimodular
import Canon.Other.Proofs.Manifold.Rokhlin
import Canon.Published2.IntegralForm.RokhlinValue

/-!
# Rokhlin values of forms: the version of the proofs is the official one

The proofs read the Rokhlin value on a matrix of integers: the diagonal is even, the determinant is
a unit, and the signature counts squares of the form on real vectors.  The official definition takes
a form on a free abelian group and counts eigenvalues.  In every basis of the group the Gram matrix
has the values of the form.

## Main results

* `Published2.Links.IntegralForm.hasRokhlinValue_toMatrix_iff`: the comparison for a form.
* `Published2.Links.IntegralForm.hasRokhlinValue_iff`: the comparison for a matrix.
-/

open Module

namespace Published2.Links.IntegralForm

variable {ι V : Type*} [AddCommGroup V]

/-- A symmetric form takes only even values `B(x, x)` when it does so on a basis. -/
theorem even_of_basis (b : Basis ι ℤ V) {B : LinearMap.BilinForm ℤ V} (hB : B.IsSymm)
    (h : ∀ i, Even (B (b i) (b i))) (x : V) : Even (B x x) := by
  induction b.mem_span x using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact h i
  | zero => simp
  | add y z _ _ hy hz =>
    have hsum : B (y + z) (y + z) = B y y + B z z + 2 * B y z := by
      have hzy : B z y = B y z := hB.eq z y
      simp only [map_add, LinearMap.add_apply, hzy]
      ring
    rw [hsum]
    exact (hy.add hz).add (even_two_mul _)
  | smul n y _ hy =>
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact (hy.mul_left n).mul_left n

variable [Fintype ι] [DecidableEq ι]

/-- **The Rokhlin values of forms agree.**  The Gram matrix of an integral form, in any basis of the
free abelian group, has a Rokhlin value in the sense of the proofs exactly when the form has it. -/
theorem hasRokhlinValue_toMatrix_iff [Module.Free ℤ V] [Module.Finite ℤ V] (b : Basis ι ℤ V)
    (B : LinearMap.BilinForm ℤ V) (μ : ZMod 2) :
    Canon.IntegralForm.HasRokhlinValue (LinearMap.BilinForm.toMatrix b B) μ ↔
      Published2.IntegralForm.IsRokhlinValue B μ := by
  have hs := LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm (B := B) b
  have hsig (h : B.IsSymm) : Canon.IntegralForm.signature (LinearMap.BilinForm.toMatrix b B) =
      B.latticeSignature := by
    rw [← Export.signature_map_intCast_eq_integralFormSignature (hs.2 h)]
    exact LinearMap.BilinForm.signature_map_toMatrix_eq b _ h
  rw [Canon.IntegralForm.HasRokhlinValue, Canon.IntegralForm.IsEven,
    Canon.IntegralForm.IsUnimodular, hs, Published2.IntegralForm.IsRokhlinValue,
    Published2.IntegralForm.bijective_iff_isUnit_det_toMatrix b]
  constructor
  · rintro ⟨⟨h, he⟩, ⟨-, hu⟩, k, hk, rfl⟩
    exact ⟨h, even_of_basis b h fun i => by simpa using he i, hu, k, hsig h ▸ hk, rfl⟩
  · rintro ⟨h, he, hu, k, hk, rfl⟩
    exact ⟨⟨h, fun i => by simpa using he (b i)⟩, ⟨h, hu⟩, k, hsig h ▸ hk, rfl⟩

/-- **The Rokhlin values of matrices agree.**  A matrix of integers has a Rokhlin value in the sense
of the proofs exactly when its form on columns of integers has it. -/
theorem hasRokhlinValue_iff (A : Matrix ι ι ℤ) (μ : ZMod 2) :
    Canon.IntegralForm.HasRokhlinValue A μ ↔
      Published2.IntegralForm.IsRokhlinValue (Matrix.toBilin' A) μ := by
  rw [← hasRokhlinValue_toMatrix_iff (Pi.basisFun ℤ ι), LinearMap.BilinForm.toMatrix_basisFun,
    LinearMap.BilinForm.toMatrix'_toBilin']

end Published2.Links.IntegralForm

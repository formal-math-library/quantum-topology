/-
The linear form of a Calabi–Yau object of the Morita bicategory is a symmetric Frobenius form.
-/
import Canon.Lemmas.Bicategory.CalabiYauTransport
import Canon.Lemmas.Frobenius.Copairing
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.CalabiYauForm
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.Proofs.FullyDualizable

/-!
# The form of a Calabi–Yau object is a symmetric Frobenius form

The trivialisation of a Calabi–Yau object on an algebra `A` is carried to one over the dual pair of
`A` and its opposite algebra without a change of the linear form, and there the form is a symmetric
Frobenius form.

## Main statements

* `FurtherTheorems.FrobeniusTheories.exists_isSymmetricFrobeniusTriple`
-/

universe u

open CategoryTheory Bicategory SymMonBicat MulOpposite Morita Morita.Alg2 Morita.Bimodule
open CobordismGeneral.Algebras
open scoped TensorProduct

namespace FurtherTheorems.FrobeniusTheories

variable {k : Type u} [CommRing k]

/-- The duality data of a fully dualizable algebra with its opposite algebra as dual. -/
def stdDual {A : Alg2.{u} k} {R : of k k ⟶ tensorObj A (opAlg A)}
    (Q : AdjointPairing (stdEv A) R) : (symMonBicat k).AdjointDualPair where
  pair := stdPair A
  evR := R
  adj := Q.adjunction

/-- An algebra whose evaluation has a right adjoint is finite and projective. -/
theorem finite_projective {A : Alg2.{u} k} {R : of k k ⟶ tensorObj A (opAlg A)}
    (Q : AdjointPairing (stdEv A) R) :
    Module.Finite k A.carrier ∧ Module.Projective k A.carrier := by
  let κ : R.carrier →ₗ[k] A.carrier →ₗ[k] k := Q.pair
  let x : Fin Q.r → A.carrier := Q.x
  have h : (1 : Module.End k A.carrier) ∈
      LinearMap.range (dualTensorHom k A.carrier A.carrier) :=
    ⟨∑ i, κ (Q.y i) ⊗ₜ[k] x i, LinearMap.ext fun a => by
      rw [map_sum, LinearMap.sum_apply]
      exact Q.sum_rsmul a⟩
  exact ⟨.of_one_mem_range_dualTensorHom h, .of_one_mem_range_dualTensorHom h⟩

/-- The form of a trivialisation over the standard dual is a symmetric Frobenius form. -/
theorem exists_triple_trivForm {A : Alg2.{u} k} {R : of k k ⟶ tensorObj A (opAlg A)}
    (Q : AdjointPairing (stdEv A) R) (t : serreComposite R (stdEv A) ≅ 𝟙 A) :
    ∃ e, Frobenius.IsSymmetricFrobeniusTriple (trivForm Q.adjunction t) e := by
  obtain ⟨h₁, h₂⟩ := finite_projective Q
  obtain ⟨e, he⟩ := Frobenius.exists_snakeRelations (trivForm_bijective Q t)
  exact ⟨e, Frobenius.isFrobeniusTriple_iff_snakeRelations.2 he, trivForm_mul_comm _ t⟩

/-- Two linear forms with which the identity Morita context is compatible are equal. -/
theorem eq_of_isCompatible_refl {A : Alg2.{u} k} {l l' : A.carrier →ₗ[k] k}
    (h : (Context.refl A).IsCompatible l l') : l = l' :=
  LinearMap.ext fun a => by
    have h₁ : l' (a * 1) = l (1 * a) := h.pairing a (1 : A.carrier)
    rw [mul_one, one_mul] at h₁
    exact h₁.symm

/-- The Calabi–Yau object of a fully dualizable algebra with a trivialisation of the Serre
automorphism over the standard dual. -/
abbrev stdObject {A : Alg2.{u} k} {R : of k k ⟶ tensorObj A (opAlg A)}
    (Q : AdjointPairing (stdEv A) R) (h : (symMonBicat k).monoidal.IsFullyDualizableObject A)
    (t : serreComposite R (stdEv A) ≅ 𝟙 A) : (symMonBicat k).CalabiYauObject :=
  ⟨stdDual Q, h, t⟩

/-- The form of a Calabi–Yau object of the Morita bicategory is a symmetric Frobenius form. -/
theorem exists_isSymmetricFrobeniusTriple (P : (symMonBicat k).CalabiYauObject) :
    ∃ e, Frobenius.IsSymmetricFrobeniusTriple (form P) e := by
  obtain ⟨R, ⟨Q⟩⟩ := exists_adjointPairing (A := alg P) P.fullyDualizable
  obtain ⟨t, ht, -⟩ := CalabiYauObject.existsUnique_triv_isCompatible P (stdDual Q)
    P.fullyDualizable (f := 𝟙 (alg P)) (IsEquivalence.id _)
  have h := isCompatible_form (P := P) (Q := stdObject Q P.fullyDualizable t)
    (Context.refl (alg P)) ht
  have h : form P = trivForm Q.adjunction t := eq_of_isCompatible_refl h
  exact h ▸ exists_triple_trivForm Q t

end FurtherTheorems.FrobeniusTheories

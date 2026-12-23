/-
Morita contexts that are compatible with the linear forms of two Calabi–Yau objects.
-/
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.Proofs.FormFrobenius

/-!
# Morita contexts compatible with the forms of Calabi–Yau objects

The linear form of a Calabi–Yau object of the Morita bicategory determines the trivialisation of its
Serre automorphism. Hence a Morita context that is compatible with the forms of two Calabi–Yau
objects gives a 1-cell between them.

## Main statements

* `FurtherTheorems.FrobeniusTheories.triv_eq_of_trivForm_eq`
* `FurtherTheorems.FrobeniusTheories.isCompatible_of_form`
-/

universe u

open CategoryTheory Bicategory SymMonBicat MulOpposite Morita Morita.Alg2 Morita.Bimodule

namespace FurtherTheorems.FrobeniusTheories

variable {k : Type u} [CommRing k]

/-- A trivialisation is determined by its form if the form is non-degenerate. -/
theorem triv_eq_of_trivForm_eq {A A' : Alg2.{u} k} {R : of k k ⟶ tensorObj A A'}
    {E : tensorObj A A' ⟶ of k k} (adj : E ⊣ R) {t t' : serreComposite R E ≅ 𝟙 A}
    (hl : Function.Injective ((LinearMap.mul k A.carrier).compr₂ (trivForm adj t)))
    (h : trivForm adj t' = trivForm adj t) : t' = t := by
  have hu : t.hom (t'.inv (1 : A.carrier)) = (1 : A.carrier) :=
    hl (LinearMap.ext fun (a : A.carrier) => by
      refine (trivForm_mul_comm adj t _ a).trans ((trivForm_mul adj t a _).trans ?_)
      rw [hom_inv_apply, ← trivForm_mul, h]
      exact trivForm_mul_comm adj t a 1)
  have h₁ : t'.inv (1 : A.carrier) = t.inv (1 : A.carrier) :=
    (hom_inv_apply t (t'.inv (1 : A.carrier))).symm.trans (congrArg t.inv hu)
  have h₂ : ∀ (s : serreComposite R E ≅ 𝟙 A) (a : A.carrier),
      s.inv a = (serreComposite R E).str.lsmul a (s.inv (1 : A.carrier)) := fun s a =>
    (congrArg s.inv (mul_one a).symm).trans (map_lsmul s.inv a (1 : A.carrier))
  exact Iso.ext_inv (hom₂_ext_apply fun (a : A.carrier) => by rw [h₂, h₁, ← h₂])

/-- The linear form on `B` that a Morita context joins to a form on `A` is unique. -/
theorem eq_of_isCompatible {A B : Alg2.{u} k} (c : Context A B) {l : A.carrier →ₗ[k] k}
    {l₁ l₂ : B.carrier →ₗ[k] k} (h₁ : c.IsCompatible l l₁) (h₂ : c.IsCompatible l l₂) :
    l₁ = l₂ := by
  have h : l₁ ∘ₗ BimoduleCat.Hom.toLinearMap c.unit.inv =
      l₂ ∘ₗ BimoduleCat.Hom.toLinearMap c.unit.inv :=
    Tensor.ext (LinearMap.ext₂ fun m n => (h₁.pairing m n).trans (h₂.pairing m n).symm)
  refine LinearMap.ext fun b => ?_
  have h₃ := LinearMap.congr_fun h (c.unit.hom b)
  have h₄ : l₁ (c.unit.inv (c.unit.hom b)) = l₂ (c.unit.inv (c.unit.hom b)) := h₃
  rwa [hom_inv_apply] at h₄

/-- A Morita context that is compatible with the forms of two Calabi–Yau objects gives a 1-cell
between them. -/
theorem isCompatible_of_form {P Q : (symMonBicat k).CalabiYauObject} (c : Context (alg P) (alg Q))
    (h : c.IsCompatible (form P) (form Q)) : P.IsCompatible Q c.N := by
  obtain ⟨t, ht, -⟩ := CalabiYauObject.existsUnique_triv_isCompatible P Q.dual Q.fullyDualizable
    (f := c.N) ⟨c.M, ⟨c.counit.symm⟩, ⟨c.unit.symm⟩⟩
  have h₁ := eq_of_isCompatible c (isCompatible_form (P := P)
    (Q := ⟨Q.dual, Q.fullyDualizable, t⟩) c ht) h
  obtain ⟨e, he⟩ := exists_isSymmetricFrobeniusTriple Q
  have h₂ : t = Q.triv := triv_eq_of_trivForm_eq Q.dual.adj
    (Frobenius.isFrobeniusTriple_iff_snakeRelations.1 he.frobenius).bijective.1 h₁
  subst h₂
  exact ht

end FurtherTheorems.FrobeniusTheories

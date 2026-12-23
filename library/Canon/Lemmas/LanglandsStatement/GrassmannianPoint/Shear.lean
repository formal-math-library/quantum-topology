import Canon.Lemmas.LanglandsTheory.Grassmannian.GLTwoPoints
import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.FieldDisc

/-!
# A shear that changes a coset

For `GL₂` the loops `t^l` and `s⁻¹ t^l`, for the first cocharacter `l` and the upper unitriangular
matrix `s` with entry one, differ by no arc on the right.

## Main results

* `LanglandsStatement.GrassmannianPoint.shear_ne`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsTheory.GLTwoPoints
  HopfAlgebra.GLTwoBorelTorus
open scoped MonObj

namespace LanglandsStatement.GrassmannianPoint

variable {k : Type} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type} [Unique I] {K : Type} [Field K] [Algebra k K]

/-- The first cocharacter of `GL₂` at two uniformisers, with a shear between them, does not extend
to the disc. -/
theorem shear_ne {x : I → (testScheme (CommAlgCat.of k K) ⟶ X)}
    {ϖ ϖ' : PuncturedDiscData.functionsFunctor.obj (tupleDisc x ∅)}
    {v v' : (PuncturedDiscData.functionsFunctor.obj (tupleDisc x Set.univ) : Type)ˣ}
    (h : (Ideal.span {ϖ}).IsMaximal) (h' : (Ideal.span {ϖ'}).IsMaximal)
    {f : tupleDisc x ∅ ⟶ tupleDisc x Set.univ} (hf : f.map = 𝟙 _)
    (hv : v.val = (PuncturedDiscData.functionsFunctor.map f).hom ϖ)
    (hv' : v'.val = (PuncturedDiscData.functionsFunctor.map f).hom ϖ')
    (a b : tupleDiscScheme x ∅ ⟶ hopfGroup k (G k)) :
    testHom (PuncturedDiscData.functionsFunctor.map f) ≫ b ≠
      (firstPoint v)⁻¹ * (testHom (PuncturedDiscData.functionsFunctor.map f) ≫ shearPoint _) *
        (firstPoint v' * (testHom (PuncturedDiscData.functionsFunctor.map f) ≫ a)) := by
  obtain ⟨y, rfl⟩ := exists_eq_mul_of_isMaximal h h'
  intro e
  refine not_mem_disc _ (restriction_injective x hf)
    (fun hu => h.ne_top (Ideal.span_singleton_eq_top.2 hu)) hv hv' a b ?_
  rw [e]
  group

end LanglandsStatement.GrassmannianPoint

import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.LanglandsTheory.Grassmannian.BaseChange
import Canon.Lemmas.LanglandsTheory.Grassmannian.Position
import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.Fibre

/-!
# Every orbit in the affine Grassmannian has a rational point

For a connected reductive group every point of the Grassmannian has base changes, so every orbit
of a dominant cocharacter at a rational point of the curve has a point.

## Main results

* `LanglandsTheory.Grassmannian.exists_mem_orbitPoints`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsStatement.FactorisationOperation
namespace LanglandsTheory.Grassmannian

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **Every orbit has a rational point.** -/
theorem exists_mem_orbitPoints (hH : HopfAlgebra.IsReductive k H)
    (P : HopfAlgebra.BorelTorus k H Λ) (x : testScheme (CommAlgCat.of k k) ⟶ X) {l : Λ →+ ℤ}
    (hl : P.IsDominant l) : (pointsOver x (orbitPoints P x l)).Nonempty := by
  obtain ⟨A, ⟨e, he⟩, hA⟩ := exists_hasPosition P l hH x
  refine ⟨⟨⟨A, hasBaseChanges_point hH A⟩, fun i => ?_⟩, mem_pointsOver_orbitPoints.2 ⟨hl, hA⟩⟩
  refine (he i).symm.trans ?_
  exact congrArg (fun f => testHom f ≫ x) (CommAlgCat.hom_ext (Subsingleton.elim _ _))

end LanglandsTheory.Grassmannian

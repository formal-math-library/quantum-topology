import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.Laft.PointwiseColimits
import Canon.Bridge.Proofs.InfinityCat.Presheaves.LocallySmallYoneda
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Maps out of polynomial algebras keep sifted colimits

Evaluation of animated algebras at a polynomial algebra takes small sifted colimits to colimits
of spaces, and after the restricted Yoneda functor it is corepresented by that algebra.  So every
functor corepresented by a polynomial algebra keeps the small sifted colimits of dg algebras
(Lurie, *Higher topos theory*, Proposition 5.5.8.22).

## Main results

* `LanglandsSpectral.isColimitCocone_comp_of_isUniversalArrow_polynomial`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory SSet DerivedGeometry InfinityCat
open CoherentNerve (mapOfEnriched precomposedEdge)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **A functor corepresented by a polynomial algebra keeps sifted colimits.** -/
theorem isColimitCocone_comp_of_isUniversalArrow_polynomial (a : PolynomialAlgebraCat k)
    {f : DGAlgebra k ⟶ SSet.kanComplexNerve.{u}}
    {η : SSet.Edge SSet.kanComplexNerve.point
      (f.app _ (CoherentNerve.vertexOf ((polynomialInclusion k).obj a)))}
    (hη : IsUniversalArrow f η) {K : SSet.{u + 1}} (hK : ∀ n, Small.{u} (K.obj n))
    (hs : IsSifted K) {h : K ⊗ Δ[1] ⟶ DGAlgebra k} {x : (DGAlgebra k) _⦋0⦌}
    (hh : IsColimitCocone h x) : IsColimitCocone (h ≫ f) (f.app _ x) := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have : Quasicategory SSet.infinityCategoryOfSpaces.{u} :=
    SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory SSet.kanComplexNerve.{u} := SSet.quasicategory_kanComplexNerve
  let v : (DGAlgebra k) _⦋0⦌ := CoherentNerve.vertexOf ((polynomialInclusion k).obj a)
  let E : DGAlgebra k ⟶ SSet.kanComplexNerve.{u} :=
    toAnimated k ≫ animatedAlgebras.ι k ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)
  have hE : E = mapOfEnriched (enrichedPointsAt a) := toPresheaves_comp_evalAt a
  have hv : (toPresheaves k).app _ v =
      diagramVertex (spacesOfFunctor (cyclePoints (polynomialDGAlgebra k a.arity).1)) :=
    (SSet.diagramVertex_homOfVertex_eq _).symm.trans
      (congrArg diagramVertex (toPresheaves_vertex v))
  obtain ⟨ζ, hζ, -⟩ := exists_isUniversalArrow_evalAt_polynomial a
  let e : SSet.Edge SSet.kanComplexNerve.point.{u} (E.app _ v) :=
    SSet.Edge.mk ζ.edge ζ.src_eq (ζ.tgt_eq.trans (congrArg
      ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)).app _) hv).symm)
  have he : IsUniversalArrow E e := by
    have key : ∀ (F : DGAlgebra k ⟶ SSet.kanComplexNerve.{u}) p q (ζ' : SSet.Edge p q)
        (hq : q = F.app _ v), F = mapOfEnriched (enrichedPointsAt a) →
          p = CoherentNerve.vertexOf spacesPointKan.{u} →
            ζ'.edge = precomposedEdge (tautologicalHom a) →
              IsUniversalArrow F (SSet.Edge.mk ζ'.edge ζ'.src_eq (ζ'.tgt_eq.trans hq)) := by
      rintro _ _ _ ζ' rfl rfl rfl hζ'
      exact InfinityCat.isUniversalArrow_mapOfEnriched (enrichedPointsAt a)
        (tautologicalHom a) _ hζ' (isWeakEquivalence_pointsAt_map a)
    exact key E _ _ ζ (congrArg
      ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)).app _) hv).symm hE
        (CoherentNerve.eq_vertexOf_obj SSet.kanComplexNerve.point.{u}) hζ
  have hne : AreNaturallyEquivalent E f :=
    areNaturallyEquivalent_of_isUniversalArrow_point (hasSmallSimplices_simplicialNerve _) he hη
  refine (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hne hh.1).1 ?_
  have h₁ := ((isEquivalence_toAnimated (k := k)).isColimitCocone_comp_iff hh.1).2 hh
  have h₂ := isColimitCocone_comp_evalAt_animated hs hK h₁ (opVertex a)
  rw [Category.assoc] at h₂
  exact h₂

end LanglandsSpectral

end

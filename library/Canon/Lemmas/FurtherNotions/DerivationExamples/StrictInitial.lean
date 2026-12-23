import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.BaseChange.DiscretePiZero
import Canon.Lemmas.InfinityCat.ColimitInterchange

/-!
# Animated algebras have no strict initial object

Every animated algebra over a nontrivial ring receives a map that is not an equivalence: the ground
ring and the polynomials in one variable both map to it, and they are not equivalent.

## Main results

* `DerivedGeometry.exists_edge_not_isInvertibleEdge`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Nontrivial k]

/-- Every animated algebra receives a map that is not an equivalence. -/
theorem exists_edge_not_isInvertibleEdge (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ (C : (animatedAlgebras k) _⦋0⦌) (e : SSet.Edge C A), ¬ Nonempty e.InvStruct := by
  have := animatedAlgebras.quasicategory k
  by_contra! h
  let K := CommAlgCat.of k k
  let P := CommAlgCat.of k (MvPolynomial (Fin 1) k)
  obtain ⟨i⟩ := (isStronglyInitial_ofAlgebraFunctor_ground k).nonempty_edge A
  obtain ⟨j, -⟩ := exists_compStruct (ofAlgebraEdge k (A := P) (B := K)
    (CommAlgCat.ofHom (MvPolynomial.aeval fun _ => 0))) i
  obtain ⟨c, -⟩ := exists_piZero_ofAlgebraFunctor_iso k
  obtain ⟨I⟩ := h _ i
  obtain ⟨J⟩ := h _ j
  obtain ⟨f⟩ := nonempty_iso_piZeroObj I
  obtain ⟨g⟩ := nonempty_iso_piZeroObj J
  let e : K ≅ P := (c K).symm ≪≫ f ≪≫ g.symm ≪≫ c P
  let v (a : k) : P ⟶ K := CommAlgCat.ofHom (MvPolynomial.aeval fun _ => a)
  have hv : v 0 = v 1 := (cancel_epi e.hom).1
    (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] k) _ _))
  have h₀₁ : (MvPolynomial.aeval fun _ => 0 : MvPolynomial (Fin 1) k →ₐ[k] k) =
    MvPolynomial.aeval fun _ => 1 := congrArg CommAlgCat.Hom.hom hv
  simpa using AlgHom.congr_fun h₀₁ (MvPolynomial.X 0)

end DerivedGeometry

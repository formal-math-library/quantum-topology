import Canon.Lemmas.GeometricCanonicalBasis.ClosedCondition
import Canon.Lemmas.GeometricCanonicalBasis.LinePair

/-!
# The scheme of the pairs of lines in a plane

The decompositions of a plane over an affine scheme into two lines form an affine scheme.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- That two matrices are lines with a given sum is a closed condition. -/
theorem isClosedCondition_isLinePair {R : Type u} [CommRing R] {ι : Type*} [Fintype ι]
    (e a b : Matrix ι ι R) :
    IsClosedCondition fun _ _ φ => IsLinePair (e.map φ) (a.map φ) (b.map φ) := by
  have (S : Type u) [CommRing S] (φ : R →+* S) : IsLinePair (e.map φ) (a.map φ) (b.map φ) ↔
      IsLine (a.map φ) ∧ IsLine (b.map φ) ∧ (a * b).map φ = (0 : Matrix ι ι R).map φ ∧
        (b * a).map φ = (0 : Matrix ι ι R).map φ ∧ (a + b).map φ = e.map φ := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_zero _ (map_zero φ),
      Matrix.map_add _ (map_add φ)]
    exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
  simp only [this]
  exact isClosedCondition_and (isClosedCondition_isLine a) (isClosedCondition_and
    (isClosedCondition_isLine b) (isClosedCondition_and (isClosedCondition_matrix _ _)
      (isClosedCondition_and (isClosedCondition_matrix _ _) (isClosedCondition_matrix _ _))))

/-- The decompositions of a plane over an affine scheme into two lines form an affine scheme. -/
theorem exists_isLinePairScheme (S : Scheme.{u}) [IsAffine S] {ι : Type} [Fintype ι]
    (e : Matrix ι ι Γ(S, ⊤)) : ∃ (X : Scheme.{u}) (q : X ⟶ S) (f f' : Matrix ι ι Γ(X, ⊤)),
      IsAffine X ∧ IsLinePairScheme e q f f' := by
  let A := 𝔸(ULift.{u} ((ι × ι) ⊕ (ι × ι)); S)
  obtain ⟨X, i, v, hi, hv, hX⟩ := exists_universal_solution (X := S) (σ := (ι × ι) ⊕ (ι × ι))
    (P := fun R _ φ v => IsLinePair (e.map φ) (.of fun a b => v (.inl (a, b)))
      (.of fun a b => v (.inr (a, b)))) (isClosedCondition_isLinePair (R := Γ(A, ⊤))
        (e.map (A ↘ S).appTop.hom) (.of fun a b => AffineSpace.coord S ⟨.inl (a, b)⟩)
        (.of fun a b => AffineSpace.coord S ⟨.inr (a, b)⟩))
  refine ⟨X, i ≫ A ↘ S, .of fun a b => v (.inl (a, b)), .of fun a b => v (.inr (a, b)), ?_, hv,
    fun T t a b h => ?_⟩
  · have : IsAffine A := inferInstance
    exact isAffine_of_isAffineHom i
  · obtain ⟨m, hm, hm'⟩ := hX t (Sum.elim (fun p => a p.1 p.2) fun p => b p.1 p.2) h
    exact ⟨m, ⟨hm.1, Matrix.ext fun p q => hm.2 (.inl (p, q)),
      Matrix.ext fun p q => hm.2 (.inr (p, q))⟩, fun m' h' => hm' m' ⟨h'.1,
        Sum.rec (fun p => congrFun (congrFun h'.2.1 p.1) p.2) fun p =>
          congrFun (congrFun h'.2.2 p.1) p.2⟩⟩

end ComparisonTheorems.GeometricCanonicalBasis

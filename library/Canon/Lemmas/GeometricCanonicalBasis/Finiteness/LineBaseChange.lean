/-
Base changes of algebras that are locally étale over a line.
-/
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.LineCharts
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.PolynomialAlgebra

/-!
# Base changes of smooth curves

If a `V`-algebra is locally étale over a line, then so are its base changes.
-/

universe u

open TensorProduct Polynomial Algebra.TensorProduct

attribute [local instance] Polynomial.algebra

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {V : Type u} [CommRing V] (K : Type u) [CommRing K] [Algebra V K] {C : Type u} [CommRing C]
  [Algebra V C]

/-- The property does not change under isomorphisms. -/
theorem IsEtaleOverLine.of_algEquiv {E E' : Type u} [CommRing E] [Algebra V E] [CommRing E']
    [Algebra V E'] (h : IsEtaleOverLine V E) (e : E ≃ₐ[V] E') : IsEtaleOverLine V E' := by
  let : Algebra E E' := e.toAlgHom.toAlgebra
  have : IsScalarTower V E E' := .of_algebraMap_eq fun v ↦ (e.commutes v).symm
  have : Algebra.Etale E E' := .of_equiv (AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun _ ↦ rfl)
  exact h.of_etale E'

/-- Base changes of étale algebras over a line. -/
theorem IsEtaleOverLine.baseChange (hC : IsEtaleOverLine V C) :
    IsEtaleOverLine K (K ⊗[V] C) := by
  obtain ⟨_, _, _⟩ := hC
  have h : IsEtaleOverLine K (K[X] ⊗[V[X]] C) := ⟨inferInstance, inferInstance, inferInstance⟩
  exact h.of_algEquiv (Algebra.IsPushout.cancelBaseChangeAlg V K V[X] K[X] C)

/-- Base changes of algebras that are locally étale over a line. -/
theorem IsLocallyEtaleOverLine.baseChange (hC : IsLocallyEtaleOverLine V C) :
    IsLocallyEtaleOverLine K (K ⊗[V] C) := by
  intro P hP
  obtain ⟨g, hg, h⟩ := hC (P.comap (includeRight : C →ₐ[V] K ⊗[V] C)) inferInstance
  let g' : K ⊗[V] C := includeRight g
  have : IsLocalization ((Submonoid.powers g).map (includeRight (R := V) (A := K)))
      (Localization.Away g') := by
    rw [Submonoid.map_powers]
    infer_instance
  exact ⟨g', hg, (h.baseChange K).of_algEquiv
    (IsLocalization.tensorProductEquivOfMapIncludeRight V K (.powers g) _ _)⟩

end ComparisonTheorems.GeometricCanonicalBasis

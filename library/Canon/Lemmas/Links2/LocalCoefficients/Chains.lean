import Canon.Published2.LocalCoefficients.Chains

/-!
# Lemmas on singular chains with local coefficients

The boundary of a single simplex, and the differential of the chain complex.
-/

universe u v w

open CategoryTheory

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)

/-- The differential of the chain complex is the boundary. -/
theorem chainComplex_d (n : ℕ) : (chainComplex L).d (n + 1) n = ModuleCat.ofHom (boundary L n) :=
  ChainComplex.of_d (fun n => ModuleCat.of R (Chain L n)) (fun n => ModuleCat.ofHom (boundary L n)) n

/-- The boundary is the alternating sum of the operators along the faces. -/
theorem boundary_apply (n : ℕ) (c : Chain L (n + 1)) :
    boundary L n c = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • along L (simplexMap i.succAbove) c := by
  rw [boundary, LinearMap.sum_apply]
  rfl

open scoped Classical in
/-- The boundary of a single simplex `σ` with coefficient `a`. -/
theorem boundary_single {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 2)), X))
    (a : L.obj ⟨σ (stdSimplex.vertex 0)⟩) :
    boundary L n (DFinsupp.single σ a) = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      DFinsupp.single (σ.comp (simplexMap i.succAbove)) (transport L σ (stdSimplex.vertex 0)
        (simplexMap i.succAbove (stdSimplex.vertex 0)) a) := by
  simp only [boundary_apply, along_single]

end Published2.LocalCoefficients

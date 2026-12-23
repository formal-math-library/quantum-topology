import Canon.MatrixFactorization.Functors
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Maps of complexes over the homotopy category of factorizations

A chain map of complexes over the homotopy category of graded factorizations is given by
homomorphisms of the terms that commute with the differentials up to homotopy.
-/

noncomputable section

open CategoryTheory MatrixFactorization GradedFactorization

namespace FurtherTheorems.TangleCobordism

variable {κ : Type} {n : ℕ} {w : MvPolynomial κ ℚ}
  {A B : CochainComplex (GradedFactorization κ n w) ℤ}

/-- A complex of graded factorizations over their homotopy category. -/
abbrev hmfComplex (A : CochainComplex (GradedFactorization κ n w) ℤ) :
    CochainComplex (hmfAll κ n w) ℤ :=
  ((toHmfAll κ n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj A

/-- Homomorphisms of the terms that commute with the differentials up to homotopy give a map. -/
theorem exists_hom_of_homotopic (u : ∀ i, A.X i ⟶ B.X i)
    (h : ∀ i, Homotopic (u i ≫ B.d i (i + 1)) (A.d i (i + 1) ≫ u (i + 1))) :
    ∃ ψ : hmfComplex A ⟶ hmfComplex B, ∀ i, ψ.f i = (toHmfAll κ n w).map (u i) := by
  refine ⟨⟨fun i => (toHmfAll κ n w).map (u i), fun i j r => ?_⟩, fun i => rfl⟩
  obtain rfl : i + 1 = j := r
  have := (toHmfAll_map_eq_iff _ _).2 (h i)
  rw [Functor.map_comp, Functor.map_comp] at this
  exact this

/-- A map is zero up to homotopy when its terms are boundaries up to homotopy. -/
theorem quotient_map_eq_zero {ψ : hmfComplex A ⟶ hmfComplex B} {u : ∀ i, A.X i ⟶ B.X i}
    (hu : ∀ i, ψ.f i = (toHmfAll κ n w).map (u i)) (s : ∀ i, A.X (i + 1) ⟶ B.X i)
    (h : ∀ i, Homotopic (u (i + 1))
      (A.d (i + 1) (i + 1 + 1) ≫ s (i + 1) + s i ≫ B.d i (i + 1))) :
    (HomotopyCategory.quotient (hmfAll κ n w) (ComplexShape.up ℤ)).map ψ = 0 := by
  let t : ∀ i j, (ComplexShape.up ℤ).Rel j i → ((hmfComplex A).X i ⟶ (hmfComplex B).X j) :=
    fun i j r => eqToHom (congrArg (hmfComplex A).X (show i = j + 1 from r.symm)) ≫
      (toHmfAll κ n w).map (s j)
  have e : ψ = Homotopy.nullHomotopicMap' t := by
    ext i
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by ring⟩
    rw [Homotopy.nullHomotopicMap'_f (k₂ := k) (k₁ := k + 1) (k₀ := k + 1 + 1) rfl rfl, hu,
      (toHmfAll_map_eq_iff _ _).2 (h k), Functor.map_add, Functor.map_comp, Functor.map_comp]
    simp only [t, eqToHom_refl]
    rfl
  rw [e, HomotopyCategory.eq_of_homotopy _ _ (Homotopy.nullHomotopy' t), Functor.map_zero]

end FurtherTheorems.TangleCobordism

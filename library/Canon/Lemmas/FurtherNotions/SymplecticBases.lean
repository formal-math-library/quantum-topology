/-
Symplectic bases of surfaces.
-/
import Canon.Geometry.Manifold.RiemannSurface.PeriodMatrix
import Canon.LinearAlgebra.SymplecticGroup.Similitude
import Canon.Surface.SymplecticBasis

/-!
# The symplectic bases of the library are those of bilinear forms

A basis is symplectic for a bilinear form when the matrix of the form in it is the standard one,
`LinearMap.BilinForm.IsSymplecticBasis`. The symplectic bases of the first homology of a surface and
the markings of a Riemann surface by two families of classes are of this kind.

## Main results

* `FurtherNotions.SymplecticBases.isSymplecticBasis_iff`: the symplectic bases of a surface are those of
  its intersection form.
* `FurtherNotions.SymplecticBases.isSymplecticBasis_inl_inr_iff`: two families form a symplectic basis
  exactly when the basis made of both does.
-/

open AlgebraicTopology CategoryTheory
open scoped Manifold

noncomputable section

namespace FurtherNotions

universe u

/-- **The symplectic bases of a surface are those of its intersection form.** -/
theorem SymplecticBases.isSymplecticBasis_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type u} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I 1 S] (o : Manifold.Orientation I S) {g : ℕ}
    (b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of S))) :
    Surface.IsSymplecticBasis o b ↔ ∃ Q, Manifold.IsHomologyIntersectionForm o (k := 1) Q ∧
      LinearMap.BilinForm.IsSymplecticBasis Q b := by
  have h : ∀ i j, -Matrix.J (Fin g) ℤ i j =
      (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) i j := by
    rintro (i | i) (j | j) <;> simp [Matrix.J]
  exact exists_congr fun Q => and_congr_right fun _ =>
    forall₂_congr fun i j => by rw [← h i j]

/-- **Two families form a symplectic basis exactly when the basis made of both does**, for a
skew-symmetric form. -/
theorem SymplecticBases.isSymplecticBasis_inl_inr_iff {H : Type*} [AddCommGroup H] {g : ℕ}
    (ω : H →+ H →+ ℤ) (β : LinearMap.BilinForm ℤ H) (hβ : ∀ x y, β x y = ω x y)
    (hω : ∀ x y, ω x y = -ω y x) (b : Module.Basis (Fin g ⊕ Fin g) ℤ H) :
    IsSymplecticBasis ω (b ∘ Sum.inl) (b ∘ Sum.inr) ↔ β.IsSymplecticBasis b := by
  constructor
  · intro h
    rintro (i | i) (j | j)
    · simpa [hβ] using h.pairing_A_A i j
    · simpa [hβ, Matrix.one_apply] using h.pairing_A_B i j
    · have h1 := h.pairing_A_B j i
      rw [hω, neg_eq_iff_eq_neg] at h1
      simpa [hβ, Matrix.one_apply, eq_comm] using h1
    · simpa [hβ] using h.pairing_B_B i j
  · intro h
    have hb : Sum.elim (b ∘ Sum.inl) (b ∘ Sum.inr) = b := Sum.elim_comp_inl_inr b
    exact ⟨hb ▸ b.linearIndependent, hb ▸ b.span_eq, fun i j => by
      simpa [hβ] using h (.inl i) (.inl j), fun i j => by
      simpa [hβ] using h (.inr i) (.inr j), fun i j => by
      simpa [hβ, Matrix.one_apply] using h (.inl i) (.inr j)⟩

end FurtherNotions

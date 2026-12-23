import Canon.Lemmas.Links2.Proofs.Hyperbolic.HalfSpace
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Group

/-!
# Isometries of matrices over the Eisenstein integers

The proofs about the figure-eight knot let a matrix of determinant one over the Eisenstein integers
`ℤ[ω]` act on hyperbolic 3-space by `Canon.UpperHalfSpace3.FigureEight.toIsometry`. This is the
official action `Hyperbolic.moebius` of `SL(2, ℂ)`, restricted to the matrices with entries in
`ℤ[ω]`.
-/

noncomputable section

open scoped MatrixGroups

namespace Published2.Links.EisensteinIsometry

open Canon.UpperHalfSpace3.FigureEight (toIsometry)
open Canon.EisensteinInt (toComplex toComplex_injective)

/-- **The isometries of Eisenstein matrices are official Möbius transformations**: the homomorphism
`Canon.UpperHalfSpace3.FigureEight.toIsometry` is the restriction of `Hyperbolic.moebius` to the
matrices with entries in `ℤ[ω]`. -/
theorem toIsometry_eq :
    toIsometry = Hyperbolic.isometryGroupEquiv.toMonoidHom.comp
      (Hyperbolic.moebius.comp (Matrix.SpecialLinearGroup.map toComplex)) :=
  MonoidHom.ext fun _ => (Hyperbolic.isometryGroupEquiv_moebius _).symm

/-- The Möbius transformation of a complex matrix is the isometry of an Eisenstein matrix exactly
when the entries of the matrix are Eisenstein integers. -/
theorem moebius_mem_range_toIsometry_iff (g : SL(2, ℂ)) :
    Hyperbolic.isometryGroupEquiv (Hyperbolic.moebius g) ∈ toIsometry.range ↔
      ∀ i j, g i j ∈ toComplex.range := by
  constructor
  · rintro ⟨k, hk⟩ i j
    rw [toIsometry_eq] at hk
    rcases Hyperbolic.eq_or_eq_neg_of_moebius_eq (Hyperbolic.isometryGroupEquiv.injective hk) with
      h | h
    · exact ⟨k i j, congrArg (fun A : SL(2, ℂ) => A i j) h⟩
    · refine ⟨-k i j, ?_⟩
      have := congrArg (fun A : SL(2, ℂ) => A i j) h
      rw [map_neg]
      exact neg_eq_iff_eq_neg.2 this
  · intro h
    choose a ha using h
    refine ⟨⟨Matrix.of a, toComplex_injective ?_⟩, ?_⟩
    · rw [map_one, ← g.det_coe, Matrix.det_fin_two, Matrix.det_fin_two]
      simp [ha]
    · rw [toIsometry_eq]
      refine congrArg (fun A => Hyperbolic.isometryGroupEquiv (Hyperbolic.moebius A)) ?_
      exact Matrix.SpecialLinearGroup.ext _ _ ha

end Published2.Links.EisensteinIsometry

end

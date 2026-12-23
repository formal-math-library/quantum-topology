import Canon.Lemmas.Khovanov.DegreeVanishing
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.Khovanov.RationalCoefficients
import Canon.Lemmas.Khovanov.JonesStateSum
import Canon.Lemmas.LinkPoly.JonesAtOne
import Canon.Lemmas.LinkPoly.JonesSkein

/-!
# Khovanov homology does not vanish, and its diagonals are bounded

The graded Euler characteristic of Khovanov homology, evaluated at `q = -1`, is
`(-2) ^ (number of components)`, so some group is nonzero, over `ℚ` and hence over `ℤ`.  The
nonzero groups sit in the finitely many bidegrees of enhanced states, so the set of the values
`j - i` over the nonzero groups `H^{i,j}` is finite, in particular bounded below.

## Main results

* `KhovanovB.exists_nontrivial_homology`: some integral group is nonzero.
* `KhovanovB.finite_setOf_diagonal_homology`: finitely many diagonals `j - i` occur.
-/

namespace KhovanovB

open Diagram LaurentPolynomial Module

/-- The graded Euler characteristic of the rational Khovanov homology of a diagram is not zero:
at `q = -1` it is `(-2) ^ (number of components)`. -/
theorem finsum_negOnePow_finrank_homology_ne_zero (D : PD) (o : D.Orientation) :
    ∑ᶠ p : ℤ × ℤ, ((p.1.negOnePow : ℤ) * (finrank ℚ (homology ℚ D o p.1 p.2) : ℤ)) •
        (T p.2 : ℤ[T;T⁻¹]) ≠ 0 := by
  rcases Nat.eq_zero_or_pos D.numComponentsB with h0 | hc
  · rw [finsum_negOnePow_finrank_homology_eq_one ℚ D.isPlanar o h0]
    exact one_ne_zero
  · intro h
    rw [finsum_negOnePow_finrank_homology_eq_jones ℚ D.isPlanar o hc] at h
    have h' := congrArg (eval₂ (RingHom.id ℤ) (-1 : ℤˣ)) h
    let ψ : ℤ[T;T⁻¹] →+* ℤ :=
      (eval₂ (RingHom.id ℤ) (-1 : ℤˣ)).comp (eval₂ C (-(isUnit_T (R := ℤ) 1).unit))
    have hψ : ψ (LinkPoly.jones D o) = LinkPoly.jonesAt (1 : ℤˣ) D o := by
      have hu : Units.map (eval₂ (RingHom.id ℤ) (-1 : ℤˣ) : ℤ[T;T⁻¹] →* ℤ)
          (-(isUnit_T (R := ℤ) 1).unit) = 1 := by
        ext
        simp
      have h1 := LinkPoly.eval₂_jones (C : ℤ →+* ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit) D o
      simp only [ψ, RingHom.comp_apply, h1]
      rw [LinkPoly.map_jonesAt, hu]
    rw [map_mul, map_zero] at h'
    have h2 : eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (T 1 + T (-1) : ℤ[T;T⁻¹]) = -2 := by
      simp
    rw [h2] at h'
    change (-2 : ℤ) * ψ (LinkPoly.jones D o) = 0 at h'
    rw [hψ, LinkPoly.jonesAt_one D o hc] at h'
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)) h'

/-- Some integral Khovanov homology group of every oriented diagram is nonzero. -/
theorem exists_nontrivial_homology (D : PD) (o : D.Orientation) :
    ∃ i j : ℤ, Nontrivial (homology ℤ D o i j) := by
  by_contra h
  simp only [not_exists, not_nontrivial_iff_subsingleton] at h
  refine finsum_negOnePow_finrank_homology_ne_zero D o (finsum_eq_zero_of_forall_eq_zero ?_)
  intro p
  have := h p.1 p.2
  obtain ⟨e⟩ := nonempty_rat_tensor_homology_linearEquiv D o p.1 p.2
  have : Subsingleton (homology ℚ D o p.1 p.2) := e.symm.toEquiv.subsingleton
  rw [finrank_zero_of_subsingleton]
  simp

/-- The nonzero Khovanov homology groups `H^{i,j}` of an oriented diagram, over any ring, take
only finitely many values of `j - i`. -/
theorem finite_setOf_diagonal_homology (R : Type*) [CommRing R] (D : PD) (o : D.Orientation) :
    {k : ℤ | ∃ i j : ℤ, j - i = k ∧ Nontrivial (homology R D o i j)}.Finite := by
  refine (Set.finite_range fun x : EnhancedState D => x.qDegree - x.height +
    ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card -
      (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ)).subset ?_
  rintro k ⟨i, j, rfl, hnt⟩
  by_contra hk
  have : Subsingleton (homology R D o i j) := by
    refine subsingleton_bracketHomology_of_degrees R D _ _ fun x hx => hk ⟨x, ?_⟩
    obtain ⟨hi, hj⟩ := hx
    dsimp only
    omega
  exact false_of_nontrivial_of_subsingleton (homology R D o i j)

end KhovanovB

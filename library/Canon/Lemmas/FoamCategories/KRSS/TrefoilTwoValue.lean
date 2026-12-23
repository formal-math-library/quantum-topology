import Canon.Lemmas.FoamCategories.KRSS.ColouredValues
import Canon.Lemmas.FoamCategories.KRSS.MonomialIndependence
import Canon.Lemmas.FoamCategories.KRSS.TrefoilTwo

/-!
# The value of the trefoil in the colour two

The Poincaré polynomials of the coloured homology of the word `σ ^ 3` have in the colour two the
monomial `a⁻⁴ q⁻⁸`: they differ from every Laurent polynomial without it, so from the square of
the value in the colour one and from polynomials with the exponents of `q` of the exterior
colouring.

## Main results

* `FoamCat.exists_superpolynomial_rightTrefoil_two`.
-/

noncomputable section

namespace FoamCat

open Soergel KnotsQuivers

/-- In the colour two the Poincaré polynomial of the word `σ ^ 3` has the monomials of its four
classes. -/
theorem finsum_colouredMonomial_trefoilTwo_ne {K : (l : ℕ) → BimoduleComplex ℚ l}
    (hK : IsSymmetrizerFamily K) {s : Finset (ℤ × ℤ × ℤ)}
    (hs : ∃ y ∈ [((-4 : ℤ), (4 : ℤ), (-4 : ℤ)), (-4, -2, -2), (-4, -4, -2), (-4, -8, 0)], y ∉ s)
    (d : ℤ × ℤ × ℤ → ℤ) :
    (∑ᶠ x : ℤ × ℤ × ℤ, Module.finrank ℚ (ReducedBlockHomology (colouredComplex K 2
        (List.replicate 3 ((0 : Fin (2 - 1)), true))) 2 x.1 x.2.1 x.2.2) •
          colouredMonomial 2 3 2 x.1 x.2.1 x.2.2) ≠
      ∑ y ∈ s, d y • laurentMonomial y := by
  obtain ⟨h1, h2⟩ := finite_reducedBlockHomology_cable hK (r := 2) one_le_two (n := 2) one_le_two
    (List.replicate 3 ((0 : Fin (2 - 1)), true)) (by decide)
  obtain ⟨y, hy, hys⟩ := hs
  have key : ∀ x : ℤ × ℤ, x ∈ [((-14 : ℤ), (14 : ℤ)), (-8, 10), (-6, 8), (-2, 6)] →
      Module.finrank ℚ (ReducedBlockHomology (colouredComplex K 2
        (List.replicate 3 ((0 : Fin (2 - 1)), true))) 2 x.1 0 x.2) ≠ 0 := fun x hx => by
    have := h1 x.1 0 x.2
    have := nontrivial_trefoilTwo hK hx
    exact (Module.finrank_pos (R := ℚ)).ne'
  have hc : {x : ℤ × ℤ × ℤ | Module.finrank ℚ (ReducedBlockHomology (colouredComplex K 2
      (List.replicate 3 ((0 : Fin (2 - 1)), true))) 2 x.1 x.2.1 x.2.2) ≠ 0}.Finite :=
    h2.subset fun x hx => Module.nontrivial_of_finrank_pos (R := ℚ) (Nat.pos_of_ne_zero hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact finsum_colouredMonomial_ne_sum 2 3 2 hc (x₀ := (-14, 0, 14))
      (key (-14, 14) (by decide)) hys d
  · exact finsum_colouredMonomial_ne_sum 2 3 2 hc (x₀ := (-8, 0, 10))
      (key (-8, 10) (by decide)) hys d
  · exact finsum_colouredMonomial_ne_sum 2 3 2 hc (x₀ := (-6, 0, 8))
      (key (-6, 8) (by decide)) hys d
  · exact finsum_colouredMonomial_ne_sum 2 3 2 hc (x₀ := (-2, 0, 6))
      (key (-2, 6) (by decide)) hys d

/-- The right-handed trefoil has Poincaré polynomials of coloured homology whose value in the
colour two is no Laurent polynomial without the monomial `a⁻⁴ q⁻⁸`. -/
theorem exists_superpolynomial_rightTrefoil_two :
    ∃ P, IsReducedSymmetricSuperpolynomial Knot.rightTrefoil P ∧
      ∀ (s : Finset (ℤ × ℤ × ℤ)) (d : ℤ × ℤ × ℤ → ℤ), ((-4 : ℤ), (-8 : ℤ), (0 : ℤ)) ∉ s →
        P 2 ≠ ∑ y ∈ s, d y • laurentMonomial y := by
  obtain ⟨S, hS, -⟩ := exists_isSymmetrizerFamily ℚ
  set w : List (Fin (2 - 1) × Bool) := List.replicate 3 (0, true)
  have hL : Braid.IsClosure (Braid.BraidGroup.mk 2 (FreeGroup.mk w)) Knot.rightTrefoil := by
    rw [Braid.BraidGroup.mk_mk_replicate_true]
    exact Braid.ClosedBraid.isClosure_rightTrefoil
  have he : Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum 2 (Braid.BraidGroup.mk 2 (FreeGroup.mk w))) = 3 := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]
    rfl
  refine ⟨fun r => if r = 0 then 1 else ∑ᶠ x : ℤ × ℤ × ℤ,
    Module.finrank ℚ (ReducedBlockHomology (colouredComplex S r w) r x.1 x.2.1 x.2.2) •
      colouredMonomial 2 (Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2
        (Braid.BraidGroup.mk 2 (FreeGroup.mk w)))) r x.1 x.2.1 x.2.2,
    isReducedSymmetricSuperpolynomial_of_isClosure hS w hL (if_pos rfl)
      fun r hr => if_neg (by omega), fun s d hs => ?_⟩
  simp only [if_neg two_ne_zero, he]
  exact finsum_colouredMonomial_trefoilTwo_ne hS ⟨_, by simp, hs⟩ d

end FoamCat

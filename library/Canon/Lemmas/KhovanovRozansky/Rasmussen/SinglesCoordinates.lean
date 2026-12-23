import Canon.Lemmas.KhovanovRozansky.Rasmussen.KoszulExterior
import Canon.Lemmas.KhovanovRozansky.Cube

/-!
# Exterior coordinates on a tensor product of factorizations of rank one

The tensor product of a list of graded factorizations, each placed in cohomological degree zero
and each with coordinates of rank one, is split with one summand in degree zero
(`KhovanovRozansky.complex.exists_splitting_singles`).  Here that summand gets exterior
coordinates: the pairs are those of the factors, in the order of the list, and the grading shift
is the sum of the shifts of the factors
(`KhovanovRozansky.complex.exists_splitting_singles_coord`).
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

open Rasmussen

namespace complex

variable {ι : Type} {n : ℕ}

/-- C-SINGLES.  The tensor product of complexes concentrated in degree zero, of factorizations
with coordinates of rank one, is split with one summand in degree zero, which has exterior
coordinates for the pairs of the factors. -/
theorem exists_splitting_singles_coord :
    ∀ (T₀ : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w))
      (a₀ b₀ : Fin T₀.length → MvPolynomial ι ℚ) (c₀ s₀ : Fin T₀.length → ℤ),
      (∀ q : Fin T₀.length, Nonempty (RankOneCoord (T₀.get q).2 (a₀ q) (b₀ q) (c₀ q) (s₀ q))) →
      ∃ S : Splitting (Piece.tensorList (T₀.map fun q => Piece.ofFactorization q.2)).2
          (Fin 0 → Bool),
        (∀ t, S.deg t = 0) ∧ ∀ t, Nonempty (ExteriorCoord (S.obj t) a₀ b₀ c₀ (∑ q, s₀ q))
  | [], a₀, b₀, c₀, s₀, _ => by
    refine ⟨(Splitting.single _ 0).reindex zeroEquiv, fun _ => rfl, fun _ => ?_⟩
    show Nonempty (ExteriorCoord
      (GradedFactorization.zeroDifferential ι n Unit (fun _ => 0) fun _ => 0) a₀ b₀ c₀
      (∑ q : Fin 0, s₀ q))
    rw [Fin.sum_univ_zero]
    exact ⟨ExteriorCoord.unit a₀ b₀ c₀⟩
  | [q], a₀, b₀, c₀, s₀, h => by
    refine ⟨(Splitting.single q.2 0).reindex zeroEquiv, fun _ => rfl, fun _ => ?_⟩
    obtain ⟨R⟩ := h 0
    have C := RankOneCoord.single (M₀ := q.2) R (Fin.tail a₀) (Fin.tail b₀) (Fin.tail c₀)
    rw [Fin.cons_self_tail, Fin.cons_self_tail, Fin.cons_self_tail] at C
    show Nonempty (ExteriorCoord q.2 a₀ b₀ c₀ (∑ i : Fin 1, s₀ i))
    rw [Fin.sum_univ_one]
    exact ⟨C⟩
  | q :: q' :: T, a₀, b₀, c₀, s₀, h => by
    obtain ⟨S', hdeg, hobj⟩ := exists_splitting_singles_coord (q' :: T) (Fin.tail a₀)
      (Fin.tail b₀) (Fin.tail c₀) (Fin.tail s₀) fun i => h i.succ
    refine ⟨((Splitting.single q.2 0).tensor S').reindex unitConsEquiv, fun t => ?_,
      fun t => ?_⟩
    · show (0 : ℤ) + S'.deg t = 0
      rw [hdeg, add_zero]
    · obtain ⟨R⟩ := h 0
      obtain ⟨C'⟩ := hobj t
      have C := RankOneCoord.cons (M₀ := q.2) R C'
      rw [Fin.cons_self_tail, Fin.cons_self_tail, Fin.cons_self_tail] at C
      show Nonempty (ExteriorCoord (q.2.tensor (S'.obj t)) a₀ b₀ c₀
        (∑ i : Fin ((q' :: T).length + 1), s₀ i))
      rw [Fin.sum_univ_succ]
      exact ⟨C⟩

end complex

end KhovanovRozansky

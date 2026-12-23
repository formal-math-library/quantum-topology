/-
The square circle as one step after the empty web.
-/
import Canon.LinkPoly.FoamEvaluation.MembraneData
import Canon.Lemmas.LinkPoly.FoamEvaluation.SquareCircle

/-!
# The cup on a square circle

* `GlFoam.Witness.isSquareStep_squareCircle`: the square circle has one more unit of flow around
  its square than the empty web.
-/

namespace GlFoam.Witness

/-- The flow of the square circle. -/
theorem squareCircle_netFlow (p q : ℝ × ℝ) :
    squareCircle.netFlow p q =
      ((Finset.univ.filter fun j : Fin 4 => squareCorner j = p ∧ squareCorner (j + 1) = q).card : ℤ) -
        (Finset.univ.filter fun j : Fin 4 =>
          squareCorner j = q ∧ squareCorner (j + 1) = p).card := by
  classical
  simp only [PlaneWeb.netFlow, squareCircle, Nat.cast_one, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  congr 4

/-- The empty web has no flow. -/
theorem empty_netFlow (p q : ℝ × ℝ) : PlaneWeb.empty.netFlow p q = 0 := by
  have : IsEmpty (Fin PlaneWeb.empty.numEdges) := ⟨fun e => e.elim0⟩
  simp [PlaneWeb.netFlow, Finset.univ_eq_empty]

/-- The corners of the square are distinct. -/
theorem squareCorner_injective : Function.Injective squareCorner := fun i j => by
  fin_cases i <;> fin_cases j <;> simp [squareCorner, Prod.ext_iff]

/-- The square circle is one step after the empty web. -/
theorem isSquareStep_squareCircle : IsSquareStep PlaneWeb.empty squareCircle squareCorner where
  convex := .inl fun j => by fin_cases j <;> simp [det2, squareCorner]
  step p q := by
    rw [squareCircle_netFlow, empty_netFlow, zero_add]
  meet x y := by
    rcases x with x | x
    · exact x.elim0
    rcases y with y | y
    · exact y.elim0
    by_cases h : x = y
    · exact .inl ⟨by rw [h], by rw [h]⟩
    · exact .inr (squareCircle.meet x y h)
  not_against x y := by
    rcases x with x | x
    · exact x.elim0
    rcases y with y | y
    · exact y.elim0
    change Fin 4 at x y
    show ¬ (squareCorner x = squareCorner (y + 1) ∧ squareCorner (x + 1) = squareCorner y)
    rintro ⟨h, h'⟩
    exact (by decide : ∀ a b : Fin 4, a = b + 1 → a + 1 = b → False) x y
      (squareCorner_injective h) (squareCorner_injective h')
  quad x := by
    rcases x with x | x
    · exact x.elim0
    exact .inl ⟨x, rfl⟩
  valence p := by
    by_cases hp : p ∈ Set.range squareCorner
    · refine le_trans (Set.ncard_le_ncard (t := Set.range squareCorner \ {p}) ?_
        ((Set.finite_range _).sdiff)) ?_
      · rintro q ⟨x | x, h⟩
        · exact x.elim0
        refine ⟨?_, ?_⟩
        · rcases h with ⟨-, rfl⟩ | ⟨rfl, -⟩
          · exact ⟨(show Fin 4 from x) + 1, rfl⟩
          · exact ⟨(show Fin 4 from x), rfl⟩
        · rintro (rfl : q = p)
          rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
          · exact squareCircle.tail_ne_head x (h.trans h'.symm)
          · exact squareCircle.tail_ne_head x (h.trans h'.symm)
      · rw [Set.ncard_sdiff_singleton_of_mem hp, Set.ncard_range_of_injective squareCorner_injective,
          Nat.card_eq_fintype_card, Fintype.card_fin]
    · refine le_of_eq_of_le ((congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 ?_)).trans
        (Set.ncard_empty _)) (Nat.zero_le _)
      rintro q ⟨x | x, h⟩
      · exact x.elim0
      rcases h with ⟨h, -⟩ | ⟨-, h⟩
      · exact hp ⟨(show Fin 4 from x), h⟩
      · exact hp ⟨(show Fin 4 from x) + 1, h⟩

end GlFoam.Witness

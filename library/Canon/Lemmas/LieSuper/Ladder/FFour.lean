import Canon.Lemmas.LieSuper.Ladder.FFourData
import Canon.Lemmas.LieSuper.Ladder.Model
import Canon.Lemmas.LieSuper.Ladder.PlaneTable

/-!
# The ladder value of the Lie superalgebra `F(4)`

The ladder operator with three rungs of a Lie superalgebra isomorphic to `F(4)` has the value
`7 / 3 * t ^ 3`, where `2 t` is the ratio of the Killing form to the metrizing form.  The value is
computed in the model `LieSuperalgebraB.fFour` with its form
`4 tr(A A') - 3 tr(X X') + 24 (⟨s₁, t₂⟩ - ⟨s₂, t₁⟩)`: the list program of
`Canon.Lemmas.LieSuper.Ladder.Table` runs in the kernel on the tables of
`Canon.Lemmas.LieSuper.Ladder.FFourData` and gives `-4032` for the coordinate at `h` of the ladder
operator of `ad e` at `f`, and `-8` for the Killing form of `h` with itself.  Hence `t = -1 / 2` and
the value is `-4032 / 24 ^ 3 = 7 / 3 * (-1 / 2) ^ 3`.  It is carried to any isomorphic Lie
superalgebra with any metrizing form by `LieSuperalgebraB.HasLadderValue.exists_of_isIsomorphic`.

## Main results

* `LieSuperalgebraB.IsFFour.exists_hasLadderValue`: the ladder value `7 / 3 * t ^ 3` of `F(4)`.
-/

namespace LieSuperalgebraB

open LadderTable PlaneTable FFourData LieAlgebra.Orthogonal

/-- The list program on the tables of `F(4)`: the coordinate at `h` of the ladder operator with
three rungs of `ad e` at `f` is `-4032`, up to the factor of the dual vectors. -/
theorem FFourData.ladderCoord_eq :
    ladderCoord (3 + 21 + (8 + 8)) (planeTable 21 8 bracketList actList pairList (-3))
      (planeDual 21 8 dualList 6 3 1) (fun i => decide (3 + 21 ≤ i)) 3 0 1 2 = -4032 := by
  decide +kernel

/-- The list program on the tables of `F(4)`: the Killing form of `h` with itself is `-8`. -/
theorem FFourData.killing_two_two :
    killing (3 + 21 + (8 + 8)) (planeTable 21 8 bracketList actList pairList (-3))
      (fun i => decide (3 + 21 ≤ i)) 2 2 = -8 := by
  decide +kernel

variable {K : Type*} [Field K]

/-- **The model computation for `F(4)`.** In the model `fFour` with the form
`4 tr(A A') - 3 tr(X X') + 24 (⟨s₁, t₂⟩ - ⟨s₂, t₁⟩)`, over an algebraically closed field of
characteristic zero, the Killing form is `2 t` times the form for `t = -1 / 2`, and the ladder
operator with three rungs has the value `7 / 3 * t ^ 3`. -/
theorem fFour_hasLadderValue [IsAlgClosed K] [CharZero K] :
    (∀ x y, (fFour K).supertrace ((fFour K).bracket x ∘ₗ (fFour K).bracket y) =
        2 * (-1 / 2 : K) * pairingForm (planeEvenForm 4 (-3) (traceFormOn (so (Fin 7) K)))
          (planeOddForm 24 (dotProductBilin K K)) x y) ∧
      (fFour K).HasLadderValue (pairingForm (planeEvenForm 4 (-3) (traceFormOn (so (Fin 7) K)))
        (planeOddForm 24 (dotProductBilin K K))) 3 (7 / 3 * (-1 / 2 : K) ^ 3) := by
  obtain ⟨t, ht, h4, hv⟩ := exists_hasLadderValue_planeExtension (ρ := spinAct K)
    (B := dotProductBilin K K) (Φ := spinPair K) (c := -3) (soSevenBasis K)
    (Pi.basisFun K (Fin 8)) spinAct_lie (fun s t => dotProduct_comm s t) dotProduct_spinAct
    spinPair_antisymm lie_spinPair spinAct_spinPair_add (α := 4) (β := -3) (δ' := 24) (μ := 24)
    (traceFormOn (so (Fin 7) K)) bracketList actList pairList (-3) dualList 6 3 1
    fFour_isMetrized (fFour_isSimple K) (by norm_num) (by norm_num) (lie_soSevenBasis K)
    (spinAct_soSevenBasis K) (spinPair_basisFun K) (dotProductBilin_basisFun K)
    (traceFormOn_soSevenBasis K) (by norm_num) (by norm_num) (by norm_num) 3 (-4032)
    ladderCoord_eq
  rw [killing_two_two] at h4
  have e : t = -1 / 2 := by
    push_cast at h4
    linear_combination (1 / 16 : K) * h4
  subst e
  refine ⟨ht, ?_⟩
  have e3 : (7 / 3 * (-1 / 2 : K) ^ 3) = (-1) ^ (3 + 1) * (24 : K)⁻¹ ^ 3 * ((-4032 : ℤ) : K) := by
    push_cast
    norm_num
  rw [e3]
  exact hv

variable {L : Type*} [AddCommGroup L] [Module K L] {g : LieSuperalgebraB K L}
  {B : LinearMap.BilinForm K L}

/-- **The ladder value of `F(4)`.** A simple Lie superalgebra isomorphic to `F(4)` over an
algebraically closed field of characteristic zero, with any form `B` that metrizes it, has Killing
form `2 t B` for a scalar `t`, and its ladder operator with three rungs has the value
`7 / 3 * t ^ 3`. -/
theorem IsFFour.exists_hasLadderValue [IsAlgClosed K] [CharZero K] [FiniteDimensional K L]
    (hg : g.IsFFour) (hs : g.IsSimple) (h : g.IsMetrized B) :
    ∃ t : K, (∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * t * B x y) ∧
      g.HasLadderValue B 3 (7 / 3 * t ^ 3) :=
  HasLadderValue.exists_of_isIsomorphic fFour_isMetrized fFour_hasLadderValue.1
    fFour_hasLadderValue.2 (IsSubquotientOf.isIsomorphic (fFour_isFFour K) hg) hs h

end LieSuperalgebraB

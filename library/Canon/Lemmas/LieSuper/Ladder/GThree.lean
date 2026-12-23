import Canon.Lemmas.LieSuper.Ladder.GThreeData
import Canon.Lemmas.LieSuper.Ladder.Model

/-!
# The ladder value `x_3` of the Lie superalgebra `G(3)`

For a Lie superalgebra `g` of type `G(3)`, simple and metrized by `B` over an algebraically
closed field of characteristic zero, with Killing form `2 t B`, the ladder operator with three
rungs has the value `4 t³`.  The computation is done in the model `LieSuperalgebraB.gThree` by
the list programs of `Canon.Lemmas.LieSuper.Ladder.Table` on the tables of
`Canon.Lemmas.LieSuper.Ladder.GThreeData`, and carried to `g` by an isomorphism.
-/

namespace LieSuperalgebraB

open LadderTable PlaneTable GThreeTable

/-- The list program on the tables of `G(3)`: the coordinate at `h` of the ladder operator with
three rungs of `ad e` at `f` is `-6912`, up to the factor of the dual vectors. -/
theorem gThree_ladderCoord :
    ladderCoord (3 + 14 + (7 + 7)) (planeTable 14 7 gTwoLieTable gTwoActTable gTwoPairTable (-4))
      (planeDual 14 7 gTwoDualTable 8 4 1) (fun i => decide (3 + 14 ≤ i)) 3 0 1 2 = -6912 := by
  decide +kernel

/-- The Killing form of `h` with itself in `G(3)`, from the table. -/
theorem gThree_killing :
    killing (3 + 14 + (7 + 7)) (planeTable 14 7 gTwoLieTable gTwoActTable gTwoPairTable (-4))
      (fun i => decide (3 + 14 ≤ i)) 2 2 = -6 := by
  decide +kernel

section Model

attribute [local instance] LieRing.ofAssociativeRing

variable (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]

/-- **The ladder value `x_3` of the model of `G(3)`.** For the form
`3 tr(A A') - 2 tr(X X') + 24 (⟨s₁, t₂⟩ - ⟨s₂, t₁⟩)` of `gThree`, the Killing form is `2 t`
times the form and the ladder operator with three rungs has the value `4 t³` (with
`t = -1/2`). -/
theorem gThree_exists_hasLadderValue :
    ∃ t : K, (∀ x y, (gThree K).supertrace ((gThree K).bracket x ∘ₗ (gThree K).bracket y) =
        2 * t * pairingForm (planeEvenForm 3 (-2) (traceFormOn (gTwo K)))
          (planeOddForm 24 (dotProductBilin K K)) x y) ∧
      (gThree K).HasLadderValue (pairingForm (planeEvenForm 3 (-2) (traceFormOn (gTwo K)))
        (planeOddForm 24 (dotProductBilin K K))) 3 (4 * t ^ 3) := by
  obtain ⟨t, ht, h4, hv⟩ := exists_hasLadderValue_planeExtension (gTwoBas K)
    (Pi.basisFun K (Fin 7)) gTwoAct_lie (fun s t => dotProduct_comm s t) dotProduct_gTwoAct
    gTwoPair_antisymm lie_gTwoPair gTwoAct_gTwoPair_add (μ := 24) (traceFormOn (gTwo K))
    gTwoLieTable gTwoActTable gTwoPairTable (-4) gTwoDualTable 8 4 1
    (gThree_isMetrized (F := K)) (gThree_isSimple K) (by norm_num) (by norm_num)
    (gTwoBas_lie K) (gTwoAct_gTwoBas K) (gTwoPair_basisFun K) (dotProduct_basisFun K)
    (traceFormOn_gTwoBas K) (by norm_num) (by norm_num) (by norm_num) 3 (-6912)
    gThree_ladderCoord
  rw [gThree_killing] at h4
  have ht2 : t = -1 / 2 := by
    have h5 : (4 : K) * 3 * t = -6 := by exact_mod_cast h4
    linear_combination h5 / 12
  refine ⟨t, ht, ?_⟩
  have hval : ((-1 : K) ^ (3 + 1) * (24 : K)⁻¹ ^ 3 * ((-6912 : ℤ) : K)) = 4 * t ^ 3 := by
    rw [ht2]
    norm_num
  rw [← hval]
  exact hv

end Model

section Main

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- **The ladder value `x_3` of `G(3)`.** Let `g` be a Lie superalgebra of type `G(3)`, simple
and metrized by `B`, over an algebraically closed field of characteristic zero. Then the
Killing form of `g` is `2 t B` for a scalar `t`, and the ladder operator with three rungs has
the value `4 t³`. -/
theorem IsGThree.exists_hasLadderValue [IsAlgClosed K] [CharZero K] [FiniteDimensional K L]
    (hg : g.IsGThree) (hs : g.IsSimple) (h : g.IsMetrized B) :
    ∃ t : K, (∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * t * B x y) ∧
      g.HasLadderValue B 3 (4 * t ^ 3) := by
  obtain ⟨t₀, ht₀, hv₀⟩ := gThree_exists_hasLadderValue K
  exact HasLadderValue.exists_of_isIsomorphic gThree_isMetrized ht₀ hv₀
    ((gThree_isGThree K).isIsomorphic hg) hs h

end Main

end LieSuperalgebraB

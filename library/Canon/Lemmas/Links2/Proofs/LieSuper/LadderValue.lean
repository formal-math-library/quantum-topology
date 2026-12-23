import Canon.Lemmas.LieSuper.Ladder.Vanishing

/-!
# Ladder values are values of the character of Vogel's algebra

The proofs compute the character of a simple Lie superalgebra at Vogel's element `x_k` from one
value of a ladder operator with `k` rungs.  This value is the official character at `x_k`.

## Main results

* `Published2.Links.LadderValue.hasLadderValue_iff`
-/

open Jacobi LieSuperalgebraB

namespace Published2.Links.LadderValue

/-- **Ladder values are values of the character.**  For a simple Lie superalgebra `g` of finite
dimension over an algebraically closed field of characteristic zero, metrized by `B`, the scalar `c`
is the ladder value for `k` rungs exactly if the official character of `g` sends Vogel's element
`x_k` to `c`. -/
theorem hasLadderValue_iff {K L : Type*} [Field K] [IsAlgClosed K] [Algebra ℚ K] [AddCommGroup L]
    [Module K L] [FiniteDimensional K L] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
    (h : g.IsMetrized B) (hs : g.IsSimple) (k : ℕ) (c : K) :
    g.HasLadderValue B k c ↔ g.vogelCharacter B ⟨vogelX k, vogelX_mem_lambda k⟩ = c := by
  refine ⟨fun hc => hc.vogelCharacter_X h hs, ?_⟩
  rintro rfl
  obtain ⟨n, ⟨w⟩⟩ := g.nonempty_homogeneousBasis
  obtain ⟨z, y, hz, hzy⟩ := hs.exists_mem_part_zero_bracket_ne_zero
  obtain ⟨c, hc⟩ := exists_diagramTensor_val_eq_smul_tripod_of_isSimple h hs w (Lambda.X k)
  have hl : g.HasLadderValue B k c := ⟨n, w, z, y, hz, hzy,
    ladderOp_bracket_eq_smul_of_diagramTensor h w
      (fun a => (diagramTensor_vogelX h w k a).symm.trans (congrFun hc a)) hz y⟩
  exact (hl.vogelCharacter_X h hs).symm ▸ hl

end Published2.Links.LadderValue

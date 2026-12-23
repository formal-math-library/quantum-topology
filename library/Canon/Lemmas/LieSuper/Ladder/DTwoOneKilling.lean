import Canon.Lemmas.LieSuper.Ladder.DTwoOneCoord
import Canon.Lemmas.LieSuper.Supertrace
import Canon.Lemmas.LieSuper.SuperMatrix

/-!
# The Killing form of `D(2,1;α)` vanishes

The supertrace of `ad x ∘ ad y` on the Lie superalgebra `LieSuperalgebraB.dTwoOne σ₁ σ₂ σ₃` is
zero for all `x` and `y`: in the coordinates of `LieSuperalgebraB.dTwoOneCoord` it is a multiple
of `σ₁ + σ₂ + σ₃`. Hence the same holds on every Lie superalgebra isomorphic to `D(2,1;α)`.

## Main results

* `LieSuperalgebraB.dTwoOne_supertrace_bracket_comp_bracket`: the Killing form of
  `dTwoOne σ₁ σ₂ σ₃` is zero.
* `LieSuperalgebraB.IsDTwoOneAlpha.supertrace_bracket_comp_bracket`: the Killing form of a Lie
  superalgebra isomorphic to `D(2,1;α)` is zero.
-/

namespace LieSuperalgebraB

variable {R : Type*} [CommRing R]

/-- A sum over `Fin 17`, written out. -/
theorem sum_fin_seventeen {M : Type*} [AddCommMonoid M] (f : Fin 17 → M) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 +
      (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + f 16))))))))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

/-- The supertrace of an endomorphism of `dTwoOne σ₁ σ₂ σ₃` in coordinates: the sum of the
diagonal coefficients at the nine even basis vectors minus the sum of those at the eight odd
ones. -/
theorem dTwoOne_supertrace_eq (σ₁ σ₂ σ₃ : R) (hσ : σ₁ + σ₂ + σ₃ = 0)
    (f : Module.End R (dTwoOneSubmodule R)) :
    (dTwoOne σ₁ σ₂ σ₃ hσ).supertrace f =
      ∑ i : Fin 17, (-1 : R) ^ (if i.val < 9 then (0 : ZMod 2) else 1).val *
        dTwoOneCoord R (f ((dTwoOneCoord R).symm (Pi.single i 1))) i := by
  rw [LieSuper.supertrace_eq_matrix_supertrace _ _ (dTwoOneBasis σ₁ σ₂ σ₃ hσ).basis
    (dTwoOneBasis σ₁ σ₂ σ₃ hσ).degree (dTwoOneBasis σ₁ σ₂ σ₃ hσ).mem_part, Matrix.supertrace_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.toMatrix_apply, dTwoOneBasis_repr, dTwoOneBasis_basis, dTwoOneBasis_degree]

set_option maxHeartbeats 1000000 in
/-- The Killing form of `D(2,1;α)` in coordinates: the supertrace of the product of two brackets
vanishes identically. -/
theorem sum_dTwoOneBracketCoord_dTwoOneBracketCoord (σ₁ σ₂ : R) (u v : Fin 17 → R) :
    ∑ i : Fin 17, (-1 : R) ^ (if i.val < 9 then (0 : ZMod 2) else 1).val *
      dTwoOneBracketCoord σ₁ σ₂ (-σ₁ - σ₂) u
        (dTwoOneBracketCoord σ₁ σ₂ (-σ₁ - σ₂) v (Pi.single i 1)) i = 0 := by
  rw [sum_fin_seventeen]
  have v1 : (1 : ZMod 2).val = 1 := rfl
  simp [dTwoOneBracketCoord, v1]
  ring

/-- The Killing form of `dTwoOne σ₁ σ₂ σ₃` is zero. -/
theorem dTwoOne_supertrace_bracket_comp_bracket (σ₁ σ₂ σ₃ : R) (hσ : σ₁ + σ₂ + σ₃ = 0)
    (x y : dTwoOneSubmodule R) :
    (dTwoOne σ₁ σ₂ σ₃ hσ).supertrace
      ((dTwoOne σ₁ σ₂ σ₃ hσ).bracket x ∘ₗ (dTwoOne σ₁ σ₂ σ₃ hσ).bracket y) = 0 := by
  have e3 : σ₃ = -σ₁ - σ₂ := by linear_combination hσ
  subst e3
  rw [dTwoOne_supertrace_eq]
  simp only [LinearMap.comp_apply, dTwoOneCoord_bracket, LinearEquiv.apply_symm_apply]
  exact sum_dTwoOneBracketCoord_dTwoOneBracketCoord σ₁ σ₂ _ _

/-! ### Transport along an isomorphism -/

section Transport

variable {L : Type*} {L' : Type*} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
  {g : LieSuperalgebraB R L} {g' : LieSuperalgebraB R L'}

/-- The supertrace is invariant under conjugation by a linear equivalence that preserves the
degrees. -/
theorem supertrace_conj_of_equiv (e : L ≃ₗ[R] L')
    (hp : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ g'.part i) (f : Module.End R L) :
    g'.supertrace (e.conj f) = g.supertrace f := by
  have hP : LieSuper.parityOperator g'.part g'.isCompl =
      e.conj (LieSuper.parityOperator g.part g.isCompl) := by
    have h1 : LieSuper.parityOperator g'.part g'.isCompl ∘ₗ (e : L →ₗ[R] L') =
        (e : L →ₗ[R] L') ∘ₗ LieSuper.parityOperator g.part g.isCompl := by
      refine LieSuper.linearMap_ext_of_parts g.part g.isCompl fun i x hx => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LieSuper.parityOperator_apply_of_mem g'.part g'.isCompl (hp i x hx),
        LieSuper.parityOperator_apply_of_mem g.part g.isCompl hx, map_smul]
    ext y
    have h2 := LinearMap.congr_fun h1 (e.symm y)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] at h2
    rw [h2, LinearEquiv.conj_apply_apply]
  rw [LieSuper.supertrace_apply, LieSuper.supertrace_apply, hP, Module.End.mul_eq_comp,
    Module.End.mul_eq_comp, ← LinearEquiv.conj_comp, LinearMap.trace_conj']

/-- The Killing form is carried along an isomorphism of Lie superalgebras. -/
theorem supertrace_bracket_comp_bracket_of_equiv (e : L ≃ₗ[R] L')
    (hp : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ g'.part i)
    (hb : ∀ x y : L, e (g.bracket x y) = g'.bracket (e x) (e y)) (x y : L) :
    g'.supertrace (g'.bracket (e x) ∘ₗ g'.bracket (e y)) =
      g.supertrace (g.bracket x ∘ₗ g.bracket y) := by
  have hc : ∀ z : L, g'.bracket (e z) = e.conj (g.bracket z) := by
    intro z
    ext y'
    rw [LinearEquiv.conj_apply_apply, hb, LinearEquiv.apply_symm_apply]
  rw [hc, hc, ← LinearEquiv.conj_comp, supertrace_conj_of_equiv e hp]

/-- The Killing form of a Lie superalgebra isomorphic to `D(2,1;α)` is zero. -/
theorem IsDTwoOneAlpha.supertrace_bracket_comp_bracket {α : R} (hg : g.IsDTwoOneAlpha α)
    (x y : L) : g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0 := by
  have hσ : (1 + α) + (-1) + (-α) = (0 : R) := by ring
  obtain ⟨e, hp, hb⟩ := (dTwoOne_isSubquotientOf (1 + α) (-1) (-α) hσ).isIsomorphic hg
  rw [← e.apply_symm_apply x, ← e.apply_symm_apply y,
    supertrace_bracket_comp_bracket_of_equiv e hp hb]
  exact dTwoOne_supertrace_bracket_comp_bracket _ _ _ hσ _ _

end Transport

end LieSuperalgebraB

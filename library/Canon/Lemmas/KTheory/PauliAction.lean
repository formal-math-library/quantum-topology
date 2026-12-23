/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.EquivariantTrace
import Canon.Lemmas.KTheory.PauliMatrices

/-!
# Free modules of rank one with a character

Over an algebra `R` with an action of a group, the free modules of rank one on which the group
acts through `R` and a character are equivalent when an invertible element of `R` intertwines
the two actions.  For the action of the four-group on the `2 × 2` matrices by the Pauli
matrices, the Pauli matrices themselves are such elements.
-/

open Matrix

namespace KTheory

/-- The free modules of rank one with the characters `χ` and `χ'` are equivalent when an
invertible element `w` of the algebra satisfies `χ'(g) α_g(w) = χ(g) w` for all `g`. -/
theorem ofRep_characterRep_equivalent {G : Type*} [Group G] [TopologicalSpace G] {R : Type*}
    [Semiring R] [Algebra ℂ R] {α : G →* (R →ₐ[ℂ] R)} {χ χ' : G →* ℂ} (hχ : Continuous χ)
    (hχ' : Continuous χ') (w w' : R) (hw : w' * w = 1) (hw' : w * w' = 1)
    (h : ∀ g, χ' g • α g w = χ g • w) (h' : ∀ g, χ g • α g w' = χ' g • w') :
    (EquivariantIdempotent.ofRep α (characterRep χ) (continuous_characterRep hχ)).Equivalent
      (EquivariantIdempotent.ofRep α (characterRep χ') (continuous_characterRep hχ')) := by
  have key : ∀ (c d : ℂ) (a b : R), c • a = d • b →
      (Matrix.scalar (Fin 1) c).map (algebraMap ℂ R) * (Matrix.of fun _ _ => a) =
        (Matrix.of fun _ _ => b : Matrix (Fin 1) (Fin 1) R) *
          (Matrix.scalar (Fin 1) d).map (algebraMap ℂ R) := by
    intro c d a b hab
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Subsingleton.elim i 0, Subsingleton.elim j 0,
      if_true, ← Algebra.smul_def, ← Algebra.commutes, hab]
  have hone : ∀ a b : R, a * b = 1 →
      (Matrix.of fun _ _ => a : Matrix (Fin 1) (Fin 1) R) * (Matrix.of fun _ _ => b) = 1 := by
    intro a b hab
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, hab, Matrix.one_apply,
      Subsingleton.elim i j, if_true]
  refine EquivariantIdempotent.ofRep_equivalent _ _ (Matrix.of fun _ _ => w)
    (Matrix.of fun _ _ => w') (hone _ _ hw) (hone _ _ hw') (fun g => ?_) (fun g => ?_)
  · exact key _ _ _ _ (h g)
  · exact key _ _ _ _ (h' g)

end KTheory

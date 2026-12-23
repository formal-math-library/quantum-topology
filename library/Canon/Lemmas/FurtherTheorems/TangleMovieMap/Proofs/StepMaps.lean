import Canon.Lemmas.FurtherTheorems.TangleCobordism.Patching.Retimed
import Canon.FurtherTheorems.TangleMovieMap.Proofs

/-!
# The maps of one step

Every step of a movie of tangles has an assigned morphism in `K_w`, which is unique up to nonzero
rational factors: a step is a movie of a tangle cobordism, to which projective invariance applies.
So it does not matter which isomorphism is taken for a Reidemeister move.

## Main results

* `FurtherTheorems.TangleMovieMap.exists_isStepMap_and_smul_eq_smul`: there is an assigned morphism,
  and any two are proportional.
-/

open CategoryTheory FurtherTheorems.TangleMovie FurtherTheorems.TangleCobordism

namespace FurtherTheorems.TangleMovieMap

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {F G : Frame ε}

/-- **The maps of a step**: there is one, and any two are proportional. -/
theorem exists_isStepMap_and_smul_eq_smul (hn : 0 < n) (s : Step F G) :
    (∃ φ, IsStepMap n s φ) ∧ ∀ φ φ', IsStepMap n s φ → IsStepMap n s φ' →
      ∃ k l : ℤ, k ≠ 0 ∧ l ≠ 0 ∧ k • φ = l • φ' := by
  obtain ⟨S, hS⟩ := exists_presents s
  obtain ⟨⟨φ, -, hφ⟩, h⟩ := exists_isMap_and_smul_eq_smul_proved hn S _ hS
  have h' := fun φ φ' hφ hφ' => h _ φ φ' ⟨hS, hφ⟩ ⟨hS, hφ'⟩
  clear h
  obtain ⟨r, e, ψ, χ, ⟨rfl, rfl⟩, hχ, rfl⟩ := hφ
  rw [add_zero] at e
  generalize (S.parityShift, S.degreeShift n) = t at h' e
  subst e
  have key : ∀ {φ}, IsStepMap n s φ → Movie.IsComposite n (TangleCobordism.Step.movie s) φ :=
    fun {φ} hφ => ⟨0, add_zero _, _, φ, ⟨rfl, rfl⟩, hφ, (ShiftedHom.mk₀_id_comp 0 rfl φ).symm⟩
  exact ⟨⟨χ, hχ⟩, fun φ φ' hφ hφ' => h' φ φ' (key hφ) (key hφ')⟩

end FurtherTheorems.TangleMovieMap

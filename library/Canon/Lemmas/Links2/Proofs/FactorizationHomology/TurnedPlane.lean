/-
Turning one of several planes is turning a disc in the framed little discs operad.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Tame
import Canon.Published2.LittleDiscs
import Mathlib.Analysis.Complex.Isometry

/-!
# Turning one of several planes

The proofs of the theorems on factorization homology turn one of several planes by an angle and keep
the others.  On the unit discs of the planes this is the official operation that turns one disc.

## Main results

* `Published2.Links.FactorizationHomology.exists_embedding_eq_turnPlane`: the official operation.
-/

open FactorizationHomology.Bridge Published2.LittleDiscs

noncomputable section

namespace Published2.Links.FactorizationHomology

/-- Turning the plane `i` by the angle `θ` is, on the unit discs of the planes, the official
operation `c` of the framed little discs operad that turns the disc `i` by `θ` and no other disc. -/
theorem exists_embedding_eq_turnPlane {l : ℕ} (i : Fin l) (θ : ℝ) :
    ∃ c : Operation ℂ Circle (Fin l) (Fin l),
      (∀ j, c.slot j = some (j, ⟨1, 0, one_pos, by simp, fun _ => rfl⟩,
        Pi.mulSingle (M := fun _ => Circle) i (Circle.exp θ) j)) ∧
      ∀ j h (z : Metric.ball (0 : ℂ) 1), (c.embedding rotation (⟨j, h⟩, z)).1 =
        (turnPlane i θ).index j ∧
        ((c.embedding rotation (⟨j, h⟩, z)).2 : ℂ) = complexMap (turnPlane i θ) j z := by
  refine ⟨⟨_, fun j j' k d d' hj h h' => ?_⟩, fun _ => rfl, fun j _ z => ⟨rfl, ?_⟩⟩
  · exact (hj ((congrArg Prod.fst (Option.some.inj h)).trans
      (congrArg Prod.fst (Option.some.inj h')).symm)).elim
  · rw [complexMap_turnPlane]
    by_cases h : j = i
    · subst h
      simp [Operation.embedding]
    · simp [Operation.embedding, h]

end Published2.Links.FactorizationHomology

end

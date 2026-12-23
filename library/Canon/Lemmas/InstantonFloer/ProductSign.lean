/-
An unknown moved past an equation.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.InstantonFloer.JoinedBorders

/-!
# An unknown moved past an equation

The map from `ℝ` to zero has the index one.  An unknown and the equation that determines it, put in
front of its framing, reverse the orientation: the sign of a product of orientations is not that of
the joined framing.

## Main results

* `SingularInstanton.exists_relSign_stabilise_append`
-/

noncomputable section

namespace SingularInstanton

open FloerAnalysis.Orientation (stabilise relSign_stabilise_append)

/-- An empty border `b` and a framing `c` of one equation, for which a further unknown of `b`
reverses the orientation. -/
theorem exists_relSign_stabilise_append : ∃ b c : Border ℝ (Fin 0 → ℝ),
    (b.m = 0 ∧ c.m = 0) ∧
      (b.append c).IsFraming (fun _ => 0) (⊤ : Submodule ℝ ℝ) (⊤ : Submodule ℝ (Fin 0 → ℝ))
        Set.univ ∧
      relSign (fun _ => 0) ((⊤ : Submodule ℝ ℝ) : Set ℝ) (⊤ : Submodule ℝ (Fin 0 → ℝ)) Set.univ
        ((stabilise b 1).append c) (b.append c) = -1 := by
  let b : Border ℝ (Fin 0 → ℝ) := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
  let c : Border ℝ (Fin 0 → ℝ) := ⟨0, 1, Fin.elim0, fun u _ => u, 0⟩
  have hc : c.IsFraming (fun _ => 0) (⊤ : Submodule ℝ ℝ) (⊤ : Submodule ℝ (Fin 0 → ℝ))
      Set.univ := by
    refine ⟨fun j => j.elim0, fun _ => trivial, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
      fun f _ y => ⟨(y 0, Fin.elim0), ⟨trivial, Prod.ext (Subsingleton.elim _ _)
        (funext fun i => ?_)⟩, fun x hx => Prod.ext ?_ (Subsingleton.elim _ _)⟩⟩
    · simp [Border.extend, c, Border.Q, Border.M, Subsingleton.elim i 0]
    · have h := congrFun (congrArg Prod.snd hx.2) 0
      simpa [Border.extend, c, Border.Q, Border.M] using h
  rw [← Border.append_of_level_zero_left (b := b) ⟨rfl, rfl⟩ c] at hc
  refine ⟨b, c, ⟨rfl, rfl⟩, hc, ?_⟩
  rw [relSign_stabilise_append ⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩
    (Set.mem_univ _) hc]
  rfl

end SingularInstanton

end

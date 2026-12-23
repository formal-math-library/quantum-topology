/-
Free loops of three-by-three matrices of positive determinant.
-/
import Canon.Bridge.Proofs.Spin.Frames
import Canon.Lemmas.FundamentalGroup.RepresentsLoopHomotopic
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.RotationClass

/-!
# Loops of three-by-three matrices of positive determinant

The turns of the coordinate planes are conjugate to one another and to their inverses in the
connected group of matrices of positive determinant, so the turn of the first two coordinates
generates the fundamental group and has order at most two.  Every free loop is therefore
homotopic to a constant or to this turn.

## Main results

* `HandleCalculus.Wall.homotopic_const_or_rotationLoop`: the classification.
-/

open Set Function Matrix unitInterval

noncomputable section

namespace HandleCalculus.Wall

/-- **Loops of three-by-three matrices of positive determinant** are freely homotopic to a
constant or to the turn of the first two coordinates. -/
theorem homotopic_const_or_rotationLoop (L : C(Circle, ↥(DetPos (Fin 3)))) :
    L.Homotopic (ContinuousMap.const Circle 1) ∨
      L.Homotopic (rotationLoop (0 : Fin 3) 1 (by decide)) := by
  have : PathConnectedSpace ↥(DetPos (Fin 3)) :=
    isPathConnected_iff_pathConnectedSpace.1 Matrix.isPathConnected_detPos
  set r := rotationClass (0 : Fin 3) 1 (by decide) with hr
  have hall : ∀ (i j : Fin 3) (h : i ≠ j), rotationClass i j h = r := fun i j h => by
    obtain ⟨g, hg, hconj⟩ := Matrix.exists_detPos_planeRotation_mul (by omega) h
    exact rotationClass_eq_of_conj h _ hg hconj
  have hrr : r * r = 1 := mul_eq_one_iff_eq_inv.2
    ((hall 1 0 (by decide)).symm.trans (rotationClass_swap (by decide)))
  have hmem : ∀ g : FundamentalGroup ↥(DetPos (Fin 3)) 1, g = 1 ∨ g = r := fun g => by
    have hg : g ∈ Subgroup.closure (Set.range fun q : {q : Fin 3 × Fin 3 // q.1 ≠ q.2} =>
        rotationClass q.1.1 q.1.2 q.2) := by
      rw [Matrix.DetPos.closure_rotationClass]
      exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx => obtain ⟨q, rfl⟩ := hx; exact Or.inr (hall _ _ q.2)
    | one => exact Or.inl rfl
    | mul x y _ _ hx hy =>
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [Or.inl (one_mul 1), Or.inr (one_mul r), Or.inr (mul_one r), Or.inl hrr]
    | inv x _ hx =>
      rcases hx with rfl | rfl
      exacts [Or.inl inv_one, Or.inr (inv_eq_of_mul_eq_one_right hrr)]
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop (1 : ↥(DetPos (Fin 3))) L
  rcases hmem g with rfl | rfl
  · refine Or.inl (hg.homotopic ?_)
    convert FundamentalGroup.representsLoop_cast_circleLoop
      (ContinuousMap.const Circle (1 : ↥(DetPos (Fin 3)))) (x₀ := 1) rfl using 1
    exact congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun _ => rfl)) : Path.Homotopic.Quotient.mk (Path.refl _) = _)
  · exact Or.inr (hg.homotopic (FundamentalGroup.representsLoop_cast_circleLoop _
      (rotationLoop_one _ _ _).symm))

end HandleCalculus.Wall

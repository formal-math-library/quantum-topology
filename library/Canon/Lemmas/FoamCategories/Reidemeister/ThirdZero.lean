/-
Two maps of a third move are equal.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdCorner
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdFields
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdSteps
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdUndone

/-!
# The difference of two maps of a third move is zero

Two maps of a third move differ by a family of chain maps, made of the same pieces in the disc
whatever lies outside.  The maps of degree zero in the disc are few, and none of the steps of the
cubes is killed by an integer, so the equations of a chain map leave nothing.  For the move undone
the dual family is one for the move itself.

* `KhovanovStudies.LasagnaBraid.IsThirdDifference.eq_zero`: **the difference is zero.**
* `KhovanovStudies.LasagnaBraid.IsThirdDifference.eq_zero_undone`: **so it is for the move undone.**
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.BraidCorner FloerLinks.ThirdMove

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {u s : Bool}

/-- **The difference of two maps of a third move is zero.** -/
theorem IsThirdDifference.eq_zero (hN : 2 ≤ N)
    {d : ∀ (P : Placed) o x y, PlacedSpace P N true o x →ₗ[SymPoly N ℤ] PlacedSpace P N false o y}
    (h : IsThirdDifference true ![u, u, s] ![s, u, u] 2 0 d) (P : Placed) (o : Fin P.m → Fin 2)
    (x y : BraidCorner) : d P o x y = 0 := by
  have key : ∀ P o x y, ¬(x = .abc ∧ y = .abc) → d P o x y = 0 := fun P o x y hxy =>
    h.hasFewEntries.eq_zero
      (fun h z hz => (eq_zero_of_step hN true h z).1 fun P o => hz ⟨P, o⟩)
      (fun h z hz => (eq_zero_of_step hN true h z).2 fun P o => hz ⟨P, o⟩)
      (fun i => h.none i.1 i.2) (fun i => h.comm i.1 i.2) (fun i => h.filter i.1 i.2)
      (fun i => h.height i.1 i.2) ⟨P, o⟩ hxy
  by_cases hxy : x = .abc ∧ y = .abc
  · obtain ⟨rfl, rfl⟩ := hxy
    exact h.top_eq_zero fun P o x y hxy => key P o x y fun e => hxy (Prod.ext e.1 e.2)
  · exact key P o x y hxy

/-- **The difference of two maps of a third move undone is zero** as well. -/
theorem IsThirdDifference.eq_zero_undone (hN : 2 ≤ N)
    {d : ∀ (P : Placed) o x y, PlacedSpace P N false o x →ₗ[SymPoly N ℤ] PlacedSpace P N true o y}
    (h : IsThirdDifference false ![s, u, u] ![u, u, s] 0 2 d) (P : Placed) (o : Fin P.m → Fin 2)
    (x y : BraidCorner) : d P o x y = 0 := by
  obtain ⟨d', h', hd⟩ := h.exists_isDual
  have e : ∀ a b c : Bool, (fun i => !(![a, b, c] : Fin 3 → Bool) i) = ![!a, !b, !c] := by decide
  rw [e, e] at h'
  exact (hd P o x y).symm.eq_zero (h'.eq_zero hN P o y x)

end KhovanovStudies.LasagnaBraid

end

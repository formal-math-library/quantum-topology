import Canon.Lemmas.StableMappingClass.GroupCompletion.WeakEquivalence

/-!
# Homotopy classes of maps to Eilenberg–MacLane spaces

Maps from a simplicial set to the simplicial set of cocycles of degree `m + 1` are its cocycles, and
two of them are homotopic exactly when the cocycles differ by a coboundary.
-/

universe u

open CategoryTheory HigherCat MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.cocycleSpace

variable {A : Type u} [AddCommGroup A] {X : SSet.{u}} {m : ℕ}

/-- The maps of two cocycles are homotopic exactly when these are cohomologous. -/
theorem mk_lift_eq_mk_lift_iff {c c' : X _⦋m + 1⦌ → A} (hc : coboundary c = 0)
    (hc' : coboundary c' = 0) : HomotopyClass.mk (lift c hc) = HomotopyClass.mk (lift c' hc') ↔
      ∃ b : X _⦋m⦌ → A, coboundary b = c' - c := by
  refine ⟨fun h => ?_, fun ⟨b, hb⟩ => ?_⟩
  · have := StableMappingClass.isCoboundary_pull_sub_of_mk_eq h coboundary_gen
    rwa [pullCochain_lift, pullCochain_lift] at this
  have hd : coboundary (pullCochain (fst X Δ[1]) c + coboundary (coneCochain b)) = 0 := by
    refine (_root_.map_add (coboundaryHom _ _) _ _).trans ?_
    change coboundary _ + coboundary _ = 0
    rw [coboundary_pullCochain, hc, coboundary_coboundary, pullCochain_zero, add_zero]
  have h (ι : X ⟶ X ⊗ Δ[1]) (hι : ι ≫ fst _ _ = 𝟙 X) {d : X _⦋m + 1⦌ → A} (hd' : coboundary d = 0)
      (e : c + coboundary (pullCochain ι (coneCochain b)) = d) : ι ≫ lift _ hd = lift d hd' := by
    refine hom_ext (Eq.trans ?_ (pullCochain_lift _ _).symm)
    have h₁ : pullCochain ι (pullCochain (fst X Δ[1]) c) = c := by
      rw [← pullCochain_comp, hι, pullCochain_id]
    rw [pullCochain_comp, pullCochain_lift, ← e, coboundary_pullCochain]
    exact congrArg (· + pullCochain ι (coboundary (coneCochain b))) h₁
  exact HomotopyClass.mk_eq_of_homotopy
    { h := lift _ hd
      h₀ := h _ (by simp) hc (by rw [pullCochain_ι₀_coneCochain, coboundary_zero, add_zero])
      h₁ := h _ (by simp) hc' (by rw [pullCochain_ι₁_coneCochain, hb, add_sub_cancel])
      rel := by ext l ⟨z, t⟩; exact (z.2 : False).elim }

end SSet.cocycleSpace

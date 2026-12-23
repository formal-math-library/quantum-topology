import Canon.Lemmas.HigherCat.HoPullbackEnds
import Canon.Lemmas.HigherCat.LoopingReplacement
import Canon.Lemmas.HigherCat.UnderlyingSegalComponents

/-!
# The arrows of a part

Let `f : Z ⟶ X` be the inclusion of a part of a multi-simplicial space that is a union of path
components at every level.  The spaces of arrows of `Z` are parts of those of `X`: an arrow lies in
`Z` if the cell under it does.  If `Z` contains the cells whose ends it contains, the spaces of
arrows are the same.

## Main results

* `HigherCat.NUpleSimplicialSpace.isComponentwiseMono_homSpaceMap`
* `HigherCat.NUpleSimplicialSpace.mem_range_homSpaceMap_iff`
* `HigherCat.NUpleSimplicialSpace.isIso_homSpaceMap_of_full`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.NUpleSimplicialSpace

variable {n : ℕ} {Z X : NUpleSimplicialSpace.{u} (n + 1)} (f : Z ⟶ X)
  (hf : ∀ K, IsComponentwiseMono (f.app K)) (x y : Z.Obj) (K : (Fin n → SimplexCategory)ᵒᵖ)

omit hf in
/-- The map of spaces of arrows, as a map of homotopy fibre products. -/
theorem exists_homSpaceMap_app_eq : ∃ h₁ h₂, (homSpaceMap f x y).app K =
    hoPullback.map (f := Z.ends.app K) (g := (lift (Z.objPoint x) (Z.objPoint y)).app K)
      (f' := X.ends.app K)
      (g' := (lift (X.objPoint (objMap f x)) (X.objPoint (objMap f y))).app K)
      (((curryMap f).app (op ⦋1⦌)).app K) (𝟙 Δ[0])
      (((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)).app K) h₁ h₂ :=
  ⟨congrArg (NatTrans.app · K) (ends_comp_tensorHom f), congrArg (NatTrans.app · K)
    (show lift (Z.objPoint x) (Z.objPoint y) ≫
      ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)) =
        𝟙 _ ≫ lift (X.objPoint (objMap f x)) (X.objPoint (objMap f y)) by
      ext : 1 <;> simp [objPoint_comp_curryMap]), rfl⟩

include hf

/-- The spaces of arrows of a part are parts of the spaces of arrows. -/
theorem isComponentwiseMono_homSpaceMap : IsComponentwiseMono ((homSpaceMap f x y).app K) := by
  obtain ⟨h₁, h₂, e⟩ := exists_homSpaceMap_app_eq f x y K
  rw [e]
  exact Supplements.isComponentwiseMono_hoPullbackMap h₁ h₂
    (IsComponentwiseMono.tensorHom (hf _) (hf _)) (hf _)
    ⟨fun _ => Function.injective_id, fun _ s _ _ => ⟨s, rfl⟩⟩

/-- An arrow lies in a part exactly when the cell under it does. -/
theorem mem_range_homSpaceMap_iff (q : SimplexCategory)
    (z : ((X.homSpace (objMap f x) (objMap f y)).obj K).obj (op q)) :
    z ∈ Set.range (((homSpaceMap f x y).app K).app (op q)) ↔
      (hoPullback.fst _ _).app (op q) z ∈
        Set.range ((((curryMap f).app (op ⦋1⦌)).app K).app (op q)) := by
  obtain ⟨h₁, h₂, e⟩ := exists_homSpaceMap_app_eq f x y K
  rw [e]
  exact (Supplements.mem_range_hoPullbackMap_iff h₁ h₂
    (IsComponentwiseMono.tensorHom (hf _) (hf _)) q z).trans (and_iff_left ⟨_, rfl⟩)

/-- If a part contains every cell whose ends it contains, its spaces of arrows are those of the
whole space. -/
theorem isIso_homSpaceMap_of_full
    (h : ∀ (K : (Fin n → SimplexCategory)ᵒᵖ) (c : ((X.curry _⦋1⦌).obj K) _⦋0⦌),
      (X.ends.app K).app (op ⦋0⦌) c ∈ Set.range
        ((((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)).app K).app (op ⦋0⦌)) →
      c ∈ Set.range ((((curryMap f).app (op ⦋1⦌)).app K).app (op ⦋0⦌))) :
    IsIso (homSpaceMap f x y) := by
  suffices h : ∀ K, IsIso ((homSpaceMap f x y).app K) from NatIso.isIso_of_isIso_app _
  intro K
  have hm := isComponentwiseMono_homSpaceMap f hf x y K
  refine isIso_of_bijective_app _ fun L =>
    ⟨hm.1 L, fun z => (hm.mem_range_iff (L := L.unop) z 0).2 ?_⟩
  refine (mem_range_homSpaceMap_iff f hf x y K ⦋0⦌ _).2 (h K _ ?_)
  obtain ⟨-, h₂, -⟩ := exists_homSpaceMap_app_eq f x y K
  refine ((IsComponentwiseMono.tensorHom (hf _) (hf _)).mem_range_of_π₀_mk_eq
    (π₀_mk_app_fst_eq _ _ _)).2 ?_
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := (hoPullback.snd (X.ends.app K) ((lift (X.objPoint (objMap f x))
    (X.objPoint (objMap f y))).app K)).app (op ⦋0⦌) (vertex (n := L.unop) z 0)
  exact ⟨((lift (Z.objPoint x) (Z.objPoint y)).app K).app (op ⦋0⦌) o,
    congrArg (fun t : (Δ[0] : SSet.{u}) ⟶ _ => t.app (op ⦋0⦌) o) h₂⟩

end HigherCat.NUpleSimplicialSpace

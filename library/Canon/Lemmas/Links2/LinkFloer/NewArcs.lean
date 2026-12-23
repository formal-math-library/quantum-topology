/-
The arcs of the link at the basepoints of a stabilised diagram.
-/
import Canon.Lemmas.Links2.LinkFloer.StabilisedComponents

/-!
# The arcs of the link of a stabilised diagram

## Main statements

* `Published2.LinkFloer.SplitsBasepoint.isJoined_zero_iff`: the new basepoint `w` is joined to the
  two points into which a basepoint is split, and to no other one.
* `Published2.LinkFloer.SplitsBasepoint.isJoined_of_isJoined_succ`: the other arcs come from arcs of
  the old link.
-/

open Set Matrix FloerAnalysis Published2.FreeStabilisation

namespace Published2.LinkFloer.SplitsBasepoint

variable {D : LinkDiagram} {i : Fin D.k} {P : NewPair D.toPointedDiagram} {x y : D.Surface}
  (h : SplitsBasepoint D i P x y)

/-- In the stabilised diagram the new basepoint `w` is joined to the two points into which `z i` is
split, and to no other one. -/
theorem isJoined_zero_iff (m : Fin (D.k + 1)) :
    h.diagram.IsJoined (0 : Fin (D.k + 1)) m ↔ m = 0 ∨ m = i.succ := by
  have hy : h.diagram.z i.succ ∈
      connectedComponentIn (⋃ l, range (h.diagram.upper l))ᶜ (h.diagram.w (0 : Fin (D.k + 1))) :=
    (congrArg (· ∈ _) (Function.update_self i y D.z)).mpr h.2.2.2.1
  constructor
  · rintro (hm | hm)
    · exact Or.inl ((h.diagram.lower_component_z _ fun hl =>
        h.diagram.w_notMem _ (Or.inl hl)).unique hm (y₂ := (0 : Fin (D.k + 1))) h.2.2.1.1)
    · exact Or.inr ((h.diagram.upper_component_z _ fun hl =>
        h.diagram.w_notMem _ (Or.inr hl)).unique hm (y₂ := i.succ) hy)
  · rintro (rfl | rfl)
    exacts [Or.inl h.2.2.1.1, Or.inr hy]

/-- An arc of the link of the stabilised diagram at an old basepoint `w a` comes from one of the old
link, when the two points into which `z i` is split are identified with `z i`. -/
theorem isJoined_of_isJoined_succ {a : Fin D.k} {m : Fin (D.k + 1)}
    (hm : h.diagram.IsJoined a.succ m) : D.IsJoined a (vecCons i id m) := by
  have hsub : ∀ {n : ℕ} (c : Circle → D.Surface) (γ : Fin n → Circle → D.Surface) (p : D.Surface),
      connectedComponentIn (⋃ l, range (vecCons c γ l))ᶜ p ⊆
        connectedComponentIn (⋃ l, range (γ l))ᶜ p := fun c γ p =>
    connectedComponentIn_mono p (compl_subset_compl.2 (iUnion_subset fun l =>
      subset_iUnion_of_subset l.succ (subset_refl _)))
  exact hm.imp (fun hm => h.z_oldIndex_mem subset_union_left (hsub _ _ _ hm))
    fun hm => h.z_oldIndex_mem subset_union_right (hsub _ _ _ hm)

end Published2.LinkFloer.SplitsBasepoint

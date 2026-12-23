/-
The configurations of the Walker–Wang model in the labels along an orientation of the edges.
-/
import Canon.LatticeConjectures.WalkerWang
import Canon.Lemmas.FusionTheory.Vacuum

/-!
# Labels along an orientation

* `LatticeConjectures.bijective_labels_along`: for every orientation of the edges, a configuration
  amounts to the labels of the edges read along it and the states of the vertices.
-/

namespace LatticeConjectures

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]

/-- For every orientation of the edges, that is a choice of a dart on each, a configuration
amounts to the labels of the edges along it and the states of the vertices. -/
theorem bijective_labels_along (T : FusionTheory M) (Γ : CombinatorialMapB D V E F)
    (dir : (e : E) → {d : D // Γ.edge d = e}) :
    Function.Bijective fun c : (x : E ⊕ V) → T.SiteBasis Γ x ↦
      (fun e ↦ (c (.inl e)).1 (dir e), fun v ↦ c (.inr v)) := by
  have hflip : ∀ (e : E) (d : {d : D // Γ.edge d = e}), d ≠ dir e → Γ.flip d.1 = (dir e).1 :=
    fun e d hd => ((Γ.edge_eq_iff d.1 (dir e).1).1 (d.2.trans (dir e).2.symm)).elim
      (fun h => absurd (Subtype.ext h.symm) hd) Eq.symm
  refine ⟨fun c c' h => ?_, fun y => ?_⟩
  · obtain ⟨hl, hv⟩ := Prod.mk.injEq .. ▸ h
    funext x
    rcases x with e | v
    · refine Subtype.ext (funext fun d => ?_)
      rcases eq_or_ne d (dir e) with rfl | hd
      · exact congrFun hl e
      · have key : ∀ l : T.SiteBasis Γ (.inl e), T.dual (l.1 d) = l.1 (dir e) := fun l =>
          (l.2 d).symm.trans (congrArg l.1 (Subtype.ext (hflip e d hd)))
        have := congrArg T.dual
          ((key (c (.inl e))).trans ((congrFun hl e).trans (key (c' (.inl e))).symm))
        rwa [FusionTheory.dual_dual, FusionTheory.dual_dual] at this
    · exact congrFun hv v
  · refine ⟨fun x => match x with
      | .inl e => ⟨fun d => if d = dir e then y.1 e else T.dual (y.1 e), fun d => ?_⟩
      | .inr v => y.2 v, Prod.ext (funext fun e => if_pos rfl) rfl⟩
    rcases eq_or_ne d (dir e) with rfl | hd
    · simp only []
      rw [if_neg fun h => Γ.flip_ne _ (congrArg Subtype.val h), if_pos trivial]
    · simp only []
      rw [if_neg hd, if_pos (Subtype.ext (hflip e d hd)), FusionTheory.dual_dual]

end LatticeConjectures

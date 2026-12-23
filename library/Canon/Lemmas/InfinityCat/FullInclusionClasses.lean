import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# A full inclusion is faithful on homotopy categories

## Main results

* `SSet.IsFullInclusion.homMk_eq_of_map`: edges with homotopic images are homotopic.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.IsFullInclusion

variable {S X : SSet.{u}} {i : S ⟶ X}

/-- Edges whose images under a full inclusion are homotopic are homotopic. -/
theorem homMk_eq_of_map [Quasicategory X] (hi : IsFullInclusion i) {x y : S _⦋0⦌} {e e' : Edge x y}
    (h : Truncated.HomotopyCategory.homMk (e.map i).toTruncated =
      Truncated.HomotopyCategory.homMk (e'.map i).toTruncated) :
    Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated := by
  obtain ⟨s⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff (e.map i) (Edge.id (i.app _ y))
    (e'.map i)).2 (by
      rw [h]
      exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id
        (V := (truncation 2).obj X) (i.app _ y))).trans (Category.comp_id _))
  obtain ⟨g, hg⟩ := hi.exists_lift (yonedaEquiv.symm s.simplex) fun t => by
    obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
    obtain ⟨j, rfl⟩ : ∃ j, f = SimplexCategory.const ⦋0⦌ ⦋2⦌ j :=
      ⟨_, SimplexCategory.eq_const_of_zero f⟩
    obtain ⟨k, w, hw⟩ : ∃ (k : Fin 3) (w : ⦋0⦌ ⟶ ⦋1⦌),
        SimplexCategory.const ⦋0⦌ ⦋2⦌ j = w ≫ SimplexCategory.δ k ∧ (k = 2 ∨ k = 1) := by
      fin_cases j
      · exact ⟨2, SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, by decide⟩
      · exact ⟨2, SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, by decide⟩
      · exact ⟨1, SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, by decide⟩
    change ∃ a, i.app _ a = X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op s.simplex
    rw [hw.1, op_comp, Functor.map_comp_apply]
    rcases hw.2 with rfl | rfl
    · exact ⟨S.map w.op e.edge, (NatTrans.naturality_apply i w.op e.edge).trans
        (congrArg (X.map w.op) s.d₂.symm)⟩
    · exact ⟨S.map w.op e'.edge, (NatTrans.naturality_apply i w.op e'.edge).trans
        (congrArg (X.map w.op) s.d₁.symm)⟩
  have hσ : i.app _ (yonedaEquiv g) = s.simplex := by
    rw [← yonedaEquiv_comp, hg, Equiv.apply_symm_apply]
  have face : ∀ (k : Fin 3), i.app _ (S.δ k (yonedaEquiv g)) = X.δ k s.simplex := fun k =>
    (NatTrans.naturality_apply i _ _).trans (congrArg _ hσ)
  have t : Edge.CompStruct e (Edge.id y) e' := Edge.CompStruct.mk (yonedaEquiv g)
    (hi.app_injective ((face 2).trans s.d₂))
    (hi.app_injective ((face 0).trans (s.d₀.trans (congrArg Edge.edge (Edge.map_id y i)).symm)))
    (hi.app_injective ((face 1).trans s.d₁))
  exact (Category.comp_id _).symm.trans
    ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id
      (V := (truncation 2).obj S) y).symm).trans
      (Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated))

end SSet.IsFullInclusion

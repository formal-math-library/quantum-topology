import Canon.InfinityCat.TStructure
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Maps in a product of infinity-categories

Let the simplices of `Y` be the families of simplices of quasicategories `Z i`.  Then two objects of
`Y` have at most one map exactly when this holds for their components.

## Main results

* `InfinityCat.exists_edge_of_bijective`: families of edges are edges.
* `InfinityCat.subsingleton_hom_iff_of_bijective`: objects with at most one map.
-/

universe u

open CategoryTheory Simplicial Opposite SSet
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

variable {ι : Type u} {Y : SSet.{u}} {Z : ι → SSet.{u}} {F : ∀ i, Y ⟶ Z i}
  (hF : ∀ n : ℕ, Function.Bijective fun (y : Y _⦋n⦌) i => (F i).app _ y) {x y : Y _⦋0⦌}

include hF

/-- A family of edges between the components of two objects is an edge between them. -/
theorem exists_edge_of_bijective (s : ∀ i, Edge ((F i).app _ x) ((F i).app _ y)) :
    ∃ e : Edge x y, ∀ i, e.map (F i) = s i := by
  obtain ⟨e, he⟩ := (hF 1).2 fun i => (s i).edge
  exact ⟨Edge.mk e ((hF 0).1 (funext fun i => (SSet.δ_naturality_apply (F i) 1 e).trans
      ((congrArg ((Z i).δ 1) (congrFun he i)).trans (s i).src_eq)))
    ((hF 0).1 (funext fun i => (SSet.δ_naturality_apply (F i) 0 e).trans
      ((congrArg ((Z i).δ 0) (congrFun he i)).trans (s i).tgt_eq))),
    fun i => Edge.ext (congrFun he i)⟩

/-- **Two objects have at most one map** exactly when their components do, if there are maps between
all components. -/
theorem subsingleton_hom_iff_of_bijective [Quasicategory Y] [∀ i, Quasicategory (Z i)]
    (h₀ : ∀ i, Nonempty (hoObj ((F i).app _ x) ⟶ hoObj ((F i).app _ y))) :
    Subsingleton (hoObj x ⟶ hoObj y) ↔
      ∀ i, Subsingleton (hoObj ((F i).app _ x) ⟶ hoObj ((F i).app _ y)) := by
  classical
  refine ⟨fun h i => ⟨fun f g => ?_⟩, fun h => ⟨fun f g => ?_⟩⟩
  · obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq g
    let c i := (TwoCells.exists_homMk_eq (h₀ i).some).choose
    obtain ⟨t, ht⟩ := exists_edge_of_bijective hF (Function.update c i e)
    obtain ⟨t', ht'⟩ := exists_edge_of_bijective hF (Function.update c i e')
    rw [← (ht i).trans (Function.update_self i e c), ← (ht' i).trans (Function.update_self i e' c)]
    exact congrArg (mapHomotopyCategory ((truncation 2).map (F i))).map
      (h.elim (HomotopyCategory.homMk t.toTruncated) (HomotopyCategory.homMk t'.toTruncated))
  · obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq g
    have s i : Edge.CompStruct (e.map (F i)) (Edge.id _) (e'.map (F i)) :=
      ((TwoCells.nonempty_compStruct_iff _ _ _).2 ((h i).elim _ _)).some
    obtain ⟨t, ht⟩ := (hF 2).2 fun i => (s i).simplex
    have hδ (j : Fin 3) i : (F i).app _ (Y.δ j t) = (Z i).δ j (s i).simplex :=
      (SSet.δ_naturality_apply (F i) j t).trans (congrArg _ (congrFun ht i))
    have T : Edge.CompStruct e (Edge.id _) e' := Edge.CompStruct.mk t
      ((hF 1).1 (funext fun i => (hδ 2 i).trans (s i).d₂))
      ((hF 1).1 (funext fun i => (hδ 0 i).trans ((s i).d₀.trans
        (SSet.σ_naturality_apply _ _ _).symm)))
      ((hF 1).1 (funext fun i => (hδ 1 i).trans (s i).d₁))
    exact ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
      (HomotopyCategory.homMk_id _).symm)).trans ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨T⟩)

end InfinityCat

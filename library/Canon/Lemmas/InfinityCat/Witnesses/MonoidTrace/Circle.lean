import Canon.AlgebraicTopology.Quasicategory.Algebra.Circle
import Canon.Lemmas.InfinityCat.Witnesses.MonoidTrace.Algebra

/-!
# The product around a circle

The product of a tuple of elements of a monoid that are placed on a circle is well defined up to
`x y ∼ y x`, and it does not change when neighbours are multiplied.
-/

open CategoryTheory SimplexCategory.Circle HigherCat

noncomputable section

namespace InfinityCat.MonoidTrace

variable {m n : ℕ}

/-- The fibres of a map of cells, one after the other, give all cells from the last vertex on. -/
theorem flatMap_fibre (α : Fin (m + 1) →o Fin (n + 1)) :
    (List.finRange (m + 1)).flatMap (SimplexCategory.Circle.map α).fibre =
      cellsFrom (α (Fin.last m)) := by
  refine List.Perm.eq_of_pairwise (fun a b _ _ h h' ↦ absurd h' (not_before_of_before h))
    (List.pairwise_flatMap.2 ⟨fun j _ ↦ (pairwise_cellsFrom _).filter _, ?_⟩)
    (pairwise_cellsFrom _) ((List.perm_ext_iff_of_nodup (List.nodup_flatMap.2 ⟨fun j _ ↦
      (SimplexCategory.Circle.map α).nodup j, ?_⟩) (nodup_cellsFrom _)).2 fun c ↦ ?_)
  · refine (List.sortedLT_finRange (m + 1)).pairwise.imp fun {j j'} h c hc c' hc' ↦
      before_of_cutIndex (b := Fin.last m) α (Or.inl ?_)
    have hc := (List.mem_filter.1 hc).2
    have hc' := (List.mem_filter.1 hc').2
    rw [decide_eq_true_iff] at hc hc'
    rw [hc, hc']
    have h₁ := j'.is_le
    exact Or.inr ⟨h, fun h₂ ↦ absurd h₂ (by rw [Fin.val_last]; omega)⟩
  · refine (List.nodup_finRange _).imp fun {j j'} h c hc hc' ↦ h ?_
    have hc := (List.mem_filter.1 hc).2
    have hc' := (List.mem_filter.1 hc').2
    rw [decide_eq_true_iff] at hc hc'
    exact hc.symm.trans hc'
  · refine ⟨fun _ ↦ mem_cellsFrom _ _, fun _ ↦ List.mem_flatMap.2 ⟨cutIndex α c,
      List.mem_finRange _, List.mem_filter.2 ⟨mem_cellsFrom _ _, ?_⟩⟩⟩
    exact decide_eq_true rfl

variable (M : Type) [Monoid M]

/-- The elements of a monoid up to `x y ∼ y x`. -/
def Classes : Type :=
  Quot fun a b : M ↦ ∃ x y, a = x * y ∧ b = y * x

variable {M} in
/-- The product around a circle, from any cell on. -/
theorem mk_prod_cellsFrom (x : Fin (n + 1) → M) (s : Fin (n + 1)) :
    (Quot.mk _ ((cellsFrom s).map x).prod : Classes M) =
      Quot.mk _ ((List.finRange (n + 1)).map x).prod := by
  have h : (List.finRange (n + 1)).filter (· ≤ s) ++ (List.finRange (n + 1)).filter (s < ·) =
      List.finRange (n + 1) := by
    have hs := (List.sortedLT_finRange (n + 1)).pairwise
    refine List.Perm.eq_of_pairwise (fun a b _ _ h h' ↦ absurd h' h.asymm)
      (List.pairwise_append.2 ⟨hs.filter _, hs.filter _, fun a ha b hb ↦ ?_⟩) hs
      (List.perm_append_comm.trans ((List.perm_ext_iff_of_nodup (nodup_cellsFrom s)
        (List.nodup_finRange _)).2 fun c ↦ ⟨fun _ ↦ List.mem_finRange c, fun _ ↦
          mem_cellsFrom s c⟩))
    exact (of_decide_eq_true (List.mem_filter.1 ha).2).trans_lt
      (of_decide_eq_true (List.mem_filter.1 hb).2)
  refine Quot.sound ⟨(((List.finRange (n + 1)).filter (s < ·)).map x).prod,
    (((List.finRange (n + 1)).filter (· ≤ s)).map x).prod, ?_, ?_⟩
  · rw [cellsFrom, List.map_append, List.prod_append]
  · rw [← List.prod_append, ← List.map_append, h]

/-- The class of the product around a circle. -/
def circleLeg (n : ℕ) : (tuples M).obj n ⟶ (⟨1, fun _ ↦ Classes M⟩ : TypeProd) :=
  { index := fun _ ↦ some 0
    map := fun j x ↦ Quot.mk _
      ((List.finRange n).map fun i ↦ x i (congrArg some (Subsingleton.elim 0 j))).prod }

/-- Multiplying neighbours does not change the class of the product around a circle. -/
theorem map_comp_circleLeg (α : Fin (m + 1) →o Fin (n + 1)) :
    (tuples M).map (SimplexCategory.Circle.map α) ≫ circleLeg M (m + 1) = circleLeg M (n + 1) := by
  refine TypeProd.hom_ext rfl fun j x ↦ ?_
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine Eq.trans ?_ ((congrArg (Quot.mk _) ((prod_flatMap _ _ _).symm.trans
    (congrArg (fun l ↦ (List.map (fun i ↦ x i rfl) l).prod) (flatMap_fibre α)))).trans
      (mk_prod_cellsFrom (fun i ↦ x i rfl) (α (Fin.last m))))
  refine congrArg (fun l ↦ Quot.mk _ (List.prod l)) (List.map_congr_left fun j hj ↦ ?_)
  refine congrArg List.prod (List.map_congr_left fun i hi ↦ ?_)
  exact fill_of (P := fun i ↦ (SimplexCategory.Circle.map α).toFinPointed.hom.toFun (some i) =
    some j) _ (((SimplexCategory.Circle.map α).mem_fibre i j).1 hi)

end InfinityCat.MonoidTrace

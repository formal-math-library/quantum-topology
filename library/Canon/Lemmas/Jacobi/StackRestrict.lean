import Canon.Lemmas.Jacobi.Forest.RootedForest

/-!
# A diagram with free legs as a disjoint union of two parts

## Main results

* `Jacobi.TangleDiagram.iso_stack_restrict_restrict`: a diagram with free legs is the disjoint
  union of a union of components and of the complementary union.
-/

namespace Jacobi

open Diagram

namespace TangleDiagram

variable {S : Type}

/-- A diagram with free legs is the disjoint union of a union of components and of the
complementary union of components. -/
theorem iso_stack_restrict_restrict {κ : S → SiteKind} (hκ : ∀ s, κ s = SiteKind.asterisk)
    (D : TangleDiagram S) (P Q : D.V ⊕ D.L → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : D.IsPart P) (hQ : D.IsPart Q) (hPQ : ∀ a, Q a ↔ ¬ P a) :
    Iso κ ((D.restrict P hP).stack (D.restrict Q hQ)) D := by
  let f : {v : D.V // P (Sum.inl v)} ⊕ {v : D.V // Q (Sum.inl v)} ≃ D.V :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun v => hPQ (Sum.inl v))).trans
      (Equiv.sumCompl fun v => P (Sum.inl v))
  let g : {l : D.L // P (Sum.inr l)} ⊕ {l : D.L // Q (Sum.inr l)} ≃ D.L :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun l => hPQ (Sum.inr l))).trans
      (Equiv.sumCompl fun l => P (Sum.inr l))
  refine Iso.of_pair f g (fun x => ?_) (fun t => ?_)
  · obtain ⟨y, rfl⟩ := (sumEquiv _ _ _ _).surjective x
    rcases y with a | b
    · rw [stack_pair_inl]
      have e : ∀ a' : HalfEdge {v : D.V // P (Sum.inl v)} {l : D.L // P (Sum.inr l)},
          halfEdgeEquiv f g (sumEquiv _ _ _ _ (Sum.inl a')) = D.partIncl P a' := by
        rintro (⟨w, j⟩ | m) <;> rfl
      exact (congrArg D.graph.pair (e a)).trans
        ((D.partIncl_restrictGraph_pair P hP a).symm.trans (e _).symm)
    · rw [stack_pair_inr]
      have e : ∀ b' : HalfEdge {v : D.V // Q (Sum.inl v)} {l : D.L // Q (Sum.inr l)},
          halfEdgeEquiv f g (sumEquiv _ _ _ _ (Sum.inr b')) = D.partIncl Q b' := by
        rintro (⟨w, j⟩ | m) <;> rfl
      exact (congrArg D.graph.pair (e b)).trans
        ((D.partIncl_restrictGraph_pair Q hQ b).symm.trans (e _).symm)
  · have hmap : (((D.restrict P hP).stack (D.restrict Q hQ)).legs t).map g
        = ((D.legs t).filter fun a => P (Sum.inr a))
          ++ (D.legs t).filter fun a => Q (Sum.inr a) := by
      have h1 : ∀ (A : List {l : D.L // P (Sum.inr l)}) (B : List {l : D.L // Q (Sum.inr l)}),
          (A.map Sum.inl ++ B.map Sum.inr).map g = A.map Subtype.val ++ B.map Subtype.val := by
        intro A B
        rw [List.map_append, List.map_map, List.map_map]
        rfl
      exact (h1 _ _).trans (congrArg₂ (· ++ ·) (D.map_val_restrict_legs P hP t)
        (D.map_val_restrict_legs Q hQ t))
    have hfil : ((D.legs t).filter fun a => Q (Sum.inr a))
        = (D.legs t).filter fun a => !decide (P (Sum.inr a)) :=
      List.filter_congr fun a _ => by
        by_cases h : P (Sum.inr a)
        · simp [h, (hPQ (Sum.inr a)).not.mpr (not_not.mpr h)]
        · simp [h, (hPQ (Sum.inr a)).mpr h]
    have hgoal : (D.legs t).Perm
        ((((D.restrict P hP).stack (D.restrict Q hQ)).legs t).map g) := by
      rw [hmap, hfil]
      exact (List.filter_append_perm _ _).symm
    rw [hκ t]
    exact hgoal

end TangleDiagram

end Jacobi

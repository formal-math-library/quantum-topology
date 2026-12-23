/-
Marked open diagrams with two vertices as marked graphs.
-/
import Canon.Lemmas.Jacobi.LoopGraphEuler
import Canon.Lemmas.FurtherTheorems.LoopExpansion.MarkedIso
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Marked
import Canon.FurtherTheorems.LoopExpansion

/-!
# Trivalent graphs with two vertices

A trivalent graph with two vertices and no legs has an edge between them, since three is odd.  The
series of a marked open diagram with two vertices and no circle consists of the values of a graph
whose half-edges carry marks.

## Main results

* `FurtherTheorems.LoopExpansion.exists_edge`: the two vertices are joined.
* `FurtherTheorems.LoopExpansion.expand_eq_closedValue`: series as values of marked graphs.
-/

noncomputable section

namespace FurtherTheorems.LoopExpansion

open Jacobi Jacobi.Diagram Jacobi.GaussianParts SkeinStructure.LoopExpansion

/-- **The two vertices of a trivalent graph are joined** when there are no legs. -/
theorem exists_edge (G : Diagram (Fin 2) Empty) :
    ∃ i j, G.pair (Sum.inl (0, i)) = Sum.inl (1, j) := by
  by_contra! h
  have h0 : ∀ i, ∃ j, G.pair (Sum.inl (0, i)) = Sum.inl (0, j) := fun i => by
    rcases hi : G.pair (Sum.inl (0, i)) with ⟨v, j⟩ | l
    · fin_cases v
      exacts [⟨j, rfl⟩, absurd hi (h i j)]
    · exact l.elim
  choose g hg using h0
  obtain ⟨i, hi⟩ := (by decide : ∀ g : Fin 3 → Fin 3, (∀ i, g (g i) = i) → ∃ i, g i = i) g
    fun i => by
      have h2 := G.pair_pair (Sum.inl (0, i))
      rw [hg, hg] at h2
      simpa using h2
  exact G.pair_ne (Sum.inl (0, i)) (by rw [hg, hi])

/-- Such a graph is connected. -/
theorem connected_two (G : Diagram (Fin 2) Empty) : G.Connected := by
  obtain ⟨i, j, h⟩ := exists_edge G
  have h01 : G.Linked (Sum.inl 0) (Sum.inl 1) := by
    have h' := G.linked_pair (Sum.inl (0, i))
    rwa [h] at h'
  refine ⟨⟨Sum.inl 0⟩, ?_⟩
  rintro (a | a) (b | b)
  · fin_cases a <;> fin_cases b
    exacts [Linked.refl _ _, h01, h01.symm, Linked.refl _ _]
  all_goals exact isEmptyElim ‹Empty›

variable {k : Type*} [CommRing k] {M : MarkedOpenDiagram k}

/-- **The series of a marked open diagram with two vertices** as values of a marked graph. -/
theorem expand_eq_closedValue {G : Diagram (Fin 2) Empty} (φ : M.V ≃ Fin 2)
    (β : M.E × Fin 2 ≃ HalfEdge (Fin 2) Empty)
    (hβ : ∀ x, M.glue (Sum.inr x) = Sum.inl (φ.symm (slotOf (β x)).1, (slotOf (β x)).2))
    (hG : ∀ e, G.pair (β (e, 0)) = β (e, 1)) (p : LegPairs Empty)
    (f : HalfEdge (Fin 2) Empty → PowerSeries k)
    (hf : ∀ e, f (β (e, 0)) = M.series e ∧ f (β (e, 1)) = 1) (d : ℕ) :
    (M.expand.1 (1 + d) : OpenSpace k) = closedValue k 2 G p f d := by
  let c : HalfEdge (Fin 2) Empty → Prop := fun h => (β.symm h).2 = 0
  have hc : OneHalf G c := fun h => by
    obtain ⟨⟨e, i⟩, rfl⟩ := β.surjective h
    fin_cases i
    · simp [c, hG]
    · have h1 : G.pair (β (e, 1)) = β (e, 0) := by rw [← hG, pair_pair]
      simp [c, h1]
  have hval := closedValue_chosenOpenDiagram (ℓ := 2) hc f p (fun h hh => by
    obtain ⟨⟨e, i⟩, rfl⟩ := β.surjective h
    fin_cases i
    · simp [c] at hh
    · exact (hf e).2) d
  rw [if_pos ⟨connected_two G, by simp⟩] at hval
  rw [hval]
  let g : M.E ≃ {h // c h} :=
    { toFun := fun e => ⟨β (e, 0), by simp [c]⟩
      invFun := fun h => (β.symm h.1).1
      left_inv := fun e => by simp
      right_inv := fun h => Subtype.ext
        ((congrArg β (Prod.ext rfl h.2.symm : ((β.symm h.1).1, (0 : Fin 2)) = β.symm h.1)).trans
          (β.apply_symm_apply h.1)) }
  have hend : ∀ x, (chosenOpenDiagram hc f).glue (renamePlace φ g (Sum.inr x)) =
      renamePlace φ g (M.glue (Sum.inr x)) := fun x => by
    obtain ⟨e, i⟩ := x
    have hi : (if i = 0 then β (e, 0) else G.pair (β (e, 0))) = β (e, i) := by
      rw [hG]
      fin_cases i <;> rfl
    rw [hβ]
    change Sum.inl (slotOf (if i = 0 then β (e, 0) else G.pair (β (e, 0)))) =
      Sum.inl (φ (φ.symm (slotOf (β (e, i))).1), (slotOf (β (e, i))).2)
    rw [hi, Equiv.apply_symm_apply]
  refine (expand_rename (M := M) (M' := chosenOpenDiagram hc f) (f := φ) (g := g) ?_ ?_ _).symm
  · rintro (x | x)
    · cases hx : M.glue (Sum.inl x) with
      | inl y => exact absurd hx (M.glue_slot _ _)
      | inr y =>
        have h := hend y
        rw [show M.glue (Sum.inr y) = Sum.inl x by rw [← hx, M.glue_glue]] at h
        rw [← h, (chosenOpenDiagram hc f).glue_glue]
    · exact hend x
  · exact fun e => (hf e).1

/-- The series of a graph with two loops as values of a marked graph. -/
theorem exists_eq_closedValue (hM : M.IsLoopGraph 2) (p : LegPairs Empty) :
    ∃ (G : Diagram (Fin 2) Empty) (f : HalfEdge (Fin 2) Empty → PowerSeries k),
      (∀ h, ∃ e, f h = M.series e ∧ f (G.pair h) = 1 ∨ f (G.pair h) = M.series e ∧ f h = 1) ∧
        ∀ d, (M.expand.1 (1 + d) : OpenSpace k) = closedValue k 2 G p f d := by
  have hV : Fintype.card M.V = 2 := by
    have := hM.2
    omega
  have : Nonempty M.V := Fintype.card_pos_iff.1 (by omega)
  let φ : M.V ≃ Fin 2 := Fintype.equivFinOfCardEq hV
  choose a ha using MarkedOpenDiagram.exists_glue_end_eq_slot
    (MarkedOpenDiagram.glue_ne_of_connected hM.1)
  have hslot : ∀ y, ∃ x, M.glue (Sum.inl y) = Sum.inr x := fun y => by
    cases hg : M.glue (Sum.inl y) with
    | inl z => exact absurd hg (M.glue_slot _ _)
    | inr x => exact ⟨x, rfl⟩
  choose b hb using hslot
  let ends : M.V × Fin 3 ≃ M.E × Fin 2 :=
    { toFun := b
      invFun := a
      left_inv := fun y => Sum.inl_injective (by rw [← ha, ← hb, M.glue_glue])
      right_inv := fun x => Sum.inr_injective (by rw [← hb, ← ha, M.glue_glue]) }
  let β : M.E × Fin 2 ≃ HalfEdge (Fin 2) Empty :=
    ends.symm.trans ((φ.prodCongr (Equiv.refl _)).trans slotOf.symm)
  let turn : Equiv.Perm (M.E × Fin 2) := (Equiv.refl _).prodCongr (Equiv.swap 0 1)
  have hturn : ∀ x, turn (turn x) = x ∧ turn x ≠ x := fun x => by
    obtain ⟨e, i⟩ := x
    fin_cases i <;> simp [turn]
  let G : Diagram (Fin 2) Empty :=
    { pair := β.permCongr turn
      pair_pair := fun h => by simp [(hturn _).1]
      pair_ne := fun h e => (hturn (β.symm h)).2 (β.injective (by simpa using e)) }
  refine ⟨G, fun h => if (β.symm h).2 = 0 then M.series (β.symm h).1 else 1, fun h => ?_, ?_⟩
  · obtain ⟨⟨e, i⟩, rfl⟩ := β.surjective h
    refine ⟨e, ?_⟩
    fin_cases i <;> simp [G, turn]
  · refine expand_eq_closedValue φ β (fun x => ?_) (fun e => ?_) p _ (fun e => ?_)
    · rw [ha]
      simp [β, ends]
    · simp [G, turn]
    · simp

/-- The series of the theta graph as values of a marked graph. -/
theorem expand_thetaGraph (p : LegPairs Empty) {f : HalfEdge (Fin 2) Empty → PowerSeries k}
    (hf : ∀ j, f (Sum.inl (1, j)) = 1) (d : ℕ) :
    ((thetaGraph fun j => f (Sum.inl (0, j))).expand.1 (1 + d) : OpenSpace k) =
      closedValue k 2 theta p f d := by
  let β : Fin 3 × Fin 2 ≃ HalfEdge (Fin 2) Empty :=
    { toFun := fun x => Sum.inl (x.2, if x.2 = 0 then x.1 else -x.1)
      invFun := fun h => (if (slotOf h).1 = 0 then (slotOf h).2 else -(slotOf h).2, (slotOf h).1)
      left_inv := by
        rintro ⟨e, i⟩
        fin_cases i <;> simp [slotOf]
      right_inv := by
        rintro (⟨v, j⟩ | l)
        · fin_cases v <;> simp [slotOf]
        · exact l.elim }
  refine expand_eq_closedValue (M := thetaGraph fun j => f (Sum.inl (0, j))) (Equiv.refl _) β
    (fun x => rfl) (fun e => rfl) p f (fun e => ⟨rfl, hf _⟩) d

end FurtherTheorems.LoopExpansion

end

import Canon.Lemmas.Jacobi.Forest.StackForest
import Canon.Lemmas.Jacobi.Forest.FuseForest
import Canon.Lemmas.Jacobi.TreeValues

/-!
# A tree for every Lie monomial and every colour of the root

For a bracketing pattern of colours and one further colour there is a tree with one more leg than
the pattern has letters, in which the Lie word read from a leg of that colour is the monomial of
the pattern: the trees of two patterns are put side by side and their roots are merged.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type}

/-- Two trees side by side with one leg of each merged form a tree. -/
theorem isTree_fuse_stack {X Y : TangleDiagram S} (hX : X.IsTree) (hY : Y.IsTree) (p : X.L)
    (q : Y.L) :
    ¬ (X.stack Y).graph.Linked (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inr q)) ∧
      ((X.stack Y).fuse (Sum.inl p) (Sum.inr q) Sum.inl_ne_inr).IsTree := by
  have h : ¬ (X.stack Y).graph.Linked (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inr q)) := by
    intro h
    obtain ⟨b, hb, -⟩ := Linked.of_sum_inl (a := Sum.inr p) h
    rcases b with v | l
    · exact absurd hb (by simp)
    · exact absurd (Sum.inr_injective hb) Sum.inr_ne_inl
  refine ⟨h, ?_, not_hasCycle_fuse _ Sum.inl_ne_inr (not_hasCycle_stack hX.2 hY.2) h⟩
  set D := X.stack Y
  have hmid := linked_fuseVertex_inr D
    (Sum.inl_ne_inr : (Sum.inl p : X.L ⊕ Y.L) ≠ Sum.inr q)
  have key : ∀ a : D.V ⊕ D.L, (D.fuse (Sum.inl p) (Sum.inr q) Sum.inl_ne_inr).graph.Linked
      (D.fuseVertex (Sum.inr q) a) (D.fuseVertex (Sum.inr q) (Sum.inr (Sum.inl p))) := by
    rintro ((v | v) | (l | l))
    · exact linked_fuse D Sum.inl_ne_inr
        (Linked.sum_inl Y.graph (hX.1.2 (Sum.inl v) (Sum.inr p)))
    · exact (linked_fuse D Sum.inl_ne_inr
        (Linked.sum_inr X.graph (hY.1.2 (Sum.inl v) (Sum.inr q)))).trans hmid.symm
    · exact linked_fuse D Sum.inl_ne_inr
        (Linked.sum_inl Y.graph (hX.1.2 (Sum.inr l) (Sum.inr p)))
    · exact (linked_fuse D Sum.inl_ne_inr
        (Linked.sum_inr X.graph (hY.1.2 (Sum.inr l) (Sum.inr q)))).trans hmid.symm
  refine connected_of_linked (D.fuseVertex (Sum.inr q) (Sum.inr (Sum.inl p))) ?_
  rintro ((_ | v) | l)
  · have e : (Sum.inl none : Option D.V ⊕ {l : D.L // l ≠ Sum.inr q}) =
        D.fuseVertex (Sum.inr q) (Sum.inr (Sum.inr q)) := (fuseVertex_inr_self D).symm
    exact (Linked.of_eq e).trans (key _)
  · exact key (Sum.inl v)
  · have e : (Sum.inr l : Option D.V ⊕ {l : D.L // l ≠ Sum.inr q}) =
        D.fuseVertex (Sum.inr q) (Sum.inr l.1) := (fuseVertex_inr_of_ne D l.2).symm
    exact (Linked.of_eq e).trans (key _)

variable [DecidableEq S]

/-- For a bracketing pattern and a colour there is a tree with one more leg than the pattern has
letters that is read as the monomial of the pattern from a leg of that colour. -/
theorem exists_isTree_word_eq_monomial (R : Type*) [CommRing R] (m : FreeMagma S) (j : S) :
    ∃ (D : TangleDiagram S) (l : D.L), D.IsTree ∧ D.site l = j ∧
      Fintype.card D.L = m.length + 1 ∧
      D.graph.word R D.site (Sum.inr l) = FreeLieAlgebra.monomial R S m := by
  induction m with
  | ih1 i =>
    refine ⟨SmallDiagram.strandChord j i, (0 : Fin 2), SmallDiagram.strandChord_isTree j i,
      SmallDiagram.strandChord_site_zero j i, Fintype.card_fin 2, ?_⟩
    rw [word_of_pair_eq_inr _ _ (show (SmallDiagram.strandChord j i).graph.pair
        (Sum.inr (0 : Fin 2)) = Sum.inr (1 : Fin 2) from rfl),
      SmallDiagram.strandChord_site_one, FreeLieAlgebra.monomial_of]
  | ih2 a b iha ihb =>
    obtain ⟨X, p, hX, hpj, hXc, hXw⟩ := iha
    obtain ⟨Y, q, hY, -, hYc, hYw⟩ := ihb
    obtain ⟨hne, hT⟩ := isTree_fuse_stack hX hY p q
    refine ⟨(X.stack Y).fuse (Sum.inl p) (Sum.inr q) Sum.inl_ne_inr,
      (⟨Sum.inl p, Sum.inl_ne_inr⟩ : {l : X.L ⊕ Y.L // l ≠ Sum.inr q}), hT, ?_, ?_, ?_⟩
    · exact (fuse_site (X.stack Y) Sum.inl_ne_inr _).trans ((stack_site_inl X Y p).trans hpj)
    · change Fintype.card {l : X.L ⊕ Y.L // l ≠ Sum.inr q} = _
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_sum, hXc, hYc]
      change _ = a.length + b.length + 1
      omega
    · have hs := not_hasCycle_stack hX.2 hY.2
      exact (word_fuse_leg (X.stack Y) Sum.inl_ne_inr R hs hne (X.stack Y).site _
          (fun l => fuse_site (X.stack Y) Sum.inl_ne_inr l)).trans
        (congrArg₂ (⁅·, ·⁆) ((word_stack_inl hs R p).trans hXw)
          ((word_stack_inr hs R q).trans hYw))

end TangleDiagram

end Jacobi

end

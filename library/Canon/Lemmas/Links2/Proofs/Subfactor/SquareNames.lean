/-
Squares of graphs without multiple edges as the four graphs of a pair of principal graphs.
-/
import Canon.Lemmas.Links2.PrincipalGraphPair.Basic
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquareSwap

/-!
# Four graphs and squares with named vertices

`SmallIndexSubfactors.Square` lists four graphs without multiple edges around a square and the
weights of their vertices, `Published2.Paragroup.FourGraphs` is the official notion.  Four graphs
are those of a square if their vertices can be named so that edges and weights agree.

## Main definitions

* `Published2.Links.SquareNames.AreGraphsOf`: four graphs are those of a square.

## Main results

* `Published2.Links.SquareNames.AreGraphsOf.eq`: the square is determined by the four graphs.
* `Published2.Links.SquareNames.AreGraphsOf.isCell_iff`: the cells of the square.
* `Published2.Links.SquareNames.AreGraphsOf.swap`: the pair of the dual subfactor.
-/

namespace Published2.Links.SquareNames

open SmallIndexSubfactors Published2.PointedGraph Paragroup

variable {X Y Z U V W : Type}

/-- The four graphs `Γ` are those of the square `G` when the vertices above are named by `e` and
those below by `f`. -/
structure AreGraphsOf (Γ : FourGraphs V W) (G : Square X Y Z U) (e : X ⊕ Y ≃ V)
    (f : Z ⊕ U ≃ W) : Prop where
  /-- The colours of the vertices above. -/
  upper_side : ∀ v, Γ.upper.side (e v) = v.isRight
  /-- The colours of the vertices below. -/
  lower_side : ∀ w, Γ.lower.side (f w) = w.isRight
  /-- The edges of the upper graph. -/
  top : ∀ x y, Γ.upper.adj (e (.inl x)) (e (.inr y)) = (G.top x y).toNat
  /-- The edges of the lower graph. -/
  bottom : ∀ z u, Γ.lower.adj (f (.inl z)) (f (.inr u)) = (G.bottom z u).toNat
  /-- The vertical edges on the left. -/
  left : ∀ x z, Fintype.card (Γ.Edge (e (.inl x)) (f (.inl z))) = (G.left x z).toNat
  /-- The vertical edges on the right. -/
  right : ∀ y u, Fintype.card (Γ.Edge (e (.inr y)) (f (.inr u))) = (G.right y u).toNat
  /-- The weights of the vertices above. -/
  upperWeight : ∀ v, Γ.upperWeight (e v) = Sum.elim G.wX G.wY v
  /-- The weights of the vertices below. -/
  lowerWeight : ∀ w, Γ.lowerWeight (f w) = Sum.elim G.wZ G.wU w

section Pair

variable (P : PrincipalGraphPair V W) {d : V ⊕ W → ℝ} (hd : ∀ x, 0 < d x)

theorem upper_side_iff (v : V) :
    (P.fourGraphs d hd).upper.side v = true ↔ v ∈ oddVertices P.principal := by
  classical exact decide_eq_true_iff

theorem lower_side_iff (w : W) :
    (P.fourGraphs d hd).lower.side w = true ↔ w ∈ evenVertices P.dualPrincipal := by
  classical exact decide_eq_true_iff

/-- The vertical edges of the dual pair. -/
theorem card_edge_swap (v : V) (w : W) :
    Fintype.card ((P.swap.fourGraphs (fun x => d x.swap) fun _ => hd _).Edge w v) =
      Fintype.card ((P.fourGraphs d hd).Edge v w) := by
  rw [PrincipalGraphPair.card_edge_fourGraphs, PrincipalGraphPair.card_edge_fourGraphs, P.adj_comm]
  simp only [PrincipalGraphPair.swap, Sum.swap_inl, Sum.swap_inr]
  cases P.dual (.inr w) <;> cases P.dual (.inl v) <;> rfl

end Pair

namespace AreGraphsOf

variable {e : X ⊕ Y ≃ V} {f : Z ⊕ U ≃ W}

/-- Four graphs with named vertices are those of at most one square. -/
theorem eq {Γ : FourGraphs V W} {G G' : Square X Y Z U} (h : AreGraphsOf Γ G e f)
    (h' : AreGraphsOf Γ G' e f) : G = G' := by
  have key : ∀ {b b' : Bool} {n : ℕ}, n = b.toNat → n = b'.toNat → b = b' := by
    rintro (_ | _) (_ | _) n h h' <;> simp_all
  have h1 := fun x y => key (h.top x y) (h'.top x y)
  have h2 := fun x z => key (h.left x z) (h'.left x z)
  have h3 := fun y u => key (h.right y u) (h'.right y u)
  have h4 := fun z u => key (h.bottom z u) (h'.bottom z u)
  have h5 := fun v => (h.upperWeight v).symm.trans (h'.upperWeight v)
  have h6 := fun w => (h.lowerWeight w).symm.trans (h'.lowerWeight w)
  cases G
  cases G'
  rw [Square.mk.injEq]
  exact ⟨funext₂ h1, funext₂ h2, funext₂ h3, funext₂ h4, funext fun x => h5 (.inl x),
    funext fun y => h5 (.inr y), funext fun z => h6 (.inl z), funext fun u => h6 (.inr u)⟩

/-- Four vertices span a cell of the square when their names span a cell of the four graphs. -/
theorem isCell_iff {Γ : FourGraphs V W} {G : Square X Y Z U} (h : AreGraphsOf Γ G e f) (x : X)
    (u : U) (z : Z) (y : Y) :
    G.IsCell x u z y ↔ Nonempty (Fin (Γ.upper.adj (e (.inl x)) (e (.inr y)))) ∧
      Nonempty (Γ.Edge (e (.inl x)) (f (.inl z))) ∧ Nonempty (Γ.Edge (e (.inr y)) (f (.inr u))) ∧
      Nonempty (Fin (Γ.lower.adj (f (.inl z)) (f (.inr u)))) := by
  rw [← Fin.pos_iff_nonempty, ← Fin.pos_iff_nonempty, ← Fintype.card_pos_iff,
    ← Fintype.card_pos_iff, h.top, h.bottom, h.left, h.right, Square.IsCell]
  cases G.top x y <;> cases G.left x z <;> cases G.right y u <;> cases G.bottom z u <;> simp

/-- The four graphs of the pair of the dual subfactor are those of the square with its rows
exchanged. -/
theorem swap {P : PrincipalGraphPair V W} {d : V ⊕ W → ℝ} {hd : ∀ x, 0 < d x}
    {S : GradedSquare X Y Z U} (h : AreGraphsOf (P.fourGraphs d hd) S.toSquare e f)
    (hl : ∀ x z, S.left x z → S.dZ z ≤ S.dX x + 1) (hr : ∀ y u, S.right y u → S.dU u ≤ S.dY y + 1) :
    AreGraphsOf (P.swap.fourGraphs (fun x => d x.swap) fun _ => hd _) (S.swap hl hr).toSquare
      ((Equiv.sumComm U Z).trans f) ((Equiv.sumComm Y X).trans e) where
  upper_side w := by
    have h1 := (lower_side_iff P hd _).symm.trans (Bool.eq_iff_iff.1 (h.lower_side w.swap))
    refine Bool.eq_iff_iff.2 ((upper_side_iff P.swap _ _).trans ((mem_oddVertices_iff_notMem
      (depth_ne_top P.isConnected_dualPrincipal _)).trans ((not_congr h1).trans ?_)))
    cases w <;> simp
  lower_side v := by
    have h1 := (upper_side_iff P hd _).symm.trans (Bool.eq_iff_iff.1 (h.upper_side v.swap))
    have h2 := mem_oddVertices_iff_notMem (depth_ne_top P.isConnected_principal (e v.swap))
    refine Bool.eq_iff_iff.2 ((lower_side_iff P.swap _ _).trans
      ((not_iff_comm.1 h2.symm).symm.trans ((not_congr h1).trans ?_)))
    cases v <;> simp
  top u z := (P.dualPrincipal.adj_comm _ _).trans (h.bottom z u)
  bottom y x := (P.principal.adj_comm _ _).trans (h.top x y)
  left u y := (card_edge_swap P hd _ _).trans (h.right y u)
  right z x := (card_edge_swap P hd _ _).trans (h.left x z)
  upperWeight w := by
    refine (h.lowerWeight w.swap).trans ?_
    cases w <;> rfl
  lowerWeight v := by
    refine (h.upperWeight v.swap).trans ?_
    cases v <;> rfl

end AreGraphsOf

end Published2.Links.SquareNames

import Canon.Lemmas.Links2.Paragroup.SimpleEdges
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.VertFrame

/-!
# The cells of two rows of a standard lattice

Frames of the first two rows of a `λ`-lattice and a frame between them give a complex number to
every square of edges. These cells are the values of an official biunitary connection on the four
graphs of the two rows.

## Main definitions and results

* `Published2.Links.VertFrame.fourGraphs`: the four graphs of two rows.
* `Published2.Links.VertFrame.connection`: the connection of a frame.
* `Published2.Links.VertFrame.isBiunitary_connection`: it is biunitary.
* `Published2.Links.VertFrame.existsUnique_connection`: its values are the cells.
-/

open SmallIndexSubfactors LambdaLattice Published2.Paragroup
open scoped ComplexConjugate

namespace Published2.Links.VertFrame

/-- The graph of a row, with one edge between adjacent vertices. The argument `p` is the parity of
the depths on the side `false`. -/
def graph (G : GradedShape) (p : ℕ) : BipartiteMultigraph G.V where
  adj a b := if G.adj a b then 1 else 0
  adj_comm a b := if_congr ⟨G.adj_symm, G.adj_symm⟩ rfl rfl
  side a := decide ((G.depth a + p) % 2 = 1)
  side_ne a b h := by
    have hab : G.adj a b := by
      by_contra h'
      exact h (if_neg h')
    have := G.depth_adj hab
    simp only [ne_eq, decide_eq_decide]
    omega

variable {G H : GradedShape}

/-- The four graphs of two rows: the graphs of the rows and the vertical edges between them, with
the weights of the vertices. -/
def fourGraphs (V : VertShape G H) : FourGraphs G.V H.V where
  upper := graph G 0
  lower := graph H 1
  Edge a c := Fin (if V.vadj a c then 1 else 0)
  side_eq a c e := by
    have hac : V.vadj a c := by
      by_contra h
      exact absurd e.pos (by rw [if_neg h]; exact lt_irrefl 0)
    have h1 := V.at_succ hac (GradedShape.at_depth c)
    unfold GradedShape.At at h1
    simp only [graph, decide_eq_decide]
    omega
  upperWeight := G.weight
  lowerWeight := H.weight
  upperWeight_pos := G.weight_pos
  lowerWeight_pos := H.weight_pos

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  {F : RowFrame L 0 G} {F' : RowFrame L 1 H} {V : VertShape G H}

/-- The connection of a frame between two rows: its value on a cell is the cell of the frame with
the same corners, read from the other side. -/
noncomputable def connection (U : VertFrame F F' V) : (fourGraphs V).Connection :=
  fun a b c d _ _ _ _ => U.cell b a d c

/-- Four graphs of rows have no multiple edges. -/
theorem isSimple_fourGraphs (V : VertShape G H) : (fourGraphs V).IsSimple where
  upper a b := by
    show (if G.adj a b then 1 else 0) ≤ 1
    split_ifs <;> simp
  lower c d := by
    show (if H.adj c d then 1 else 0) ≤ 1
    split_ifs <;> simp
  vertical a c := by
    refine (Fintype.card_fin _).trans_le ?_
    split_ifs <;> simp

/-- **The connection of a frame is biunitary.** -/
theorem isBiunitary_connection (U : VertFrame F F' V) : (connection U).IsBiunitary := by
  have hV : ∀ a c, Fintype.card ((fourGraphs V).Edge a c) = if V.vadj a c then 1 else 0 :=
    fun a c => Fintype.card_fin _
  have hG : ∀ a b, (fourGraphs V).upper.adj a b = if G.adj a b then 1 else 0 := fun _ _ => rfl
  have hH : ∀ c d, (fourGraphs V).lower.adj c d = if H.adj c d then 1 else 0 := fun _ _ => rfl
  refine FourGraphs.isBiunitary_of_corners (isSimple_fourGraphs V) _ (fun a b c d => U.cell b a d c)
    (fun _ _ _ _ _ _ _ _ => rfl) (fun a d c c' h h' => ?_) (fun a d b b' h h' => ?_)
    fun a b c d h => ?_
  · simp only [hV, hH, ne_eq, mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false, not_or,
      not_not] at h h'
    rw [← if_congr (eq_comm (a := c')) rfl rfl,
      ← U.sum_conj_cell_mul (H.adj_symm h'.2) (H.adj_symm h.2) h'.1 h.1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hG, hV, mul_comm (U.cell b a d c)]
    by_cases hb : G.adj a b ∧ V.vadj b d
    · simp [hb]
    · have h0 : U.cell b a d c = 0 := if_neg fun hs => hb ⟨G.adj_symm hs.1, hs.2.2.1⟩
      rw [h0, mul_zero, mul_zero]
  · simp only [hV, hG, ne_eq, mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false, not_or,
      not_not] at h h'
    rw [← if_congr (eq_comm (a := b')) rfl rfl,
      ← U.sum_cell_mul_conj (G.adj_symm h'.1) (G.adj_symm h.1) h'.2 h.2]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hH, hV, mul_comm (conj _)]
    by_cases hc : V.vadj a c ∧ H.adj c d
    · simp [hc]
    · have h0 : U.cell b' a d c = 0 := if_neg fun hs => hc ⟨hs.2.2.2, H.adj_symm hs.2.1⟩
      rw [h0, zero_mul, mul_zero]
  · simp only [hV, hG, hH, ne_eq, mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false, not_or,
      not_not] at h
    obtain ⟨⟨⟨hab, hac⟩, hbd⟩, hcd⟩ := h
    rw [U.cell_flip (a := b) (b := a) (c := d) (d := c) ⟨G.adj_symm hab, H.adj_symm hcd, hbd, hac⟩]
    have ha := G.weight_pos a
    have hb := G.weight_pos b
    have hc := H.weight_pos c
    have hd := H.weight_pos d
    have hm := L.modulus_pos
    rw [GradedShape.foldRatio, GradedShape.foldRatio, ← Complex.ofReal_div,
      ← Real.sqrt_div (by positivity)]
    refine congrArg (fun r : ℝ => ((√r : ℝ) : ℂ) * _) ?_
    show L.modulus * H.weight d / H.weight c / (L.modulus * G.weight b / G.weight a) =
      G.weight a * H.weight d / (G.weight b * H.weight c)
    field_simp

/-- **Cells and connections.** For every frame between the first two rows of a `λ`-lattice exactly
one biunitary connection on the four graphs of the rows has the cells of the frame as its values,
read from the other side. The cells of four vertices that span no square are zero. -/
theorem existsUnique_connection (U : VertFrame F F' V) :
    (∃! α : (fourGraphs V).Connection, α.IsBiunitary ∧
      ∀ ⦃a b c d⦄ (k : Fin ((fourGraphs V).upper.adj a b)) (m : (fourGraphs V).Edge a c)
        (n : (fourGraphs V).Edge b d) (l : Fin ((fourGraphs V).lower.adj c d)),
        α k m n l = U.cell b a d c) ∧
      ∀ a b c d, ¬ V.IsSquare a b c d → U.cell a b c d = 0 := by
  refine ⟨⟨connection U, ⟨isBiunitary_connection U, fun _ _ _ _ _ _ _ _ => rfl⟩, fun α hα => ?_⟩,
    fun a b c d h => if_neg h⟩
  funext a b c d k m n l
  exact hα.2 k m n l

/-- **Cells at a level.** At every level at which the lower right corner of a cell occurs, the cell
of the frame at this level is the value of the same connection. -/
theorem cellAt_eq_connection (U : VertFrame F F' V) ⦃a b : G.V⦄ ⦃c d : H.V⦄
    (k : Fin ((fourGraphs V).upper.adj a b)) (m : (fourGraphs V).Edge a c)
    (n : (fourGraphs V).Edge b d) (l : Fin ((fourGraphs V).lower.adj c d)) {j : ℕ} (hd : H.At d j) :
    U.cellAt b a d c j = connection U k m n l := by
  have h : ∀ {p : Prop} [Decidable p], Fin (if p then 1 else 0) → p := fun {p} _ i => by
    by_contra hp
    exact absurd i.pos (by rw [if_neg hp]; exact lt_irrefl 0)
  exact U.cellAt_eq_cell ⟨G.adj_symm (h k), H.adj_symm (h l), h n, h m⟩ hd

end Published2.Links.VertFrame

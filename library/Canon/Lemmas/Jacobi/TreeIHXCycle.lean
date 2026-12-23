import Canon.Jacobi.TreeDiagram
import Mathlib.Logic.Equiv.Basic

/-!
# The IHX exchange does not create cycles

For an edge joining slot `0` of a trivalent vertex `v` to slot `0` of another trivalent vertex
`w`, exchanging the partners of slot `2` of `v` and of slot `j` of `w` (`j = 1` or `2`) gives a
graph with the same contraction of that edge; so it has a cycle only if the original graph has.

The proof compares both graphs with the contraction: for a pairing of half-edges, a map `vtx`
from the half-edges to vertices and an edge `a₀ — b₀` between two different vertices, the walks
that never turn back are compared with those of the graph in which the two ends of the edge are
merged by a map `c` of the vertices and the edge is removed.
-/

namespace Jacobi

namespace Diagram

section Contraction

variable {H T T' : Type*} (pair : H → H) (vtx : H → T) (c : T → T') (a₀ b₀ : H)

/-- A step of a walk that does not turn back, for any assignment `vtx` of vertices to the
half-edges. -/
def StepOf (x y : H) : Prop :=
  vtx y = vtx (pair x) ∧ y ≠ pair x

/-- A step of a walk that does not turn back in the graph in which the edge `a₀ — b₀` is
contracted: its two half-edges are removed and the vertices are merged by `c`. -/
def ContractedStep (x y : H) : Prop :=
  (x ≠ a₀ ∧ x ≠ b₀) ∧ (y ≠ a₀ ∧ y ≠ b₀) ∧ c (vtx y) = c (vtx (pair x)) ∧ y ≠ pair x

variable {pair vtx c a₀ b₀}

/-- A step in the contracted graph is one or two steps in the graph. -/
theorem ContractedStep.transGen (hpair : ∀ x, pair (pair x) = x) (hab : pair a₀ = b₀)
    (hc : ∀ t t', c t = c t' →
      t = t' ∨ (t = vtx a₀ ∧ t' = vtx b₀) ∨ (t = vtx b₀ ∧ t' = vtx a₀))
    {x y : H} (h : ContractedStep pair vtx c a₀ b₀ x y) :
    Relation.TransGen (StepOf pair vtx) x y := by
  obtain ⟨⟨hxa, hxb⟩, ⟨hya, hyb⟩, hcxy, hne⟩ := h
  have hba : pair b₀ = a₀ := by rw [← hab, hpair]
  rcases hc _ _ hcxy with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Relation.TransGen.single ⟨h, hne⟩
  · refine Relation.TransGen.head (b := b₀) ⟨h2.symm, fun hb => hxa ?_⟩
      (Relation.TransGen.single ⟨by rw [hba]; exact h1, by rw [hba]; exact hya⟩)
    rw [← hpair x, ← hb, hba]
  · refine Relation.TransGen.head (b := a₀) ⟨h2.symm, fun ha => hxb ?_⟩
      (Relation.TransGen.single ⟨by rw [hab]; exact h1, by rw [hab]; exact hyb⟩)
    rw [← hpair x, ← ha, hab]

/-- A closed walk of the contracted graph gives a closed walk of the graph. -/
theorem exists_transGen_stepOf_of_contractedStep (hpair : ∀ x, pair (pair x) = x)
    (hab : pair a₀ = b₀)
    (hc : ∀ t t', c t = c t' →
      t = t' ∨ (t = vtx a₀ ∧ t' = vtx b₀) ∨ (t = vtx b₀ ∧ t' = vtx a₀))
    (h : ∃ x, Relation.TransGen (ContractedStep pair vtx c a₀ b₀) x x) :
    ∃ x, Relation.TransGen (StepOf pair vtx) x x := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, Relation.TransGen.closed (fun _ _ h => ContractedStep.transGen hpair hab hc h) x x hx⟩

/-- After a step along the contracted edge the walk is on another edge. -/
theorem StepOf.ne_of_eq_or (hpair : ∀ x, pair (pair x) = x) (hab : pair a₀ = b₀)
    (hv : vtx a₀ ≠ vtx b₀) {e y : H} (he : e = a₀ ∨ e = b₀) (h : StepOf pair vtx e y) :
    y ≠ a₀ ∧ y ≠ b₀ := by
  have hba : pair b₀ = a₀ := by rw [← hab, hpair]
  rcases he with rfl | rfl
  · rw [StepOf, hab] at h
    exact ⟨fun hy => hv (by rw [← hy]; exact h.1), h.2⟩
  · rw [StepOf, hba] at h
    exact ⟨h.2, fun hy => hv (by rw [← hy]; exact h.1.symm)⟩

/-- A walk of the graph that starts off the contracted edge is a walk of the contracted graph as
far as its last step off that edge. -/
theorem transGen_contractedStep_of_stepOf (hpair : ∀ x, pair (pair x) = x) (hab : pair a₀ = b₀)
    (hv : vtx a₀ ≠ vtx b₀) (hcv : c (vtx a₀) = c (vtx b₀)) {x y : H} (hx : x ≠ a₀ ∧ x ≠ b₀)
    (h : Relation.TransGen (StepOf pair vtx) x y) :
    ((y ≠ a₀ ∧ y ≠ b₀) → Relation.TransGen (ContractedStep pair vtx c a₀ b₀) x y) ∧
      ((y = a₀ ∨ y = b₀) → ∀ y', StepOf pair vtx y y' →
        Relation.TransGen (ContractedStep pair vtx c a₀ b₀) x y') := by
  have hba : pair b₀ = a₀ := by rw [← hab, hpair]
  -- two steps through the contracted edge are one contracted step
  have key : ∀ {u e y' : H}, (u ≠ a₀ ∧ u ≠ b₀) → (e = a₀ ∨ e = b₀) → StepOf pair vtx u e →
      StepOf pair vtx e y' → ContractedStep pair vtx c a₀ b₀ u y' := by
    intro u e y' hu he hue hey
    refine ⟨hu, StepOf.ne_of_eq_or hpair hab hv he hey, ?_, ?_⟩
    · rcases he with rfl | rfl
      · rw [StepOf, hab] at hey
        rw [hey.1, ← hue.1, hcv]
      · rw [StepOf, hba] at hey
        rw [hey.1, ← hue.1, hcv]
    · rcases he with rfl | rfl
      · rw [StepOf, hab] at hey
        intro hy
        exact hv (by rw [hue.1, ← hy, hey.1])
      · rw [StepOf, hba] at hey
        intro hy
        exact hv (by rw [hue.1, ← hy, hey.1])
  induction h with
  | single hxy =>
    rename_i y
    refine ⟨fun hy => Relation.TransGen.single ⟨hx, hy, by rw [hxy.1], hxy.2⟩, fun he y' hy' => ?_⟩
    exact Relation.TransGen.single (key hx he hxy hy')
  | tail hxb hby ih =>
    rename_i b y
    by_cases hb : b ≠ a₀ ∧ b ≠ b₀
    · refine ⟨fun hy => (ih.1 hb).tail ⟨hb, hy, by rw [hby.1], hby.2⟩, fun he y' hy' => ?_⟩
      exact (ih.1 hb).tail (key hb he hby hy')
    · have hb' : b = a₀ ∨ b = b₀ := by
        by_contra hcon
        exact hb ⟨fun h => hcon (Or.inl h), fun h => hcon (Or.inr h)⟩
      have hy := StepOf.ne_of_eq_or hpair hab hv hb' hby
      exact ⟨fun _ => ih.2 hb' y hby, fun he => absurd he (by tauto)⟩

/-- A closed walk of the graph gives a closed walk of the contracted graph. -/
theorem exists_transGen_contractedStep_of_stepOf (hpair : ∀ x, pair (pair x) = x)
    (hab : pair a₀ = b₀) (hv : vtx a₀ ≠ vtx b₀) (hcv : c (vtx a₀) = c (vtx b₀))
    (h : ∃ x, Relation.TransGen (StepOf pair vtx) x x) :
    ∃ x, Relation.TransGen (ContractedStep pair vtx c a₀ b₀) x x := by
  obtain ⟨x, hx⟩ := h
  by_cases hxe : x ≠ a₀ ∧ x ≠ b₀
  · exact ⟨x, (transGen_contractedStep_of_stepOf hpair hab hv hcv hxe hx).1 hxe⟩
  · have hxe' : x = a₀ ∨ x = b₀ := by
      by_contra hcon
      exact hxe ⟨fun h => hcon (Or.inl h), fun h => hcon (Or.inr h)⟩
    obtain ⟨y, hxy, hyx⟩ := Relation.TransGen.head'_iff.mp hx
    have hy := StepOf.ne_of_eq_or hpair hab hv hxe' hxy
    exact ⟨y, (transGen_contractedStep_of_stepOf hpair hab hv hcv hy
      (Relation.TransGen.tail' hyx hxy)).1 hy⟩

end Contraction

variable {V L : Type*} [DecidableEq V] [DecidableEq L]

/-- An IHX exchange at an edge between two distinct trivalent vertices creates no cycle. Applied
to the exchanged graph, in which the same edge joins the same slots, it shows that the two graphs
have cycles together. -/
theorem HasCycle.of_conj_swap_ihx (D : Diagram V L) {v w : V} (hvw : v ≠ w)
    (hD : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) {j : Fin 3} (hj : j ≠ 0)
    (h : (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).HasCycle) : D.HasCycle := by
  set g : Equiv.Perm (HalfEdge V L) := Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)) with hg
  -- the map of the vertices that merges `w` into `v`
  let c : V ⊕ L → V ⊕ L := fun t => if t = Sum.inl w then Sum.inl v else t
  have hc : ∀ t t', c t = c t' →
      t = t' ∨ (t = Sum.inl v ∧ t' = Sum.inl w) ∨ (t = Sum.inl w ∧ t' = Sum.inl v) := by
    intro t t' htt
    simp only [c] at htt
    split_ifs at htt with h1 h2 h2
    · exact Or.inl (h1.trans h2.symm)
    · exact Or.inr (Or.inr ⟨h1, htt.symm⟩)
    · exact Or.inr (Or.inl ⟨htt, h2⟩)
    · exact Or.inl htt
  have hga : g (Sum.inl (v, 0)) = Sum.inl (v, 0) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hvw])
  have hgb : g (Sum.inl (w, 0)) = Sum.inl (w, 0) :=
    Equiv.swap_apply_of_ne_of_ne (by simp [hvw.symm]) (by simp [hj.symm])
  have hgg : ∀ x, g (g x) = x := fun x => Equiv.swap_apply_self _ _ x
  -- the exchange does not change the vertices of the contracted graph
  have hcg : ∀ x, c (vertexOf (g x)) = c (vertexOf x) := by
    intro x
    by_cases h1 : x = Sum.inl (v, 2)
    · rw [h1, hg, Equiv.swap_apply_left]; simp [c, vertexOf]
    · by_cases h2 : x = Sum.inl (w, j)
      · rw [h2, hg, Equiv.swap_apply_right]; simp [c, vertexOf]
      · rw [hg, Equiv.swap_apply_of_ne_of_ne h1 h2]
  -- a closed walk of the exchanged graph, with the half-edges renamed by `g`
  obtain ⟨x, hx⟩ := h
  have h1 : ∃ y, Relation.TransGen (StepOf D.pair (vertexOf ∘ g)) y y := by
    refine ⟨g x, Relation.TransGen.lift g (fun a b hab => ?_) x x hx⟩
    obtain ⟨hab1, hab2⟩ := hab
    rw [map_pair, Equiv.symm_swap] at hab1 hab2
    refine ⟨by simpa only [Function.comp_apply, hgg] using hab1, fun hb => hab2 ?_⟩
    rw [← hb, hgg]
  have h2 := exists_transGen_contractedStep_of_stepOf (c := c) D.pair_pair hD
    (by simp only [Function.comp_apply, hga, hgb, vertexOf]; simp [hvw])
    (by simp only [Function.comp_apply, hga, hgb, vertexOf]; simp [c]) h1
  have h3 : ∃ y, Relation.TransGen
      (ContractedStep D.pair vertexOf c (Sum.inl (v, 0)) (Sum.inl (w, 0))) y y := by
    obtain ⟨y, hy⟩ := h2
    refine ⟨y, Relation.TransGen.mono (fun a b hab => ?_) y y hy⟩
    obtain ⟨ha, hb, hcab, hne⟩ := hab
    exact ⟨ha, hb, by simpa only [Function.comp_apply, hcg] using hcab, hne⟩
  exact exists_transGen_stepOf_of_contractedStep D.pair_pair hD
    (fun t t' htt => by simpa [vertexOf] using hc t t' htt) h3

end Diagram

end Jacobi

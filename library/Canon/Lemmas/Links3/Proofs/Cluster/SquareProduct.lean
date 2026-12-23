import Canon.Published3.Cluster.SquareProduct
import Canon.RingTheory.ClusterAlgebra.BlockDecomposable

/-!
# Two definitions of the square product of quivers

`ClusterAlgebra.squareProduct` gives the numbers of arrows of the square product of two graphs with
2-colourings; `Published3.Cluster.squareProduct` gives the exchange matrix of the square product of
two alternating quivers.  A 2-coloured graph is an alternating quiver: its arrows run from one
colour to the other.

## Main definition and result

* `quiver`: the exchange matrix of a 2-coloured graph.
* `squareProduct_eq`: the two square products agree.
* `exists_quiver_eq`: every alternating quiver without multiple arrows is one of a 2-coloured graph.
-/

namespace Published3.Links.Cluster

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {G : SimpleGraph I}
  {H : SimpleGraph J} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- The exchange matrix of the alternating quiver of a 2-coloured graph whose arrows run from the
vertices of the colour `false` to those of the colour `true`. -/
def quiver (c : G.Coloring Bool) : Matrix I I ℤ :=
  Matrix.of fun i i' => if G.Adj i i' then (if c i then -1 else 1) else 0

omit [Fintype I] [DecidableEq I] in
/-- A vertex of such a quiver is a sink exactly when its colour is `true`. -/
theorem quiver_nonpos_iff {c : G.Coloring Bool} {i : I} (hc : (∀ i', ¬ G.Adj i i') → c i = true) :
    (∀ i', quiver c i i' ≤ 0) ↔ c i = true := by
  constructor
  · intro h
    by_contra hi
    refine hi (hc fun i' hi' => ?_)
    have := h i'
    rw [quiver, Matrix.of_apply, if_pos hi', if_neg hi] at this
    exact absurd this (by norm_num)
  · intro h i'
    rw [quiver, Matrix.of_apply, if_pos h]
    split_ifs <;> simp

/-- **The two square products agree.**  For 2-colourings of two graphs in which the vertices
without edges have the colour `true`, the arrows of `ClusterAlgebra.squareProduct` are those of the
square product of the two alternating quivers, the arrows of the second quiver running from the
colour `true` to the colour `false`. -/
theorem squareProduct_eq (c : G.Coloring Bool) (d : H.Coloring Bool)
    (hc : ∀ i, (∀ i', ¬ G.Adj i i') → c i = true) (hd : ∀ j, (∀ j', ¬ H.Adj j j') → d j = true)
    (x y : I × J) :
    (ClusterAlgebra.squareProduct c d x y : ℤ) - ClusterAlgebra.squareProduct c d y x =
      Cluster.squareProduct (quiver c) (-quiver d) x y := by
  obtain ⟨i, j⟩ := x
  obtain ⟨i', j'⟩ := y
  have h1 := quiver_nonpos_iff (hc i)
  have h2 : (∀ b, 0 ≤ (-quiver d) j b) ↔ d j = true := by
    rw [← quiver_nonpos_iff (hd j)]
    exact forall_congr' fun b => neg_nonneg
  simp only [Cluster.squareProduct, ClusterAlgebra.squareProduct, Matrix.of_apply, h1, h2]
  by_cases hi : i = i'
  · subst hi
    simp only [SimpleGraph.irrefl, false_and, and_false, false_or, true_and, if_true, quiver,
      Matrix.neg_apply, Matrix.of_apply]
    by_cases hj : H.Adj j j'
    · have := d.valid hj
      simp only [hj, hj.symm, true_and, if_true]
      cases hci : c i <;> cases hdj : d j <;> cases hdj' : d j' <;> simp_all
    · have hj' : ¬ H.Adj j' j := fun h => hj h.symm
      simp [hj, hj']
  · by_cases hj : j = j'
    · subst hj
      simp only [if_neg hi, SimpleGraph.irrefl, false_and, and_false, or_false, true_and, if_true,
        quiver, Matrix.of_apply]
      by_cases h : G.Adj i i'
      · have := c.valid h
        simp only [h, h.symm, true_and, if_true]
        cases hci : c i <;> cases hci' : c i' <;> cases hdj : d j <;> simp_all
      · have h' : ¬ G.Adj i' i := fun hh => h hh.symm
        simp [h, h']
    · simp [hi, hj, Ne.symm hi, Ne.symm hj]

omit [Fintype I] [DecidableEq I] in
/-- **All alternating quivers without multiple arrows** come from 2-coloured graphs whose vertices
without edges have the colour `true`. -/
theorem exists_quiver_eq {B : Matrix I I ℤ} (hB : ∀ i i', B i' i = -B i i')
    (h1 : ∀ i i', |B i i'| ≤ 1) (halt : ∀ i, (∀ i', B i i' ≤ 0) ∨ ∀ i', 0 ≤ B i i') :
    ∃ (G : SimpleGraph I) (_ : DecidableRel G.Adj) (c : G.Coloring Bool),
      (∀ i, (∀ i', ¬ G.Adj i i') → c i = true) ∧ quiver c = B := by
  classical
  obtain ⟨G, hG⟩ : ∃ G : SimpleGraph I, ∀ i i', G.Adj i i' ↔ B i i' ≠ 0 :=
    ⟨{ Adj := fun i i' => B i i' ≠ 0
       symm := ⟨fun i i' h => by rw [hB]; exact neg_ne_zero.2 h⟩
       loopless := ⟨fun i h => h (by have := hB i i; omega)⟩ }, fun _ _ => Iff.rfl⟩
  have hne : ∀ i i', G.Adj i i' → decide (∀ k, B i k ≤ 0) ≠ decide (∀ k, B i' k ≤ 0) := by
    intro i i' h e
    have h0 := (hG i i').1 h
    have e' := decide_eq_decide.1 e
    have hB' := hB i i'
    rcases halt i with hi | hi
    · have h1 := hi i'
      have h2 := e'.1 hi i
      omega
    · have h1 := hi i'
      rcases halt i' with hi' | hi'
      · have h2 := e'.2 hi' i'
        omega
      · have h2 := hi' i
        omega
  obtain ⟨c, hc⟩ : ∃ c : G.Coloring Bool, ∀ i, c i = true ↔ ∀ i', B i i' ≤ 0 :=
    ⟨SimpleGraph.Coloring.mk (fun i => decide (∀ i', B i i' ≤ 0)) fun {i i'} => hne i i',
      fun i => decide_eq_true_iff⟩
  refine ⟨G, Classical.decRel _, c, fun i hi => (hc i).2 fun i' =>
    (not_not.1 fun h => hi i' ((hG i i').2 h)).le, ?_⟩
  ext i i'
  have h := abs_le.1 (h1 i i')
  rw [quiver, Matrix.of_apply]
  by_cases h0 : G.Adj i i'
  · have h0' := (hG i i').1 h0
    rw [if_pos h0]
    by_cases hi : ∀ i', B i i' ≤ 0
    · rw [if_pos ((hc i).2 hi)]
      have := hi i'
      omega
    · rw [if_neg fun hh => hi ((hc i).1 hh)]
      have := (halt i).resolve_left hi i'
      omega
  · rw [if_neg h0]
    exact (not_not.1 fun h => h0 ((hG i i').2 h)).symm

end Published3.Links.Cluster

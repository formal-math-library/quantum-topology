/-
The weights of an edge basis.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.OperationsDictionary
import Canon.Published.PlanarAlgebra.EdgeBasis

/-!
# The weights of an edge basis

In a subfactor planar algebra the traces of the projections of an edge basis are a positive
eigenvector of the adjacency matrix of the graph, and the eigenvalue is the loop parameter.
-/

noncomputable section

namespace Published.PlanarAlgebra

open ShadedPlanar PlanarEmbedding

universe u v

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)] {O : Operations P}
  {δ : ℝ} (h : IsSubfactor O δ) {s : Bool}

/-- Joining two elements is the action of the first one on the second one. -/
theorem towerSingle_join {k l m j : ℕ} (x : P (s, k)) (y : P (s, l)) (hk : j ≤ 2 * k)
    (hl : j ≤ 2 * l) (hm : k + l = m + j) :
    towerSingle (c := (s, m)) (join O j x y hk hl hm) =
      (subfactorCalculus h).act (2 * k - j) j (towerSingle (c := (s, k)) x)
        (towerSingle (c := (s, l)) y) := by
  rw [join, single_act_eq_towerWord h.toIsPlanarAlgebra, SliceCalculus.act_apply,
    (subfactorCalculus h).ins_zero_comm (towerSingle_mem (c := (s, k)) x)
      (towerSingle_mem (c := (s, l)) y) ⟨k, two_mul k⟩]
  simp only [joinTangle, towerWord, List.foldl_cons, foldl_maxes, towerStep]
  rw [towerIns_unit]
  rfl

variable {V : Type v} [Fintype V] {G : BipartiteMultigraph V} (B : EdgeBasis O G)

namespace EdgeBasis

include h in
/-- The traces of the projections are positive. -/
theorem weight_pos (v : V) : 0 < B.weight v := by
  obtain ⟨⟨hstar, hmul⟩, hne, -⟩ := B.isMinimalProjection v
  obtain ⟨r, hr, he⟩ := h.positive _ (B.proj v) hne
  rw [hstar, hmul] at he
  show 0 < (O.rightTrace (B.proj v)).re
  rwa [he]

include h in
/-- The trace of a projection is a real number. -/
theorem ofReal_weight (v : V) : (B.weight v : ℂ) = O.rightTrace (B.proj v) := by
  obtain ⟨⟨hstar, hmul⟩, hne, -⟩ := B.isMinimalProjection v
  obtain ⟨r, hr, he⟩ := h.positive _ (B.proj v) hne
  rw [hstar, hmul] at he
  show ((O.rightTrace (B.proj v)).re : ℂ) = _
  rw [he, Complex.ofReal_re]

/-- The element of a projection in the calculus of the planar algebra. -/
abbrev projBox (v : V) : Tower P false :=
  towerSingle (c := (false, B.depth v)) (B.proj v)

/-- The element of an edge in the calculus of the planar algebra. -/
abbrev edgeBox {v w : V} (i : Fin (G.adj v w)) : Tower P false :=
  towerSingle (c := (false, mid B.depth v w)) (B.box v w i)

/-- The points of the element of a projection. -/
theorem projBox_mem (v : V) :
    B.projBox v ∈ (subfactorCalculus h).gr false (B.depth v + B.depth v) := by
  rw [← two_mul]
  exact towerSingle_mem (c := (false, B.depth v)) _

/-- The points of the element of an edge. -/
theorem edgeBox_mem {v w : V} (i : Fin (G.adj v w)) :
    B.edgeBox i ∈ (subfactorCalculus h).gr false (B.depth w + (B.depth v + 1)) := by
  rw [show B.depth w + (B.depth v + 1) = 2 * mid B.depth v w by
    rw [two_mul_mid B.bodd_depth i]
    omega]
  exact towerSingle_mem (c := (false, mid B.depth v w)) _

/-- The maps of the edges between two vertices are orthonormal. -/
theorem act_adj_edgeBox {v w : V} (i j : Fin (G.adj v w)) :
    (subfactorCalculus h).act (B.depth w) (B.depth v + 1) (B.edgeBox i)
      ((subfactorCalculus h).adj (B.edgeBox j)) = if i = j then B.projBox w else 0 := by
  have e := congrArg (towerSingle (c := (false, B.depth w))) (B.mulStar_box v w i j)
  rw [mulStar, towerSingle_join h, towerSingle_star h
    (c := (false, mid B.depth v w)), two_mul_mid B.bodd_depth i,
    show B.depth v + B.depth w + 1 - (B.depth v + 1) = B.depth w by omega] at e
  rw [e]
  split_ifs
  · rfl
  · exact map_zero _

/-- The maps of the edges at a vertex are complete. -/
theorem sum_adj_act_edgeBox (v : V) :
    ∑ w, ∑ i : Fin (G.adj v w), (subfactorCalculus h).act (B.depth v + 1) (B.depth w)
      ((subfactorCalculus h).adj (B.edgeBox i)) (B.edgeBox i) =
      (subfactorCalculus h).cup (B.depth v) (B.projBox v) := by
  rw [← towerSingle_incl h, ← B.sum_starMul_box v, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [starMul, towerSingle_join h, towerSingle_star h
    (c := (false, mid B.depth v w)), two_mul_mid B.bodd_depth i,
    show B.depth v + B.depth w + 1 - B.depth w = B.depth v + 1 by omega]

include h in
/-- The weights are an eigenvector of the adjacency matrix. -/
theorem sum_adj_mul_weight (v : V) :
    ∑ w, (G.adj v w : ℝ) * B.weight w = δ * B.weight v := by
  set K := subfactorCalculus h
  have key := congrArg (fun y => K.coeff (K.contract 0 (B.depth v + 1) y))
    (B.sum_adj_act_edgeBox h v)
  have hsum : K.coeff (K.contract 0 (B.depth v + 1) (∑ w, ∑ i : Fin (G.adj v w),
      K.act (B.depth v + 1) (B.depth w) (K.adj (B.edgeBox i)) (B.edgeBox i))) =
      ∑ w, (G.adj v w : ℂ) * (B.weight w : ℂ) := by
    simp only [map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_congr rfl fun i _ => ?_, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hpar : Even (B.depth v + 1 + B.depth w) := ⟨mid B.depth v w, by
      have := two_mul_mid B.bodd_depth i; omega⟩
    rw [K.contract_act_comm hpar (K.adj_mem (by
      convert B.edgeBox_mem h i using 2; omega)) (B.edgeBox_mem h i), B.act_adj_edgeBox h i i,
      if_pos rfl, B.ofReal_weight h, trace_eq h]
  have hcup : K.coeff (K.contract 0 (B.depth v + 1) (K.cup (B.depth v) (B.projBox v))) =
      δ * (B.weight v : ℂ) := by
    rw [K.contract_add (B.depth v) 1 0, Nat.zero_add]
    show K.coeff (K.contract 0 _ (K.cap (B.depth v) (K.cup (B.depth v) (B.projBox v)))) = _
    rw [K.cap_cup_self (B.projBox_mem h v) (by omega), map_smul, map_smul, B.ofReal_weight h,
      trace_eq h, smul_eq_mul]
    rfl
  have := hsum.symm.trans (key.trans hcup)
  exact_mod_cast this

include h in
/-- The weights of an edge basis are a Perron–Frobenius eigenvector of the graph, and its
eigenvalue is the loop parameter. -/
theorem isPerronFrobenius_weight : G.IsPerronFrobenius δ B.weight :=
  ⟨h.pos_delta, B.weight_pos h, B.sum_adj_mul_weight h⟩

end EdgeBasis

end Published.PlanarAlgebra

import Canon.Published2.Paragroup.FourGraphs

/-!
# The Perron–Frobenius condition for the vertical edges

A biunitary connection forces the weights to satisfy the Perron–Frobenius condition for the vertical
edges with one factor along every connected component of the upper graph.

## Main results

* `Published2.Paragroup.FourGraphs.Connection.IsBiunitary.sum_normSq`: the columns have length one.
* `Published2.Paragroup.FourGraphs.Connection.IsBiunitary.mul_sum_lowerWeight`: the factor is the
  same at both ends of an upper edge.
-/

open scoped ComplexConjugate Matrix

namespace Published2.Paragroup.FourGraphs.Connection.IsBiunitary

variable {V W : Type} {Γ : FourGraphs V W} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {α : Γ.Connection}

/-- For a given upper edge and right edge, the squares of the absolute values of the cells add up to
one. -/
theorem sum_normSq (h : α.IsBiunitary) {a b : V} {d : W} (k : Fin (Γ.upper.adj a b))
    (n : Γ.Edge b d) : ∑ c, ∑ m : Γ.Edge a c, ∑ l, Complex.normSq (α k m n l) = 1 := by
  have key := congrFun₂ (h.conjTranspose_mul_block a d) ⟨b, k, n⟩ ⟨b, k, n⟩
  rw [Matrix.one_apply_eq, Matrix.mul_apply, Fintype.sum_sigma] at key
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one, ← key]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
  rfl

/-- For a given upper edge and left edge, the squares of the absolute values of the cells, weighted
by their lower right corners, add up to the product of the weights of the other ends over that of
the common one. -/
theorem sum_weight_normSq (h : α.IsBiunitary) {a b : V} {c : W} (k : Fin (Γ.upper.adj a b))
    (m : Γ.Edge a c) : ∑ d, ∑ n : Γ.Edge b d, ∑ l, Γ.lowerWeight d * Complex.normSq (α k m n l) =
      Γ.upperWeight b * Γ.lowerWeight c / Γ.upperWeight a := by
  have ha := Γ.upperWeight_pos a
  have hb := Γ.upperWeight_pos b
  have hc := Γ.lowerWeight_pos c
  have key := h.sum_normSq (k.cast (Γ.upper.adj_comm a b)) m
  have hterm : ∀ d (n : Γ.Edge b d) l, Complex.normSq (α (k.cast (Γ.upper.adj_comm a b)) n m
      (Fin.cast (Γ.lower.adj_comm c d) l)) =
      Γ.upperWeight a / (Γ.upperWeight b * Γ.lowerWeight c) *
        (Γ.lowerWeight d * Complex.normSq (α k m n l)) := by
    intro d n l
    have hd := Γ.lowerWeight_pos d
    rw [h.renormalization k m n l, map_mul, Complex.normSq_ofReal, Complex.normSq_conj,
      Real.mul_self_sqrt (by positivity)]
    ring
  have hsum : ∑ d, ∑ n : Γ.Edge b d, ∑ l, Complex.normSq (α (k.cast (Γ.upper.adj_comm a b)) n m l) =
      Γ.upperWeight a / (Γ.upperWeight b * Γ.lowerWeight c) *
        ∑ d, ∑ n : Γ.Edge b d, ∑ l, Γ.lowerWeight d * Complex.normSq (α k m n l) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun n _ => ?_
    rw [← Equiv.sum_comp (finCongr (Γ.lower.adj_comm c d))]
    exact Finset.sum_congr rfl fun l _ => hterm d n l
  rw [hsum] at key
  rw [eq_div_iff ha.ne']
  field_simp at key
  linarith

/-- The weights of the lower ends of the vertical edges at a vertex of the upper graph add up to the
same multiple of its weight at both ends of an upper edge. -/
theorem mul_sum_lowerWeight (h : α.IsBiunitary) {a b : V} (k : Fin (Γ.upper.adj a b)) :
    Γ.upperWeight b * ∑ c, Fintype.card (Γ.Edge a c) * Γ.lowerWeight c =
      Γ.upperWeight a * ∑ d, Fintype.card (Γ.Edge b d) * Γ.lowerWeight d := by
  have ha := (Γ.upperWeight_pos a).ne'
  have h1 : ∑ c, ∑ m : Γ.Edge a c, ∑ d, ∑ n : Γ.Edge b d, ∑ l,
      Γ.lowerWeight d * Complex.normSq (α k m n l) =
      Γ.upperWeight b / Γ.upperWeight a * ∑ c, Fintype.card (Γ.Edge a c) * Γ.lowerWeight c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl fun m _ => h.sum_weight_normSq k m, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  have h2 : ∑ c, ∑ m : Γ.Edge a c, ∑ d, ∑ n : Γ.Edge b d, ∑ l,
      Γ.lowerWeight d * Complex.normSq (α k m n l) =
      ∑ d, Fintype.card (Γ.Edge b d) * Γ.lowerWeight d := by
    rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
    rw [Finset.sum_congr rfl (g := fun _ => Γ.lowerWeight d)]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · intro n _
      simp only [← Finset.mul_sum]
      rw [h.sum_normSq k n, mul_one]
  rw [← h2, h1]
  field_simp

end Published2.Paragroup.FourGraphs.Connection.IsBiunitary

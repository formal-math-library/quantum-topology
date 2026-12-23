import Canon.Lemmas.Graph.SmallNorm.Arms

/-!
# Smith's theorem on the connected graphs of norm at most two

A connected graph without loops, finite or infinite and with multiple edges allowed, of norm at
most two is one of `A_n` (`n ≥ 1`), `D_n` (`n ≥ 4`), `E₆`, `E₇`, `E₈`, of their extended forms
`Ã_n`, `D̃_n`, `Ẽ₆`, `Ẽ₇`, `Ẽ₈`, or of `A_∞`, `A_{∞,∞}`, `D_∞`. If the norm is less than two,
only the first family occurs.

* `SmallNormGraph.finite_or_extended_or_infinite`: the classification at norm at most two.
* `SmallNormGraph.finite_of_graphNorm_lt`: the classification at norm less than two.
* `SmallNormGraph.classify_of_graphNorm_le`: the first, for pointed graphs.
-/

open scoped ENNReal

namespace SmallNormGraph

variable {V : Type*} {A : V → V → ℕ}

/-- **Smith's theorem at norm at most two.** A connected graph without loops whose adjacency
numbers obey the `ℓ²` bound `2` is one of the finite, extended or infinite models. -/
theorem finite_or_extended_or_infinite (symm : ∀ v w, A v w = A w v)
    (loopless : ∀ v, A v v = 0) (conn : (support A).Connected) (hN : NormLE A 2) :
    Finite A ∨ Extended A ∨ Infinite A := by
  by_cases hm : ∃ v w, 2 ≤ A v w
  · obtain ⟨v, w, h⟩ := hm
    exact .inr (.inl (extended_of_two_le symm loopless conn hN h))
  simp only [not_exists, not_le] at hm
  have simple : ∀ v w, A v w ≤ 1 := fun v w => Nat.lt_succ_iff.1 (hm v w)
  by_cases hac : (support A).IsAcyclic
  swap
  · exact .inr (.inl (extended_of_not_isAcyclic symm loopless conn hN hac))
  have hT : (support A).IsTree := ⟨conn, hac⟩
  by_cases hb : ∃ c, IsBranch (support A) c
  · obtain ⟨c, hc⟩ := hb
    by_cases hb2 : ∃ w, w ≠ c ∧ IsBranch (support A) w
    · obtain ⟨w, hw, hw'⟩ := hb2
      exact .inr (.inl (extended_of_two_branches symm loopless conn hN hT hw hw' hc))
    obtain ⟨x, y, z, hxy, hxz, hyz, hx, hy, hz⟩ := hc
    by_cases h4 : ∃ g, (support A).Adj c g ∧ g ≠ x ∧ g ≠ y ∧ g ≠ z
    · obtain ⟨g, hg, g1, g2, g3⟩ := h4
      have hne := fun {v} (h : (support A).Adj c v) => (support_adj_iff symm loopless).1 h
      exact .inr (.inl (extended_of_four symm loopless conn hN hxy hxz g1.symm hyz g2.symm g3.symm
        (hne hx) (hne hy) (hne hz) (hne hg)))
    obtain ⟨κ, hκ⟩ := exists_spider hT c ![x, y, z]
      (fun i j => by
        fin_cases i <;> fin_cases j <;> simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm])
      (fun v => ⟨fun h => by
        by_cases h1 : v = x
        · exact ⟨0, h1⟩
        · by_cases h2 : v = y
          · exact ⟨1, h2⟩
          · exact ⟨2, not_not.1 fun h3 => h4 ⟨v, h, h1, h2, h3⟩⟩,
        fun ⟨i, hi⟩ => by fin_cases i <;> simp_all⟩)
      (fun v hv hbr => hb2 ⟨v, hv, hbr⟩)
    exact classify_of_three_arms symm loopless simple conn hN hκ
  · have hnb := not_exists.1 hb
    by_cases hl : ∃ c, ∀ x y, (support A).Adj c x → (support A).Adj c y → x = y
    · obtain ⟨c, hc⟩ := hl
      exact (finite_or_infinite_of_leaf symm loopless simple hT c hc hnb).imp_right .inr
    · refine .inr (.inr (.inr (.inl (iso_intPath symm loopless simple hT (fun c => ?_) hnb))))
      have h := not_exists.1 hl c
      simp only [not_forall] at h
      obtain ⟨x, y, hx, hy, hxy⟩ := h
      exact ⟨x, y, hxy, hx, hy⟩

/-- Smith's theorem at norm at most two, for a pointed graph. -/
theorem classify_of_graphNorm_le (G : PointedGraph V) (loopless : ∀ v, G.adj v v = 0)
    (conn : (support G.adj).Connected) (h : G.graphNorm ≤ 2) :
    Finite G.adj ∨ Extended G.adj ∨ Infinite G.adj :=
  finite_or_extended_or_infinite G.adj_comm loopless conn
    ((graphNorm_le_iff G (by norm_num)).1 (by simpa using h))

/-- **Smith's theorem below two.** A connected graph without loops of norm less than `2` is one
of `A_n`, `D_n`, `E₆`, `E₇`, `E₈`. -/
theorem finite_of_graphNorm_lt (G : PointedGraph V) (loopless : ∀ v, G.adj v v = 0)
    (conn : (support G.adj).Connected) (h : G.graphNorm < 2) : Finite G.adj := by
  obtain ⟨c, hc, hc2, hN⟩ := exists_normLE_of_graphNorm_lt G h
  rcases finite_or_extended_or_infinite G.adj_comm loopless conn (hN.mono hc hc2.le) with
    h' | h' | h'
  · exact h'
  · exact absurd hN (h'.not_normLE hc hc2)
  · exact absurd hN (h'.not_normLE hc hc2)

end SmallNormGraph

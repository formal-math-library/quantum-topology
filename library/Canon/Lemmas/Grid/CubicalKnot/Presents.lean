/-
Lemmas only: the grid of a lattice knot presents it.
-/
import Canon.Lemmas.Grid.CubicalKnot.GridPolygon
import Canon.Lemmas.Grid.CubicalKnot.Stretch
import Canon.Lemmas.Grid.CubicalTiles.Curve

/-!
# The grid of a lattice knot presents the knot

Let a closed curve of the cubical lattice be recorded by a grid diagram in the straightening
order.  Drawn with the vertex `(x, y, z)` at the point `(y, x, z)` it is a simple polygon, and the
diagram presents every smooth knot in its class.

## Main results

* `Grid.Cubical.Records.injOn_polygonPath`: the lattice polygon is simple.
* `Grid.Cubical.Records.presents_toSphere_of_nearIso`: the diagram presents the knot of the
  lattice polygon.
-/

open Set

open scoped Manifold

namespace Grid.Cubical


variable {n : ℕ} {G : Diagram n} {cols rows : Fin n → Vertex} {S : Finset Vertex}
  {next : Equiv.Perm Vertex} {m : ℕ}

/-- A one-component recorded curve has as many columns as the component of each column. -/
theorem Records.minimalPeriod_eq (h : Records G cols rows S next) (hcv : IsCurve S next)
    (hone : ∀ u ∈ S, ∀ v ∈ S, ∃ k : ℕ, next^[k] u = v) (i : Fin n) :
    Function.minimalPeriod G.next i = n := by
  have hp : 0 < Function.minimalPeriod G.next i := Diagram.minimalPeriod_pos G.next i
  have hb : Function.Bijective fun k : Fin (Function.minimalPeriod G.next i) =>
      G.next^[(k : ℕ)] i := by
    refine ⟨fun k k' e => Fin.ext ?_, fun c => ?_⟩
    · exact Function.iterate_injOn_Iio_minimalPeriod k.2 k'.2 e
    · obtain ⟨k, hk⟩ := (h.sameCycle hcv hone i c).exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow] at hk
      exact ⟨⟨k % Function.minimalPeriod G.next i, Nat.mod_lt _ hp⟩,
        Function.iterate_mod_minimalPeriod_eq.trans hk⟩
  simpa using Fintype.card_of_bijective hb

/-- The successive vertices of a one-component recorded curve: after one turn it is back, and
during a turn it stays on the curve and never repeats. -/
theorem Records.vertices (h : Records G cols rows S next) (hcv : IsCurve S next)
    (hone : ∀ u ∈ S, ∀ v ∈ S, ∃ k : ℕ, next^[k] u = v) (i : Fin n) (hm : m + 1 = 2 * n) :
    2 ≤ m ∧ Function.Injective (fun r : Fin (m + 1) => next^[(r : ℕ)] (cols i)) ∧
      (∀ r : Fin (m + 1), next^[(r : ℕ)] (cols i) ∈ S) ∧
      ∀ r : Fin (m + 1), Adjacent (next^[(r : ℕ)] (cols i))
        (next^[((r + 1 : Fin (m + 1)) : ℕ)] (cols i)) := by
  have hN := h.minimalPeriod_eq hcv hone i
  have hS : cols i ∈ S := (h.mem_iff _).2 (Or.inl ⟨i, rfl⟩)
  have hper : next^[m + 1] (cols i) = cols i := by
    have := h.cols_iterate_next i n
    rw [← hm] at this
    rw [← this]
    have hi := Function.iterate_minimalPeriod (f := G.next) (x := i)
    rw [hN] at hi
    rw [hi]
  have hn : 2 ≤ n := by
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · exact i.elim0
      · exact absurd (Subsingleton.elim _ _) (G.next_ne i)
    · exact hn
  refine ⟨by omega, fun r r' e => ?_, fun r => (hcv.level_iterate hS r).1, fun r => ?_⟩
  · have hr := (hcv.level_iterate hS r).2
    have hr' := (hcv.level_iterate hS r').2
    simp only at e
    rw [e] at hr
    have hc := h.bipartite.cols_level i
    have ic := injective_of_precedes h.straightened.cols_precedes
    have key : ∀ k k' : ℕ, k < n → k' < n → next^[2 * k] (cols i) = next^[2 * k'] (cols i) →
        k = k' := by
      intro k k' hk hk' e
      rw [← h.cols_iterate_next, ← h.cols_iterate_next] at e
      refine Function.iterate_injOn_Iio_minimalPeriod ?_ ?_ (ic e) <;> rwa [mem_Iio, hN]
    have hlt := r.2
    have hlt' := r'.2
    refine Fin.ext ?_
    rcases Nat.even_or_odd' (r : ℕ) with ⟨k, hk | hk⟩ <;>
      rcases Nat.even_or_odd' (r' : ℕ) with ⟨k', hk' | hk'⟩ <;> simp only [hk, hk'] at e hr hr' ⊢
    · rw [key k k' (by omega) (by omega) e]
    · omega
    · omega
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at e
      rw [key k k' (by omega) (by omega) (next.injective e)]
  · have hadj := hcv.adjacent _ (hcv.level_iterate hS r).1
    rw [← Function.iterate_succ_apply' next] at hadj
    have h1 : ((1 : Fin (m + 1)) : ℕ) = 1 % (m + 1) := Fin.val_one' (m + 1)
    rw [Fin.val_add, h1, Nat.add_mod_mod]
    rcases (show (r : ℕ) + 1 < m + 1 ∨ (r : ℕ) + 1 = m + 1 by omega) with hr | hr
    · rwa [Nat.mod_eq_of_lt hr]
    · rw [hr, Nat.mod_self, Function.iterate_zero_apply]
      rwa [Nat.succ_eq_add_one, hr, hper] at hadj

/-- **The lattice polygon of a recorded curve is simple.** -/
theorem Records.injOn_polygonPath (h : Records G cols rows S next) (hcv : IsCurve S next)
    (hone : ∀ u ∈ S, ∀ v ∈ S, ∃ k : ℕ, next^[k] u = v) (i : Fin n) (hm : m + 1 = 2 * n) :
    InjOn (Knot.polygonPath fun r : Fin (m + 1) => latticePoint (next^[(r : ℕ)] (cols i)))
      (univ ×ˢ Ico (0 : ℝ) 1) := by
  obtain ⟨hm2, hu, hS, hadj⟩ := h.vertices hcv hone i hm
  obtain ⟨ε, hε⟩ := exists_isSmallFor S
  exact injOn_polygonPath_of_isEdgeEmbedding (isEdgeEmbedding_latticePoint hε) hu
    (fun r => hS r) hadj hm2

/-- **The grid of a lattice knot presents it.**  A grid diagram that records a lattice curve of
one circle presents every smooth knot in the class of the polygon through the points `(y, x, z)`
of the successive vertices `(x, y, z)` of the curve. -/
theorem Records.presents_toSphere_of_nearIso (h : Records G cols rows S next)
    (hcv : IsCurve S next) (hone : ∀ u ∈ S, ∀ v ∈ S, ∃ k : ℕ, next^[k] u = v) (i : Fin n)
    (hm : m + 1 = 2 * n) {L : Knot.Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3))
        1}
    (hL : Knot.NearIso (fun _ : Fin 1 => Diagram.polygonLoop fun r : Fin (m + 1) =>
      latticePoint (next^[(r : ℕ)] (cols i))) L) :
    G.Presents L.toSphere := by
  obtain ⟨hm2, hu, hS, hadj⟩ := h.vertices hcv hone i hm
  obtain ⟨A, hA, hiff⟩ := exists_nearIso_latticePoint_iff_joinVertex S
  have hL' := (hiff hu hS hadj hm2 L).1 hL
  have hcS : ∀ c, cols c ∈ S := fun c => (h.mem_iff _).2 (Or.inl ⟨c, rfl⟩)
  have hrS : ∀ c, rows c ∈ S := fun c => (h.mem_iff _).2 (Or.inr ⟨c, rfl⟩)
  have ha : StrictMono fun c => A (cols c) / 2 := fun c d hcd =>
    div_lt_div_of_pos_right (hA _ (hcS c) _ (hcS d) (h.straightened.cols_precedes hcd)) two_pos
  have hb : StrictMono fun c => A (rows c) / 2 := fun c d hcd =>
    div_lt_div_of_pos_right (hA _ (hrS c) _ (hrS d) (h.straightened.rows_precedes hcd)) two_pos
  have e : (fun r : Fin (m + 1) => joinVertex A (next^[(r : ℕ)] (cols i))) =
      fun r : Fin (m + 1) => Diagram.joinSeq G i (fun c => A (cols c) / 2)
        (fun c => A (rows c) / 2) ((r : ℕ) : ℤ) := by
    funext r
    rcases Nat.even_or_odd' (r : ℕ) with ⟨k, hk | hk⟩
    · rw [hk, Diagram.joinSeq, if_pos (by omega), show ((2 * k : ℕ) : ℤ) / 2 = k by omega,
        zpow_natCast, Equiv.Perm.coe_pow, ← h.cols_iterate_next, joinVertex,
        if_pos (h.bipartite.cols_level _)]
      ext j
      fin_cases j <;> simp
      ring
    · rw [hk, Diagram.joinSeq, if_neg (by omega), show ((2 * k + 1 : ℕ) : ℤ) / 2 = k by omega,
        zpow_natCast, Equiv.Perm.coe_pow, Function.iterate_succ_apply', ← h.cols_iterate_next,
        ← h.rows_O, joinVertex, if_neg (by rw [h.bipartite.rows_level]; decide)]
      ext j
      fin_cases j <;> simp
      ring
  rw [e] at hL'
  refine Diagram.presents_toSphere_of_nearIso_joinSeq G i (h.sameCycle hcv hone i) ha hb ?_ hL'
  rw [h.minimalPeriod_eq hcv hone i]
  exact_mod_cast hm

/-- A lattice knot has smooth knots in its class, and its grid presents them. -/
theorem Records.exists_nearIso_presents_toSphere (h : Records G cols rows S next)
    (hcv : IsCurve S next) (hone : ∀ u ∈ S, ∀ v ∈ S, ∃ k : ℕ, next^[k] u = v) (i : Fin n)
    (hm : m + 1 = 2 * n) :
    ∃ L : Knot.Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) 1,
      Knot.NearIso (fun _ : Fin 1 => Diagram.polygonLoop fun r : Fin (m + 1) =>
        latticePoint (next^[(r : ℕ)] (cols i))) L ∧ G.Presents L.toSphere := by
  obtain ⟨L, hL⟩ := Knot.exists_nearIso_polygonLoop (h.injOn_polygonPath hcv hone i hm)
  exact ⟨L, hL, h.presents_toSphere_of_nearIso hcv hone i hm hL⟩

end Grid.Cubical

/-
Positive coordinates of affine flags: one triangulation of a polygon is as good as any other one.
-/
import Canon.Lemmas.FockGoncharov.Transition.PositiveMinors
import Canon.Lemmas.Links2.AffineFlags.Minors
import Canon.Skein.Teichmuller.Higher.Positive

/-!
# Positive coordinates in one triangulation

An ideal triangulation of a polygon gives coordinates of the affine flags at its vertices: the
minors of the two flags at each edge and of the three flags at each triangle.  If the positive
elements of the field are closed under sums, products and inverses and these coordinates are
positive, then so are the minors of all pairs and triples of the flags, hence the coordinates in
every triangulation.

## Main statements

* `Published2.AffineFlags.exists_triangle`: the triangle of a triangulation behind an edge.
* `Published2.AffineFlags.exists_chart_iff`: positivity in one triangulation and of all pairs and
  triples.
-/

open FockGoncharov HigherTeichmuller Matrix

namespace Published2.AffineFlags

/-! ### Triangulations of a polygon -/

variable {n : ℕ} {T : Set (Fin n × Fin n)}

/-- Every polygon has an ideal triangulation that contains given chords, if no two of them cross. -/
theorem exists_triangulation (S : Set (Fin n × Fin n))
    (h : ∀ c ∈ S, c.1 < c.2 ∧ ∀ d ∈ S, ¬(c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2)) :
    ∃ T, IsPolygonTriangulation T ∧ S ⊆ T := by
  obtain ⟨T, hST, hT⟩ := Finite.exists_le_maximal
    (p := fun T : Set (Fin n × Fin n) =>
      ∀ c ∈ T, c.1 < c.2 ∧ ∀ d ∈ T, ¬(c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2)) h
  exact ⟨T, hT, hST⟩

/-- A chord that crosses no chord of a triangulation belongs to it. -/
theorem mem_of_not_cross (hT : IsPolygonTriangulation T) {i j : Fin n} (hij : i < j)
    (h : ∀ x y, (x, y) ∈ T → ¬(i < x ∧ x < j ∧ j < y) ∧ ¬(x < i ∧ i < y ∧ y < j)) : (i, j) ∈ T := by
  refine hT.2 (y := insert (i, j) T) ?_ (Set.subset_insert _ _) (Set.mem_insert _ _)
  rintro c (rfl | hc)
  · refine ⟨hij, ?_⟩
    rintro d (rfl | hd)
    · exact fun h => h.1.false
    · exact (h _ _ hd).1
  · refine ⟨(hT.1 c hc).1, ?_⟩
    rintro d (rfl | hd)
    · exact (h _ _ hc).2
    · exact (hT.1 c hc).2 d hd

/-- An edge of a triangulation with a vertex between its ends is a side of a triangle with its third
vertex there. -/
theorem exists_triangle (hT : IsPolygonTriangulation T) {i k : Fin n} (hik : (i, k) ∈ T)
    (h : i.val + 1 < k.val) : ∃ j, i < j ∧ j < k ∧ (i, j) ∈ T ∧ (j, k) ∈ T := by
  classical
  have cross : ∀ {x y x' y' : Fin n}, (x, y) ∈ T → (x', y') ∈ T → ¬(x < x' ∧ x' < y ∧ y < y') :=
    fun h h' => (hT.1 _ h).2 _ h'
  have hi : (i, (⟨i + 1, by omega⟩ : Fin n)) ∈ T := mem_of_not_cross hT (by simp [Fin.lt_def])
    fun x y hxy => by simp only [Fin.lt_def]; omega
  obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun j => j < k ∧ (i, j) ∈ T).exists_max_image id
    ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [Fin.lt_def] using h, hi⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hj hmax
  have hij : i < j := (hT.1 _ hj.2).1
  refine ⟨j, hij, hj.1, hj.2, mem_of_not_cross hT hj.1 fun x y hxy => ?_⟩
  have h1 := cross hik hxy
  have h2 := cross hxy hik
  have h3 := cross hj.2 hxy
  have h4 := cross hxy hj.2
  have h5 : i = x → y < k → y ≤ j := fun e hy => hmax y ⟨hy, e ▸ hxy⟩
  simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at *
  omega

/-! ### Positivity spreads over the polygon -/

variable {K : Type*} [Field K] {m : ℕ} {P : Set K} {ε : K}

/-- The frame with the number `t` as a matrix, whose columns are its vectors. -/
def column (X : Fin n → Fin m → Fin m → K) (t : ℕ) : Matrix (Fin m) (Fin m) K :=
  if h : t < n then (Matrix.of (X ⟨t, h⟩))ᵀ else 0

/-- The minors of three matrices are those of the frames of their columns. -/
theorem isPosTriple_column (P : Set K) (ε : K) (X : Fin n → Fin m → Fin m → K) (i j k : Fin n) :
    IsPosTriple P ε (column X i) (column X j) (column X k) ↔
      ∀ a b c : ℕ, a + b + c = m → wedgeMinor ![X i, X j, X k] ![a, b, c] / ε ∈ P := by
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c =>
    forall_congr' fun h => ?_
  rw [wedgeMinor_eq_rowsDet _ _ (by simpa [Fin.sum_univ_three] using h)]
  simp [List.ofFn_succ, Fin.succ, frameMinor, column]

/-- If the triangles of a triangulation are positive, then so are all triples of the vertices
between the two ends of an edge. -/
theorem isPosWindow_of_mem (hP : IsPositivePart P) (hT : IsPolygonTriangulation T)
    (X : Fin n → Fin m → Fin m → K)
    (h : ∀ i j k, (i, j) ∈ T → (j, k) ∈ T → (i, k) ∈ T → ∀ a b c : ℕ, a + b + c = m →
      wedgeMinor ![X i, X j, X k] ![a, b, c] / ε ∈ P)
    {i k : Fin n} (hik : (i, k) ∈ T) : IsPosWindow P ε (column X) i k := by
  induction hd : k.val - i.val using Nat.strong_induction_on generalizing i k with
  | _ d ih =>
  have hlt : i < k := (hT.1 _ hik).1
  rcases (Nat.succ_le_of_lt (Fin.lt_def.1 hlt)).eq_or_lt with h1 | h1
  · rw [← h1]
    exact isPosWindow_succ _
  · obtain ⟨j, hij, hjk, h2, h3⟩ := exists_triangle hT hik h1
    rw [Fin.lt_def] at hij hjk
    exact (ih _ (by omega) h2 rfl).merge hP hij hjk (ih _ (by omega) h3 rfl)
      ((isPosTriple_column P ε X i j k).2 (h i j k h2 h3 hik))

/-- The coordinates of three flags with one index zero are those of two of them. -/
theorem wedgeMinor_pair (X Y Z : Fin m → Fin m → K) {a b : ℕ} (h : a + b = m) :
    wedgeMinor ![X, Y, Z] ![a, b, 0] = wedgeMinor ![X, Y] ![a, b] ∧
      wedgeMinor ![X, Z, Y] ![a, 0, b] = wedgeMinor ![X, Y] ![a, b] ∧
        wedgeMinor ![Z, X, Y] ![0, a, b] = wedgeMinor ![X, Y] ![a, b] := by
  have h2 := wedgeMinor_eq_rowsDet ![X, Y] ![a, b] (by simpa [Fin.sum_univ_two] using h)
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [h2, wedgeMinor_eq_rowsDet _ _ (by simpa [Fin.sum_univ_three] using h)] <;>
    simp [List.ofFn_succ, Fin.succ]

/-- A pair of flags has positive minors if every triple has. -/
theorem pair_mem_of_triple {X : Fin n → Fin m → Fin m → K}
    (H : ∀ i j k, i < j → j < k → ∀ a b c : ℕ, a + b + c = m →
      wedgeMinor ![X i, X j, X k] ![a, b, c] / ε ∈ P) (hn : 3 ≤ n) {i j : Fin n}
    (hij : i < j) {a b : ℕ} (h : a + b = m) : wedgeMinor ![X i, X j] ![a, b] / ε ∈ P := by
  rw [Fin.lt_def] at hij
  by_cases h0 : 0 < i.val
  · rw [← (wedgeMinor_pair (X i) (X j) (X ⟨0, by omega⟩) h).2.2]
    exact H _ i j h0 hij 0 a b (by omega)
  by_cases h1 : i.val + 1 < j.val
  · rw [← (wedgeMinor_pair (X i) (X j) (X ⟨i + 1, by omega⟩) h).2.1]
    exact H i _ j (Nat.lt_succ_self _) h1 a 0 b (by omega)
  · rw [← (wedgeMinor_pair (X i) (X j) (X ⟨j + 1, by omega⟩) h).1]
    exact H i j _ hij (Nat.lt_succ_self _) a b 0 (by omega)

/-- **The pairs and the triples suffice.** For a set `P` that is closed under sums, products and
inverses the coordinates of affine flags in the chart of some ideal triangulation of the polygon lie
in `P` exactly when the minors of all pairs and all triples of the flags do. -/
theorem exists_chart_iff (hP : IsPositivePart P) (X : Fin n → Fin m → Fin m → K) :
    (∃ T : Set (Fin n × Fin n), IsPolygonTriangulation T ∧
      (∀ i j, (i, j) ∈ T → ∀ a b : ℕ, a + b = m → wedgeMinor ![X i, X j] ![a, b] / ε ∈ P) ∧
        ∀ i j k, (i, j) ∈ T → (j, k) ∈ T → (i, k) ∈ T → ∀ a b c : ℕ, a + b + c = m →
          wedgeMinor ![X i, X j, X k] ![a, b, c] / ε ∈ P) ↔
      (∀ i j, i < j → ∀ a b : ℕ, a + b = m → wedgeMinor ![X i, X j] ![a, b] / ε ∈ P) ∧
        ∀ i j k, i < j → j < k → ∀ a b c : ℕ, a + b + c = m →
          wedgeMinor ![X i, X j, X k] ![a, b, c] / ε ∈ P := by
  constructor
  · rintro ⟨T, hT, h2, h3⟩
    have hbase : ∀ i j : Fin n, i < j → i.val = 0 → j.val + 1 = n → (i, j) ∈ T :=
      fun i j hij hi hj => mem_of_not_cross hT hij fun x y _ => by simp only [Fin.lt_def]; omega
    have H : ∀ i j k, i < j → j < k → ∀ a b c : ℕ, a + b + c = m →
        wedgeMinor ![X i, X j, X k] ![a, b, c] / ε ∈ P := fun i j k hij hjk => by
      have hn : n - 1 < n := by omega
      rw [Fin.lt_def] at hij hjk
      exact (isPosTriple_column P ε X i j k).1 (isPosWindow_of_mem hP hT X h3
        (hbase ⟨0, by omega⟩ ⟨n - 1, hn⟩ (by simp only [Fin.lt_def]; omega) rfl (by simp; omega))
        i j k (Nat.zero_le _) hij hjk (by simp only; omega))
    refine ⟨fun i j hij a b h => ?_, H⟩
    rcases le_or_gt 3 n with hn | hn
    · exact pair_mem_of_triple H hn hij h
    · rw [Fin.lt_def] at hij
      exact h2 i j (hbase i j hij (by omega) (by omega)) a b h
  · intro H
    obtain ⟨T, hT, -⟩ := exists_triangulation (n := n) ∅ (by simp)
    exact ⟨T, hT, fun i j h => H.1 i j (hT.1 _ h).1, fun i j k h h' _ =>
      H.2 i j k (hT.1 _ h).1 (hT.1 _ h').1⟩

end Published2.AffineFlags

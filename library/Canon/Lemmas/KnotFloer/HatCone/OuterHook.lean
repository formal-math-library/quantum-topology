/-
The hooks of a full knot complex next to its last levels.
-/
import Canon.Lemmas.KnotFloer.HatCone.HookStep

/-!
# The hooks next to the last levels

Of three consecutive parts of a full knot complex the outer two have together at most the homology
of the two unions with the middle one.  A row and its translate, or a column and its translate,
enclose a column or a row in this way, with two consecutive hooks as the unions.  So, when the
levels beyond `g` are acyclic, the levels `g` and `-g` have at most half the homology of the hooks
of `g` and `g - 1` and of those of `-g` and `1 - g`.

## Main results

* `FloerAnalysis.regionRank_add_le`: three consecutive parts.
* `FloerAnalysis.two_mul_regionRank_top_le`, `FloerAnalysis.two_mul_regionRank_bottom_le`: the two
  last levels.
-/

open HeegaardFloer KnotFloer Finsupp Module

noncomputable section

namespace FloerAnalysis

variable {G : Type*} {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)} {A : G → ℤ}
  (hD : D ∘ₗ D = 0)
  (hfil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
  (hU : ∀ x y a b, D (single (x, a + 1) 1) (y, b + 1) = D (single (x, a) 1) (y, b))

include hD hfil in
/-- **Three consecutive parts.**  The outer two have together at most the homology of the two
unions with the middle one. -/
theorem regionRank_add_le {S Q R U V : Set (ℤ × ℤ)} (hU : U = S ∪ Q) (hV : V = Q ∪ R)
    [Finite (regionBasis A S : Set (G × ℤ))] [Finite (regionBasis A Q : Set (G × ℤ))]
    [Finite (regionBasis A R : Set (G × ℤ))] (hSQ : ∀ s ∈ S, ∀ q ∈ Q, ¬(q.1 ≤ s.1 ∧ q.2 ≤ s.2))
    (hQR : ∀ q ∈ Q, ∀ r ∈ R, ¬(r.1 ≤ q.1 ∧ r.2 ≤ q.2)) (hSR : Disjoint S R)
    (hU' : ∀ q ∈ Q, ∀ s ∈ S, ∀ t : ℤ × ℤ, s.1 ≤ t.1 → s.2 ≤ t.2 → t.1 ≤ q.1 → t.2 ≤ q.2 →
      t ∈ S ∪ Q)
    (hV' : ∀ r ∈ R, ∀ q ∈ Q, ∀ t : ℤ × ℤ, q.1 ≤ t.1 → q.2 ≤ t.2 → t.1 ≤ r.1 → t.2 ≤ r.2 →
      t ∈ Q ∪ R)
    (hall : ∀ r ∈ R, ∀ s ∈ S, ∀ t : ℤ × ℤ, s.1 ≤ t.1 → s.2 ≤ t.2 → t.1 ≤ r.1 → t.2 ≤ r.2 →
      t ∈ S ∪ Q ∪ R) :
    regionRank D A S + regionRank D A R ≤ regionRank D A U + regionRank D A V := by
  have h1 : Disjoint S Q := Set.disjoint_left.2 fun p h h' => hSQ p h p h' ⟨le_rfl, le_rfl⟩
  have h2 : Disjoint Q R := Set.disjoint_left.2 fun p h h' => hQR p h p h' ⟨le_rfl, le_rfl⟩
  obtain ⟨c₁, e₁⟩ := regionRank_union hD hfil hU h1 hSQ hU'
  obtain ⟨c₂, e₂⟩ := regionRank_union hD hfil hV h2 hQR hV'
  have hdis : ∀ {S Q : Set (ℤ × ℤ)}, Disjoint S Q →
      Disjoint (regionBasis A S : Set (G × ℤ)) (regionBasis A Q) :=
    fun h => Set.disjoint_left.2 fun p h1 h2 => Set.disjoint_left.1 h h1 h2
  have := finrank_range_add_le hD (hdis h1) (hdis h2) (hdis hSR) c₂ c₁ fun r hr s hs y h h' =>
    hall _ hr _ hs (y.2, y.2 + A y.1) (hfil _ _ h').1 (hfil _ _ h').2 (hfil _ _ h).1 (hfil _ _ h).2
  simp only [regionRank] at *
  omega

variable [Finite G]

include hD hfil hU in
/-- The row `j = m - 1` left of the axis has at most half the homology of two consecutive hooks. -/
theorem two_mul_regionRank_row_le (m : ℤ) :
    2 * regionRank D A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1} ≤
      regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - (m - 1)) = 0} +
        regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - m) = 0} := by
  have := finite_closedRow (A := A) (G := G) m
  have := finite_row (A := A) (G := G) (m - 1)
  have := finite_column (A := A) (G := G) 0 m
  have hx : regionRank D A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1} =
      regionRank D A {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m} := by
    rw [← regionRank_translate hU {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m}]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq]
    omega
  have h := regionRank_add_le hD hfil (S := {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1})
    (Q := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m}) (R := {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m})
    (U := {p : ℤ × ℤ | max p.1 (p.2 - (m - 1)) = 0}) (V := {p : ℤ × ℤ | max p.1 (p.2 - m) = 0})
  simp only [Set.ext_iff, Set.disjoint_left, Set.mem_union, Set.mem_ofPred_eq] at h
  have := h (fun p => by omega) (fun p => by omega) (fun p hp q hq => by omega)
    (fun p hp q hq => by omega) (fun p hp hq => by omega) (fun p hp q hq t => by omega)
    (fun p hp q hq t => by omega) (fun p hp q hq t => by omega)
  omega

include hD hfil hU in
/-- The column `i = 0` below `j = m` has at most half the homology of two consecutive hooks. -/
theorem two_mul_regionRank_column_le (m : ℤ) :
    2 * regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m} ≤
      regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - (m - 1)) = 0} +
        regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - m) = 0} := by
  have := finite_row (A := A) (G := G) (m - 1)
  have := finite_column (A := A) (G := G) 0 m
  have := finite_column (A := A) (G := G) (-1) (m - 1)
  have hy : regionRank D A {p : ℤ × ℤ | p.1 = -1 ∧ p.2 < m - 1} =
      regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m} := by
    rw [← regionRank_translate hU {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m}]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq]
    omega
  have hA : regionRank D A {p : ℤ × ℤ | max (p.1 + 1) (p.2 + 1 - m) = 0} =
      regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - m) = 0} := by
    have : Finite (regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - m) = 0} : Set (G × ℤ)) :=
      finite_region fun x a b (h1 : max a (a + A x - m) = 0) (h2 : max b (b + A x - m) = 0) => by
        omega
    exact regionRank_translate hU {p : ℤ × ℤ | max p.1 (p.2 - m) = 0}
  have h := regionRank_add_le hD hfil (S := {p : ℤ × ℤ | p.1 = -1 ∧ p.2 < m - 1})
    (Q := {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1}) (R := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m})
    (U := {p : ℤ × ℤ | max (p.1 + 1) (p.2 + 1 - m) = 0})
    (V := {p : ℤ × ℤ | max p.1 (p.2 - (m - 1)) = 0})
  simp only [Set.ext_iff, Set.disjoint_left, Set.mem_union, Set.mem_ofPred_eq] at h
  have := h (fun p => by omega) (fun p => by omega) (fun p hp q hq => by omega)
    (fun p hp q hq => by omega) (fun p hp hq => by omega) (fun p hp q hq t => by omega)
    (fun p hp q hq t => by omega) (fun p hp q hq t => by omega)
  omega

variable {g : ℤ} (hpt : ∀ a, g < |a| → regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a} = 0)

include hD hfil hU hpt in
/-- **The highest level** has at most half the homology of the hooks of `g` and `g - 1`. -/
theorem two_mul_regionRank_top_le :
    2 * regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = g} ≤
      regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - (g - 1)) = 0} +
        regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - g) = 0} := by
  have := finite_row (A := A) (G := G) (g - 1)
  have := finite_point (A := A) (G := G) (-1) (g - 1)
  have : Finite (regionBasis A {p : ℤ × ℤ | p.1 < -1 ∧ p.2 = g - 1} : Set (G × ℤ)) :=
    finite_region fun x a b h1 h2 => by
      have h1' : a + A x = g - 1 := h1.2
      have h2' : b + A x = g - 1 := h2.2
      omega
  have h0 := regionRank_row_eq_zero hD hfil hU hpt (c := -1) (m := g - 1) (by omega)
  have hp := regionRank_point_translate (A := A) hU (-1) g
  have h := regionRank_union_eq_add hD hfil (U := {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = g - 1})
    (S := {p : ℤ × ℤ | p.1 < -1 ∧ p.2 = g - 1}) (Q := {p : ℤ × ℤ | p.1 = -1 ∧ p.2 = g - 1})
  simp only [Set.ext_iff, Set.disjoint_left, Set.mem_union, Set.mem_ofPred_eq] at h
  have h := h (fun p => by omega) (fun p hp hq => by omega) (fun p hp q hq => by omega)
    (fun p hp q hq t => by omega) (Or.inl h0)
  rw [← hp, show -1 + g = g - 1 by ring, ← zero_add (regionRank D A _), ← h0, ← h]
  exact two_mul_regionRank_row_le hD hfil hU g

include hD hfil hU hpt in
/-- **The lowest level** has at most half the homology of the hooks of `-g` and `1 - g`. -/
theorem two_mul_regionRank_bottom_le :
    2 * regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = -g} ≤
      regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - (1 - g)) = 0} +
        regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - -g) = 0} := by
  have := finite_column (A := A) (G := G) 0 (-g)
  have := finite_point (A := A) (G := G) 0 (-g)
  have h0 := regionRank_column_eq_zero hD hfil hpt le_rfl
  have h := regionRank_union_eq_add hD hfil (U := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < 1 - g})
    (S := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < -g}) (Q := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = -g})
  simp only [Set.ext_iff, Set.disjoint_left, Set.mem_union, Set.mem_ofPred_eq] at h
  have h := h (fun p => by omega) (fun p hp hq => by omega) (fun p hp q hq => by omega)
    (fun p hp q hq t => by omega) (Or.inl h0)
  have h' := two_mul_regionRank_column_le hD hfil hU (1 - g)
  rwa [h, h0, zero_add, show 1 - g - 1 = -g by ring, add_comm] at h'

end FloerAnalysis

end

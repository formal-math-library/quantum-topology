/-
Weights on the vertices of an octahedron cut around a diagonal.
-/
import Canon.KnotResurgence.OctahedralSplitting
import Mathlib.Analysis.RCLike.Basic

/-!
# Weights on a split octahedron

The ideal vertices of an octahedron are the six strands of a tetrahedron with corners `0, …, 3`,
and the coordinate at a corner of a combination of them is the sum of the weights of the three
strands there.  A point has one set of weights carried by one of the four tetrahedra around a
diagonal.

## Main results

* `TuraevViro.IdealDeveloping.Octahedron.admissible_unique`, `exists_admissible`: the weights.
* `TuraevViro.IdealDeveloping.Octahedron.exists_scale`: null vectors of the pairings of a regular
  octahedron at the vertices of its four tetrahedra.
-/

noncomputable section

open FundamentalShadowLink Finset

namespace TuraevViro.IdealDeveloping.Octahedron

/-- The first end of a diagonal. -/
def axisEnd (d : Fin 3) : Fin 6 :=
  Fin.castLE (by decide) d

/-- The vertices of the tetrahedron `k` around the diagonal `d`. -/
def tetVertices (d : Fin 3) (k : Fin 4) : Finset (Fin 6) :=
  {axisEnd d, axisEnd d + 3, equator (axisEnd d) k, equator (axisEnd d) (k + 1)}

/-- The pairing of two vertices of the regular octahedron. -/
def octPairing (n n' : Fin 6) : ℝ :=
  if n = n' then 0 else if n' = n + 3 then 1 else 1 / 2

/-- The coordinate at a corner of weights on the vertices. -/
def cornerSum (m : Fin 6 → ℝ) (i : Fin 4) : ℝ :=
  ∑ n ∈ strandsAt i, m n

/-- Weights that one tetrahedron around the diagonal `d` carries. -/
def Admissible (d : Fin 3) (m : Fin 6 → ℝ) : Prop :=
  (∀ n, 0 ≤ m n) ∧
    ∀ j, m (equator (axisEnd d) j) = 0 ∨ m (equator (axisEnd d) (j + 2)) = 0

theorem cornerSum_eq (m : Fin 6 → ℝ) :
    cornerSum m 0 = m 0 + m 1 + m 2 ∧ cornerSum m 1 = m 0 + m 4 + m 5 ∧
      cornerSum m 2 = m 1 + m 3 + m 5 ∧ cornerSum m 3 = m 2 + m 3 + m 4 := by
  have h0 : strandsAt 0 = {0, 1, 2} := by decide
  have h1 : strandsAt 1 = {0, 4, 5} := by decide
  have h2 : strandsAt 2 = {1, 3, 5} := by decide
  have h3 : strandsAt 3 = {2, 3, 4} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [cornerSum, h0, h1, h2, h3, ← add_assoc]

theorem sum_cornerSum (m : Fin 6 → ℝ) : ∑ i, cornerSum m i = 2 * ∑ n, m n := by
  obtain ⟨e0, e1, e2, e3⟩ := cornerSum_eq m
  rw [Fin.sum_univ_four, Fin.sum_univ_six, e0, e1, e2, e3]
  ring

/-- Weights with zero coordinate at a corner avoid its strands. -/
theorem cornerSum_eq_zero_iff {m : Fin 6 → ℝ} (hm : ∀ n, 0 ≤ m n) (i : Fin 4) :
    cornerSum m i = 0 ↔ ∀ n ∈ strandsAt i, m n = 0 :=
  Finset.sum_eq_zero_iff_of_nonneg fun n _ => hm n

/-- Weights on a truncation are carried by its strands. -/
theorem two_mul_cornerSum_eq_iff {m : Fin 6 → ℝ} (hm : ∀ n, 0 ≤ m n) (i : Fin 4) :
    2 * cornerSum m i = ∑ j, cornerSum m j ↔ ∀ n, m n ≠ 0 → n ∈ strandsAt i := by
  rw [sum_cornerSum, cornerSum, ← Finset.sum_add_sum_compl (strandsAt i) m, mul_add,
    left_eq_add, mul_eq_zero_iff_left two_ne_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun n _ => hm n]
  exact forall_congr' fun n => ⟨fun h h' => by_contra fun hn => h' (h (Finset.mem_compl.2 hn)),
    fun h hn => by_contra fun h' => Finset.mem_compl.1 hn (h h')⟩

/-- The weights carried by a tetrahedron are admissible. -/
theorem admissible_of_support {d : Fin 3} {k : Fin 4} {m : Fin 6 → ℝ} (hm : ∀ n, 0 ≤ m n)
    (h : ∀ n, m n ≠ 0 → n ∈ tetVertices d k) : Admissible d m := by
  have key : ∀ (d : Fin 3) (k j : Fin 4),
      equator (axisEnd d) j ∉ tetVertices d k ∨ equator (axisEnd d) (j + 2) ∉ tetVertices d k := by
    decide +kernel
  exact ⟨hm, fun j => (key d k j).imp (fun hn => by_contra fun h' => hn (h _ h'))
    fun hn => by_contra fun h' => hn (h _ h')⟩

/-- **The weights of a point are unique.** -/
theorem admissible_unique {d : Fin 3} {m m' : Fin 6 → ℝ} (hm : Admissible d m)
    (hm' : Admissible d m') (h : ∀ i, cornerSum m i = cornerSum m' i) : m = m' := by
  obtain ⟨e0, e1, e2, e3⟩ := cornerSum_eq m
  obtain ⟨f0, f1, f2, f3⟩ := cornerSum_eq m'
  have g0 := e0.symm.trans ((h 0).trans f0)
  have g1 := e1.symm.trans ((h 1).trans f1)
  have g2 := e2.symm.trans ((h 2).trans f2)
  have g3 := e3.symm.trans ((h 3).trans f3)
  have h1 := hm.2 0
  have h2 := hm.2 1
  have k1 := hm'.2 0
  have k2 := hm'.2 1
  have p0 := hm.1 0
  have p1 := hm.1 1
  have p2 := hm.1 2
  have p3 := hm.1 3
  have p4 := hm.1 4
  have p5 := hm.1 5
  have q0 := hm'.1 0
  have q1 := hm'.1 1
  have q2 := hm'.1 2
  have q3 := hm'.1 3
  have q4 := hm'.1 4
  have q5 := hm'.1 5
  have hpair : ∀ {x x' y y' : ℝ}, 0 ≤ x → 0 ≤ x' → 0 ≤ y → 0 ≤ y' → (x = 0 ∨ x' = 0) →
      (y = 0 ∨ y' = 0) → x - x' = y - y' → x = y ∧ x' = y' := fun hx hx' hy hy' ex ey e => by
    rcases ex with ex | ex <;> rcases ey with ey | ey <;> constructor <;> linarith
  fin_cases d <;> simp [axisEnd, equator] at h1 h2 k1 k2
  · obtain ⟨a, a'⟩ := hpair p1 p4 q1 q4 h1 k1 (by linarith)
    obtain ⟨b, b'⟩ := hpair p2 p5 q2 q5 h2 k2 (by linarith)
    funext n
    fin_cases n <;> simp <;> linarith
  · obtain ⟨a, a'⟩ := hpair p2 p5 q2 q5 h1 k1 (by linarith)
    obtain ⟨b, b'⟩ := hpair p3 p0 q3 q0 h2 k2 (by linarith)
    funext n
    fin_cases n <;> simp <;> linarith
  · obtain ⟨a, a'⟩ := hpair p3 p0 q3 q0 h1 k1 (by linarith)
    obtain ⟨b, b'⟩ := hpair p4 p1 q4 q1 h2 k2 (by linarith)
    funext n
    fin_cases n <;> simp <;> linarith

/-- **Every point has weights.** -/
theorem exists_admissible (d : Fin 3) {c : Fin 4 → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hc' : ∀ i, 2 * c i ≤ ∑ j, c j) :
    ∃ m, Admissible d m ∧ ∀ i, cornerSum m i = c i := by
  set P : ℝ := (c 0 + c 2 - c 1 - c 3) / 2 with hP
  set Q : ℝ := (c 0 + c 3 - c 1 - c 2) / 2 with hQ
  set R : ℝ := (c 0 + c 1 - c 2 - c 3) / 2 with hR
  have hS := Fin.sum_univ_four c
  have p0 := hc 0
  have p1 := hc 1
  have p2 := hc 2
  have p3 := hc 3
  have q0 := hc' 0
  have q1 := hc' 1
  have q2 := hc' 2
  have q3 := hc' 3
  rw [hS] at q0 q1 q2 q3
  have hsub : ∀ x : ℝ, max x 0 - max (-x) 0 = x ∧ max x 0 + max (-x) 0 = |x| := fun x => by
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), abs_of_nonpos h]
      exact ⟨by ring, by ring⟩
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), abs_of_nonneg h]
      exact ⟨by ring, by ring⟩
  obtain ⟨sP, aP⟩ := hsub P
  obtain ⟨sQ, aQ⟩ := hsub Q
  obtain ⟨sR, aR⟩ := hsub R
  set U : ℝ := (c 0 + c 1 + c 2 + c 3) / 2 with hU
  have bPQR : |P| + |Q| + |R| ≤ U := by
    rcases abs_cases P with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rcases abs_cases Q with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
      rcases abs_cases R with ⟨e3, -⟩ | ⟨e3, -⟩ <;> rw [e1, e2, e3, hP, hQ, hR, hU] <;> linarith
  have := neg_abs_le P
  have := le_abs_self P
  have := neg_abs_le Q
  have := le_abs_self Q
  have := neg_abs_le R
  have := le_abs_self R
  fin_cases d
  · refine ⟨![(U - |P| - |Q| + R) / 2, max P 0, max Q 0, (U - |P| - |Q| - R) / 2, max (-P) 0,
      max (-Q) 0], ⟨fun n => ?_, fun j => ?_⟩, fun i => ?_⟩
    · fin_cases n <;> simp <;> linarith
    · fin_cases j <;> simp [axisEnd, equator] <;>
        exact le_total _ _
    · obtain ⟨e0, e1, e2, e3⟩ := cornerSum_eq ![(U - |P| - |Q| + R) / 2, max P 0, max Q 0,
        (U - |P| - |Q| - R) / 2, max (-P) 0, max (-Q) 0]
      fin_cases i <;> simp [e0, e1, e2, e3] <;> linarith
  · refine ⟨![max R 0, (U - |R| - |Q| + P) / 2, max Q 0, max (-R) 0, (U - |R| - |Q| - P) / 2,
      max (-Q) 0], ⟨fun n => ?_, fun j => ?_⟩, fun i => ?_⟩
    · fin_cases n <;> simp <;> linarith
    · fin_cases j <;> simp [axisEnd, equator] <;>
        exact le_total _ _
    · obtain ⟨e0, e1, e2, e3⟩ := cornerSum_eq ![max R 0, (U - |R| - |Q| + P) / 2, max Q 0,
        max (-R) 0, (U - |R| - |Q| - P) / 2, max (-Q) 0]
      fin_cases i <;> simp [e0, e1, e2, e3] <;> linarith
  · refine ⟨![max R 0, max P 0, (U - |R| - |P| + Q) / 2, max (-R) 0, max (-P) 0,
      (U - |R| - |P| - Q) / 2], ⟨fun n => ?_, fun j => ?_⟩, fun i => ?_⟩
    · fin_cases n <;> simp <;> linarith
    · fin_cases j <;> simp [axisEnd, equator] <;>
        exact le_total _ _
    · obtain ⟨e0, e1, e2, e3⟩ := cornerSum_eq ![max R 0, max P 0, (U - |R| - |P| + Q) / 2,
        max (-R) 0, max (-P) 0, (U - |R| - |P| - Q) / 2]
      fin_cases i <;> simp [e0, e1, e2, e3] <;> linarith

/-- Every vertex of the four tetrahedra is carried by one that carries given weights. -/
theorem exists_support {d : Fin 3} {m : Fin 6 → ℝ} (hm : Admissible d m) :
    ∃ k, ∀ n, m n ≠ 0 → n ∈ tetVertices d k := by
  have key : ∀ (d : Fin 3) (b b' : Bool), ∃ k : Fin 4, ∀ n,
      n ∈ tetVertices d k ∨ n = equator (axisEnd d) (if b then 0 else 2) ∨
        n = equator (axisEnd d) (if b' then 1 else 3) := by
    decide +kernel
  obtain ⟨b, hb⟩ : ∃ b : Bool, m (equator (axisEnd d) (if b then 0 else 2)) = 0 :=
    (hm.2 0).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  obtain ⟨b', hb'⟩ : ∃ b : Bool, m (equator (axisEnd d) (if b then 1 else 3)) = 0 :=
    (hm.2 1).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  obtain ⟨k, hk⟩ := key d b b'
  exact ⟨k, fun n hn => (hk n).resolve_right
    (not_or.2 ⟨fun e => hn (e ▸ hb), fun e => hn (e ▸ hb')⟩)⟩

/-- A triangle of the octahedron is the side of one of the four tetrahedra. -/
theorem exists_tet_truncation : ∀ (d : Fin 3) (i : Fin 4), ∃ k, strandsAt i ⊆ tetVertices d k := by
  decide +kernel

/-- A hexagon of the octahedron is the side of one of the four tetrahedra. -/
theorem exists_tet_hexagon :
    ∀ (d : Fin 3) (i : Fin 4), ∃ k, (strandsAt i)ᶜ ⊆ tetVertices d k := by
  decide +kernel

/-- The side off an end of the diagonal that is no triangle avoids the strands at a corner. -/
theorem side_cases : ∀ (d : Fin 3) (k : Fin 4) (n : Fin 6),
    (n = axisEnd d ∨ n = axisEnd d + 3) →
      (∃ i, (tetVertices d k).erase n = strandsAt i) ∨
        ∃ i, (tetVertices d k).erase n = (strandsAt i)ᶜ ∧ ∀ j, (strandsAt i)ᶜ ≠ strandsAt j := by
  decide +kernel

/-- The strands at a corner are distinct and none are opposite. -/
theorem strandsAt_pairwise : ∀ (i c c' : Fin 4), c ≠ i → c' ≠ i →
    (strandBetween i c = strandBetween i c' ↔ c = c') ∧
      strandBetween i c' ≠ strandBetween i c + 3 := by
  decide +kernel

/-- The strand between two corners has these ends. -/
theorem strandEnds_strandBetween : ∀ i c : Fin 4, c ≠ i →
    strandEnds (strandBetween i c) = (i, c) ∨ strandEnds (strandBetween i c) = (c, i) := by
  decide +kernel

/-- The strands at a corner are those with an end there. -/
theorem mem_strandsAt_iff : ∀ (n : Fin 6) (i : Fin 4),
    n ∈ strandsAt i ↔ (strandEnds n).1 = i ∨ (strandEnds n).2 = i := by
  decide +kernel

/-- In a tetrahedron around a diagonal only the diagonal joins opposite vertices. -/
theorem opposite_mem_tetVertices : ∀ (d : Fin 3) (k : Fin 4) (n : Fin 6),
    n ∈ tetVertices d k → n + 3 ∈ tetVertices d k → n = axisEnd d ∨ n = axisEnd d + 3 := by
  decide +kernel

/-- The ends of a diagonal are opposite. -/
theorem axisEnd_ne : ∀ d : Fin 3, axisEnd d ≠ axisEnd d + 3 ∧ axisEnd d + 3 + 3 = axisEnd d := by
  decide +kernel

/-- The twice reciprocal pairings of the null vectors of `∞, 0, 1, z`. -/
def vertexNorm (z : ℂ) (a b : Fin 4) : ℝ :=
  ![![0, 1, 1, 1], ![1, 0, 1, Complex.normSq z], ![1, 1, 0, Complex.normSq (1 - z)],
    ![1, Complex.normSq z, Complex.normSq (1 - z), 0]] a b

/-- **Null vectors at the vertices of a tetrahedron with diagonal `{a, b}`** whose pairings are
those of a regular octahedron. -/
theorem exists_scale {a b : Fin 4} (hab : a ≠ b) :
    ∃ s : Fin 4 → ℝ, (∀ c, 0 < s c) ∧ ∀ c c',
      s c * s c' * vertexNorm
          (rightAngleShape (TetEdge.parameterIndex ⟨{a, b}, Finset.card_pair hab⟩)) c c' / 2 =
        if c = c' then 0 else if (c = a ∧ c' = b) ∨ (c = b ∧ c' = a) then 1 else 1 / 2 := by
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
  have hs : 0 < √2 := Real.sqrt_pos.2 two_pos
  have hi : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by rw [← mul_inv, h2]; norm_num
  have hm : √2 * (√2)⁻¹ = (1 : ℝ) := mul_inv_cancel₀ hs.ne'
  refine ⟨if ({a, b} : Finset (Fin 4)) = {0, 1} then ![√2, √2, (√2)⁻¹, (√2)⁻¹] else
    if ({a, b} : Finset (Fin 4)) = {0, 2} then ![√2, (√2)⁻¹, √2, (√2)⁻¹] else
    if ({a, b} : Finset (Fin 4)) = {0, 3} then ![1, 1, 1, 2] else
    if ({a, b} : Finset (Fin 4)) = {1, 2} then ![(√2)⁻¹, √2, √2, √2] else fun _ => 1,
    fun c => ?_, fun c c' => ?_⟩
  · split_ifs <;> fin_cases c <;> simp [hs]
  · fin_cases a <;> fin_cases b <;>
      simp +decide [rightAngleShape, TetEdge.parameterIndex] at hab ⊢ <;>
      fin_cases c <;> fin_cases c' <;>
      simp +decide [vertexNorm, Complex.normSq_apply] <;>
      nlinarith [h2, hi, hm]

end TuraevViro.IdealDeveloping.Octahedron

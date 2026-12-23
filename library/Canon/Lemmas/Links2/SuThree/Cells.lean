import Canon.Lemmas.Links2.SuThree.QuantumDimension
import Canon.Lemmas.Links2.SuThree.SineSums
import Canon.Published2.PrincipalGraphPair.Perron
import Canon.Published2.SuThree.GraphPair

/-!
# Cells in the four graphs of `su(3)`

The values of the connection of `su(3)` are written with the corners of the cells, and the sums over
paths with the three steps `(1, 0)`, `(-1, 1)`, `(0, -1)` between Dynkin labels.

* `cornerValue`: the values as a function of the corners.
* `sum_returnValue`, `sum_oddValue`: the rows are orthonormal.
-/

open Real ComplexConjugate

namespace Published2.SuThree
open Published2.PointedGraph Published2.Paragroup
variable {k : ℕ} {a b c d l m : Vertex k}

/-- Two vertices are joined by at most one edge. -/
theorem principalGraph_adj_eq (l m : Vertex k) : (principalGraph k).adj l m =
    0 ∨ (principalGraph k).adj l m = 1 := by
  have e : (principalGraph k).adj l m = if _ then 1 else 0 := SimpleGraph.adjMatrix_apply _ _ _
  rw [e]
  split_ifs
  exacts [.inr rfl, .inl rfl]

/-- The neighbours of an even vertex. -/
theorem adj_ne_zero_iff_of_even (hl : (l.1.1.val + 2 * l.1.2.val) % 3 = 0) :
    (principalGraph k).adj l m ≠ 0 ↔
      ∃ j, (m.1.1.val : ℤ) = l.1.1.val + stepX j ∧ (m.1.2.val : ℤ) = l.1.2.val + stepY j := by
  have hm := m.2.2
  rw [principalGraph_adj_ne_zero_iff]
  constructor
  · intro h
    obtain h | h | h : (m.1.1.val = l.1.1.val + 1 ∧ m.1.2.val = l.1.2.val) ∨
      (m.1.1.val + 1 = l.1.1.val ∧ m.1.2.val = l.1.2.val + 1) ∨
      (m.1.1.val = l.1.1.val ∧ m.1.2.val + 1 = l.1.2.val) := by omega
    · exact ⟨0, by simp [stepX, h.1], by simp [stepY, h.2]⟩
    · exact ⟨1, by simp [stepX, ← h.1], by simp [stepY, h.2]⟩
    · exact ⟨2, by simp [stepX, h.1], by simp [stepY, ← h.2]⟩
  · rintro ⟨j, h1, h2⟩
    fin_cases j <;> simp [stepX, stepY] at h1 h2 <;> omega

/-- Half the value of the Casimir operator on the representation with label `l`. -/
noncomputable def halfCasimir (l : Vertex k) : ℝ :=
  ((l.1.1.val : ℝ) ^ 2 + l.1.1.val * l.1.2.val + l.1.2.val ^ 2) / 3 + l.1.1.val + l.1.2.val

/-- The angles of the connection. -/
noncomputable def angle (a b c : Vertex k) : ℝ :=
  (halfCasimir b + halfCasimir c - 2 * halfCasimir a + 1 / 3) * (π / (k + 3))

/-- The angle for any pair of Dynkin labels `(x, y)` in place of `b`. -/
noncomputable def angleAt (a c : Vertex k) (x y : ℤ) : ℝ :=
  (((x : ℝ) ^ 2 + x * y + y ^ 2) / 3 + x + y + halfCasimir c - 2 * halfCasimir a + 1 / 3) *
    (π / (k + 3))

theorem angleAt_val (a b c : Vertex k) : angleAt a c b.1.1.val b.1.2.val = angle a b c := by
  simp only [angleAt, angle, halfCasimir, Int.cast_natCast]

theorem angleAt_eq {i : Fin 3} (j : Fin 3) (h1 : (c.1.1.val : ℤ) = a.1.2.val - stepY i)
    (h2 : (c.1.2.val : ℤ) = a.1.1.val - stepX i) :
    angleAt a c (a.1.1.val + stepX j) (a.1.2.val + stepY j) =
      axialAngle ((a.1.1.val + 1) * (π / (k + 3))) ((a.1.2.val + 1) * (π / (k + 3)))
        (π / (k + 3)) i j := by
  replace h1 : (c.1.1.val : ℝ) = a.1.2.val - stepY i := by exact_mod_cast h1
  replace h2 : (c.1.2.val : ℝ) = a.1.1.val - stepX i := by exact_mod_cast h2
  rw [angleAt, halfCasimir, halfCasimir, h1, h2]
  push_cast
  fin_cases i <;> fin_cases j <;> simp [stepX, stepY, axialAngle] <;> ring

/-- The product of sines for the label of a vertex. -/
noncomputable def dimSine (l : Vertex k) : ℝ := sineProduct k l.1.1.val l.1.2.val

theorem dimSine_pos (l : Vertex k) : 0 < dimSine l :=
  sineProduct_pos (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast l.2.1)

theorem dimSine_eq_sineTriple (a : Vertex k) : dimSine a =
    sineTriple ((a.1.1.val + 1) * (π / (k + 3))) ((a.1.2.val + 1) * (π / (k + 3))) := by
  rw [dimSine, sineProduct, sineTriple, Int.cast_natCast, Int.cast_natCast]

theorem dimSine_eq {i : Fin 3} (h1 : (b.1.1.val : ℤ) = a.1.1.val + stepX i)
    (h2 : (b.1.2.val : ℤ) = a.1.2.val + stepY i) :
    dimSine b = sineTriple ((a.1.1.val + 1) * (π / (k + 3)) + stepX i * (π / (k + 3)))
      ((a.1.2.val + 1) * (π / (k + 3)) + stepY i * (π / (k + 3))) := by
  rw [dimSine, h1, h2, sineProduct, sineTriple]
  push_cast
  ring_nf

theorem dimSine_eq' {i : Fin 3} (h1 : (c.1.1.val : ℤ) = a.1.2.val - stepY i)
    (h2 : (c.1.2.val : ℤ) = a.1.1.val - stepX i) :
    dimSine c = sineTriple ((a.1.1.val + 1) * (π / (k + 3)) - stepX i * (π / (k + 3)))
      ((a.1.2.val + 1) * (π / (k + 3)) - stepY i * (π / (k + 3))) := by
  rw [dimSine, h1, h2, sineProduct, sineTriple]
  push_cast
  ring_nf

/-- A sum over the neighbours of an even vertex. -/
theorem sum_adj_mul_of_even (D : ℤ → ℤ → ℝ)
    (hD : ∀ x y : ℤ, x = -1 ∨ y = -1 ∨ x + y = k + 1 → D x y = 0)
    (hl : (l.1.1.val + 2 * l.1.2.val) % 3 = 0) :
    ∑ m, ((principalGraph k).adj l m : ℝ) * D m.1.1.val m.1.2.val =
      ∑ j, D (l.1.1.val + stepX j) (l.1.2.val + stepY j) := by
  have h1 := l.2.1
  simp only [principalGraph_adj, hl, if_true, add_mul, Finset.sum_add_distrib]
  rw [sum_vertex_ite D (by omega) fun h => hD _ _ (by omega),
    sum_vertex_ite D (by omega) fun h => hD _ _ (by omega),
    sum_vertex_ite D (by omega) fun h => hD _ _ (by omega), Fin.sum_univ_three]
  simp [stepX, stepY, sub_eq_add_neg]

/-- Numbers with real quotients have arguments that differ by a multiple of `π`. -/
theorem sin_sub_eq_zero {r s x y : ℝ} (hs : s ≠ 0)
    (h : (r : ℂ) * Complex.exp (x * Complex.I) = s * Complex.exp (y * Complex.I)) :
    sin (y - x) = 0 := by
  have h1 := congrArg (fun z => (z * Complex.exp (-x * Complex.I)).im) h
  simp only [mul_assoc, ← Complex.exp_add, ← add_mul, Complex.im_ofReal_mul] at h1
  rw [add_neg_cancel, zero_mul, Complex.exp_zero, Complex.one_im, mul_zero, ← sub_eq_add_neg,
    ← Complex.ofReal_sub, Complex.exp_ofReal_mul_I_im] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left hs

theorem sin_angle_pos (k : ℕ) : 0 < sin (π / (k + 3)) := by
  refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
  exact div_lt_self pi_pos (by linarith [k.cast_nonneg (α := ℝ)])

/-- The rows for an even vertex. -/
theorem sum_dimSine (ha : (a.1.1.val + 2 * a.1.2.val) % 3 = 0) {c c' : Vertex k} {i i' : Fin 3}
    (h1 : (c.1.1.val : ℤ) = a.1.2.val - stepY i) (h2 : (c.1.2.val : ℤ) = a.1.1.val - stepX i)
    (h1' : (c'.1.1.val : ℤ) = a.1.2.val - stepY i') (h2' : (c'.1.2.val : ℤ) =
      a.1.1.val - stepX i') :
    ∑ b, ((principalGraph k).adj a b : ℝ) * (dimSine b / (sin (angle a b c) * sin (angle a b c'))) =
      if i = i' then dimSine a ^ 2 / (dimSine c * sin (π / (k + 3)) ^ 2) else 0 := by
  have h := sum_sineTriple (p := (a.1.1.val + 1) * (π / (k + 3)))
    (r := (a.1.2.val + 1) * (π / (k + 3))) (t := π / (k + 3)) (sin_angle_pos k).ne'
    (i := i) (i' := i') (by rw [← dimSine_eq' h1 h2]; exact (dimSine_pos c).ne')
    (by rw [← dimSine_eq' h1' h2']; exact (dimSine_pos c').ne')
  have h3 := sum_adj_mul_of_even (l := a) (fun x y => sineProduct k x y /
    (sin (angleAt a c x y) * sin (angleAt a c' x y))) (fun x y hxy => by
      rw [sineProduct_eq_zero hxy, zero_div]) ha
  simp only [angleAt_val, angleAt_eq _ h1 h2, angleAt_eq _ h1' h2'] at h3
  refine h3.trans (.trans (Finset.sum_congr rfl fun j _ => ?_) (h.trans ?_))
  · congr 1
    rw [sineProduct, sineTriple]
    push_cast
    ring_nf
  · rw [← dimSine_eq' h1 h2, ← dimSine_eq_sineTriple]

/-- The number of vertical edges. -/
theorem card_edge (a c : Vertex k) : Fintype.card ((graphPair k).perronFourGraphs.Edge a c) =
    if (a.1.1.val + 2 * a.1.2.val) % 3 = 0 then
      if (c.1.1.val + 2 * c.1.2.val) % 3 = 0 then 0 else (principalGraph k).adj (conjugate a) c
    else if (c.1.1.val + 2 * c.1.2.val) % 3 = 0 then (principalGraph k).adj a
      (conjugate c) else 0 := by
  refine (Fintype.card_fin _).trans ?_
  simp only [graphPair, Sum.elim_inl, Sum.elim_inr, even_level_iff]
  split_ifs <;> rfl

theorem side_eq (a : Vertex k) : (graphPair k).perronFourGraphs.upper.side a = false ↔
    (a.1.1.val + 2 * a.1.2.val) % 3 = 0 := by
  rw [← even_level_iff]
  exact decide_eq_false_iff_not.trans (((isLevel_principalGraph k).mem_oddVertices a).not.trans
    Nat.not_odd_iff_even)

theorem weight_eq (l : Vertex k) : (graphPair k).perronFourGraphs.upperWeight l =
    dimSine l / sineProduct k 0 0 ∧ (graphPair k).perronFourGraphs.lowerWeight l =
    dimSine l / sineProduct k 0 0 := by
  have h0 : sineProduct k 0 0 = sin (π / (k + 3)) ^ 2 * sin (2 * (π / (k + 3))) := by
    simp only [sineProduct, Int.cast_zero, zero_add, one_mul]
    ring_nf
  have h := perronVector_principalGraph l
  rw [← h0] at h
  have h1 : dimSine l = sin ((l.1.1.val + 1) * (π / (k + 3))) * sin ((l.1.2.val + 1) *
      (π / (k + 3))) *
        sin ((l.1.1.val + l.1.2.val + 2) * (π / (k + 3))) := by
    rw [dimSine_eq_sineTriple, sineTriple]
    ring_nf
  rw [← h1] at h
  exact ⟨h, h⟩

/-- The value of the connection on a cell whose right and lower edges lead back to `a`. -/
noncomputable def returnValue (a b c : Vertex k) : ℂ :=
  (√(dimSine b * dimSine c) / dimSine a * (sin (π / (k + 3)) / sin (angle a b c)) : ℝ) *
    Complex.exp (angle a b c * Complex.I)

/-- The value of the connection as a function of the corners. -/
noncomputable def cornerValue (a b c d : Vertex k) : ℂ :=
  if (a.1.1.val + 2 * a.1.2.val) % 3 = 0 then if d.1 = a.1.swap then returnValue a b c else 1
  else (√(dimSine b * dimSine c / (dimSine a * dimSine d)) : ℝ) *
    conj (if c.1 = b.1.swap then returnValue b a d else 1)

theorem conjugate_val (ha : (a.1.1.val + 2 * a.1.2.val) % 3 = 0) : (conjugate a).1 = a.1.swap := by
  rw [conjugate, dif_pos ha]

/-- The neighbours of the conjugate of an even vertex. -/
theorem adj_conjugate_ne_zero_iff (ha : (a.1.1.val + 2 * a.1.2.val) % 3 = 0) :
    (principalGraph k).adj (conjugate a) c ≠ 0 ↔
      ∃ i, (c.1.1.val : ℤ) = a.1.2.val - stepY i ∧ (c.1.2.val : ℤ) = a.1.1.val - stepX i := by
  have ha' : ((conjugate a).1.1.val + 2 * (conjugate a).1.2.val) % 3 = 0 := by
    rw [conjugate_val ha, Prod.fst_swap, Prod.snd_swap]
    omega
  have key : ∀ j, stepX j = -stepY (2 - j) ∧ stepY j = -stepX (2 - j) := by decide
  rw [adj_ne_zero_iff_of_even ha', conjugate_val ha]
  constructor
  · rintro ⟨j, h1, h2⟩
    exact ⟨2 - j, by rw [h1, (key j).1]; rfl, by rw [h2, (key j).2]; rfl⟩
  · rintro ⟨j, h1, h2⟩
    refine ⟨2 - j, ?_, ?_⟩
    · rw [h1, (key (2 - j)).1, sub_sub_cancel]; rfl
    · rw [h2, (key (2 - j)).2, sub_sub_cancel]; rfl

theorem returnValue_mul_conj (a b c c' : Vertex k) :
    returnValue a b c * conj (returnValue a b c') =
      Complex.exp ((halfCasimir c - halfCasimir c') * (π / (k + 3)) * Complex.I) *
        (√(dimSine c) * √(dimSine c') * sin (π / (k + 3)) ^ 2 / dimSine a ^ 2 *
          (dimSine b / (sin (angle a b c) * sin (angle a b c'))) : ℝ) := by
  have h1 : Complex.exp (angle a b c * Complex.I) * conj (Complex.exp (angle a b c' * Complex.I)) =
      Complex.exp ((halfCasimir c - halfCasimir c') * (π / (k + 3)) * Complex.I) := by
    rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal, angle,
      angle]
    push_cast
    ring_nf
  have h2 : √(dimSine b * dimSine c) / dimSine a * (sin (π / (k + 3)) / sin (angle a b c)) *
      (√(dimSine b * dimSine c') / dimSine a * (sin (π / (k + 3)) / sin (angle a b c'))) =
      √(dimSine c) * √(dimSine c') * sin (π / (k + 3)) ^ 2 / dimSine a ^ 2 *
          (dimSine b / (sin (angle a b c) * sin (angle a b c'))) := by
    rw [Real.sqrt_mul (dimSine_pos b).le, Real.sqrt_mul (dimSine_pos b).le]
    linear_combination (√(dimSine c) * √(dimSine c') * sin (π / (k + 3)) ^ 2 / dimSine a ^ 2 /
      (sin (angle a b c) * sin (angle a b c'))) * Real.mul_self_sqrt (dimSine_pos b).le
  rw [← h1, ← h2, returnValue, returnValue, map_mul, Complex.conj_ofReal]
  push_cast
  ring

theorem sum_returnValue (ha : (a.1.1.val + 2 * a.1.2.val) % 3 = 0) {c' : Vertex k}
    (hc : (principalGraph k).adj (conjugate a) c ≠ 0)
    (hc' : (principalGraph k).adj (conjugate a) c' ≠ 0) :
    ∑ b, ((principalGraph k).adj a b : ℂ) * (returnValue a b c * conj (returnValue a b c')) =
      if c = c' then 1 else 0 := by
  obtain ⟨i, h1, h2⟩ := (adj_conjugate_ne_zero_iff ha).1 hc
  obtain ⟨i', h1', h2'⟩ := (adj_conjugate_ne_zero_iff ha).1 hc'
  have h3 : i = i' ↔ c = c' := by
    constructor
    · rintro rfl
      exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · rintro rfl
      have h4 : stepX i = stepX i' := by omega
      revert h4
      clear * -
      decide +revert
  have h := sum_dimSine ha h1 h2 h1' h2'
  have h5 : ∑ b, ((principalGraph k).adj a b : ℂ) * (returnValue a b c * conj (returnValue a b c'))
      =
      Complex.exp ((halfCasimir c - halfCasimir c') * (π / (k + 3)) * Complex.I) *
        (√(dimSine c) * √(dimSine c') * sin (π / (k + 3)) ^ 2 / dimSine a ^ 2 *
          ∑ b, ((principalGraph k).adj a b : ℝ) *
            (dimSine b / (sin (angle a b c) * sin (angle a b c'))) : ℝ) := by
    simp only [returnValue_mul_conj]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h5, h, ← if_congr h3 rfl rfl]
  split_ifs with h6
  · obtain rfl := h3.1 h6
    have h7 : √(dimSine c) * √(dimSine c) * sin (π / (k + 3)) ^ 2 / dimSine a ^ 2 *
        (dimSine a ^ 2 / (dimSine c * sin (π / (k + 3)) ^ 2)) = 1 := by
      have h8 := (dimSine_pos a).ne'
      have h9 := (dimSine_pos c).ne'
      have h10 := (sin_angle_pos k).ne'
      rw [Real.mul_self_sqrt (dimSine_pos c).le]
      field_simp
    rw [h7, sub_self, zero_mul, zero_mul, Complex.exp_zero, Complex.ofReal_one, one_mul]
  · rw [mul_zero, Complex.ofReal_zero, mul_zero]

/-- The number of ways from `a` to `d` through an even vertex `b` along two sides of a cell, for odd
vertices `a` and `d`: an edge of the principal graph from `a` to `b`, then a vertical edge from `b`
to `d`. The vertical edges at an even vertex lead to the neighbours of its conjugate. -/
def wayCount (a d b : Vertex k) : ℕ :=
  if (b.1.1.val + 2 * b.1.2.val) % 3 = 0 then
    (principalGraph k).adj a b * (principalGraph k).adj (conjugate b) d else 0

theorem wayCount_eq_one_or (a d b : Vertex k) : wayCount a d b = 0 ∨ wayCount a d b = 1 := by
  rw [wayCount]
  split_ifs
  · obtain h | h := principalGraph_adj_eq a b <;>
      obtain h' | h' := principalGraph_adj_eq (conjugate b) d <;> simp [h, h']
  · exact .inl rfl

theorem wayCount_ne_zero_iff : wayCount a d b ≠ 0 ↔ (b.1.1.val + 2 * b.1.2.val) % 3 = 0 ∧
    (∃ j, (a.1.1.val : ℤ) = b.1.1.val + stepX j ∧ (a.1.2.val : ℤ) = b.1.2.val + stepY j) ∧
    ∃ i, (d.1.1.val : ℤ) = b.1.2.val - stepY i ∧ (d.1.2.val : ℤ) = b.1.1.val - stepX i := by
  rw [wayCount]
  split_ifs with h
  · rw [mul_ne_zero_iff, (principalGraph k).adj_comm, adj_ne_zero_iff_of_even h,
      adj_conjugate_ne_zero_iff h, and_iff_right h]
  · simp [h]

/-- There are at most two ways from `a` to `d`, one for each order of two steps. -/
theorem wayCount_eq {e : Vertex k} {i j : Fin 3} (he : (e.1.1.val + 2 * e.1.2.val) % 3 = 0)
    (h1 : (a.1.1.val : ℤ) = e.1.1.val + stepX j) (h2 : (a.1.2.val : ℤ) = e.1.2.val + stepY j)
    (h3 : (d.1.1.val : ℤ) = e.1.2.val - stepY i) (h4 : (d.1.2.val : ℤ) = e.1.1.val - stepX i)
    (b : Vertex k) : wayCount a d b = (if b = e then 1 else 0) +
      if i ≠ j ∧ (b.1.1.val : ℤ) = e.1.1.val + stepX j - stepX i ∧
        (b.1.2.val : ℤ) = e.1.2.val + stepY j - stepY i then 1 else 0 := by
  have hstep : ∀ i j i' j', stepX i + stepX j = stepX i' + stepX j' →
      stepY i + stepY j = stepY i' + stepY j' → i' = i ∧ j' = j ∨ i' = j ∧ j' = i := by decide
  have hne : ∀ i j, i ≠ j → stepX i ≠ stepX j := by decide
  have ht : ∀ i, (stepX i + 2 * stepY i) % 3 = 1 := by decide
  have hi := ht i
  have hj := ht j
  have hself : wayCount a d e ≠ 0 := wayCount_ne_zero_iff.2 ⟨he, ⟨j, h1, h2⟩, i, h3, h4⟩
  by_cases hbe : b = e
  · subst hbe
    rw [if_pos rfl, if_neg, add_zero]
    · exact (wayCount_eq_one_or a d b).resolve_left hself
    · rintro ⟨h5, h6, -⟩
      exact hne i j h5 (by omega)
  · rw [if_neg hbe, zero_add]
    split_ifs with h
    · refine (wayCount_eq_one_or a d b).resolve_left (wayCount_ne_zero_iff.2 ⟨by omega, ⟨i, ?_, ?_⟩,
        j, ?_, ?_⟩) <;> omega
    · by_contra h0
      obtain ⟨-, ⟨j', h5, h6⟩, i', h7, h8⟩ := wayCount_ne_zero_iff.1 h0
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hstep i j i' j' (by omega) (by omega)
      · exact hbe (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
      · refine h ⟨?_, by omega, by omega⟩
        rintro rfl
        exact hbe (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

/-- The value of the connection for odd corners `a` and `d`, as a function of the other corners. -/
noncomputable def oddValue (a d b e : Vertex k) : ℂ :=
  (√(dimSine b * dimSine e / (dimSine a * dimSine d)) : ℝ) *
    if b = e then conj (returnValue b a d) else 1

theorem oddValue_self (a d e : Vertex k) : oddValue a d e e =
    (sin (π / (k + 3)) / sin (angle e a d) : ℝ) * Complex.exp (-(angle e a d * Complex.I)) := by
  have h0 := dimSine_pos e
  have h1 : 0 < dimSine a * dimSine d := mul_pos (dimSine_pos a) (dimSine_pos d)
  have h2 : √(dimSine e * dimSine e / (dimSine a * dimSine d)) *
      (√(dimSine a * dimSine d) / dimSine e * (sin (π / (k + 3)) / sin (angle e a d))) =
      sin (π / (k + 3)) / sin (angle e a d) := by
    have h3 := (Real.sqrt_pos.2 h1).ne'
    rw [Real.sqrt_div (mul_self_nonneg _), Real.sqrt_mul_self h0.le]
    field_simp
  rw [oddValue, if_pos rfl, returnValue, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, h2, mul_neg]

theorem angle_add_angle {e e' : Vertex k} {i j : Fin 3} (hij : i ≠ j)
    (h1 : (a.1.1.val : ℤ) = e.1.1.val + stepX j) (h2 : (a.1.2.val : ℤ) = e.1.2.val + stepY j)
    (h3 : (d.1.1.val : ℤ) = e.1.2.val - stepY i) (h4 : (d.1.2.val : ℤ) = e.1.1.val - stepX i)
    (h5 : (e'.1.1.val : ℤ) = e.1.1.val + stepX j - stepX i)
    (h6 : (e'.1.2.val : ℤ) = e.1.2.val + stepY j - stepY i) : angle e' a d = -angle e a d := by
  replace h1 : (a.1.1.val : ℝ) = e.1.1.val + stepX j := by exact_mod_cast h1
  replace h2 : (a.1.2.val : ℝ) = e.1.2.val + stepY j := by exact_mod_cast h2
  replace h3 : (d.1.1.val : ℝ) = e.1.2.val - stepY i := by exact_mod_cast h3
  replace h4 : (d.1.2.val : ℝ) = e.1.1.val - stepX i := by exact_mod_cast h4
  replace h5 : (e'.1.1.val : ℝ) = e.1.1.val + stepX j - stepX i := by exact_mod_cast h5
  replace h6 : (e'.1.2.val : ℝ) = e.1.2.val + stepY j - stepY i := by exact_mod_cast h6
  simp only [angle, halfCasimir, h1, h2, h3, h4, h5, h6]
  fin_cases i <;> fin_cases j <;> simp [stepX, stepY] at hij ⊢ <;> ring

theorem oddValue_mul_conj_self (a d e : Vertex k) : oddValue a d e e * conj (oddValue a d e e) =
    (sin (π / (k + 3)) ^ 2 / sin (angle e a d) ^ 2 : ℝ) := by
  have h : Complex.exp (-(angle e a d * Complex.I)) * conj (Complex.exp (-(angle e a d *
      Complex.I))) =
      1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add, map_neg, map_mul, Complex.conj_I,
      Complex.conj_ofReal,
      mul_neg, neg_neg, neg_add_cancel, Complex.exp_zero]
  rw [oddValue_self, map_mul, Complex.conj_ofReal, mul_mul_mul_comm, h, mul_one,
    ← Complex.ofReal_mul,
    div_mul_div_comm, sq, sq]

theorem oddValue_of_ne {e : Vertex k} (h : b ≠ e) : oddValue a d b e =
    (√(dimSine b * dimSine e / (dimSine a * dimSine d)) : ℝ) := by
  rw [oddValue, if_neg h, mul_one]

theorem sum_oddValue {e e' : Vertex k} (he : wayCount a d e ≠ 0) (he' : wayCount a d e' ≠ 0) :
    ∑ b, (wayCount a d b : ℂ) * (oddValue a d b e * conj (oddValue a d b e')) =
      if e = e' then 1 else 0 := by
  obtain ⟨h0, ⟨j, h1, h2⟩, i, h3, h4⟩ := wayCount_ne_zero_iff.1 he
  have hw := wayCount_eq h0 h1 h2 h3 h4
  have hangle : angle e a d = axialAngle ((e.1.1.val + 1) * (π / (k + 3)))
      ((e.1.2.val + 1) * (π / (k + 3))) (π / (k + 3)) i j := by
    rw [← angleAt_val, h1, h2, angleAt_eq j h3 h4]
  have hsum : ∑ b, (wayCount a d b : ℂ) * (oddValue a d b e * conj (oddValue a d b e')) =
      oddValue a d e e * conj (oddValue a d e e') + ∑ b : Vertex k, if i ≠ j ∧
        (b.1.1.val : ℤ) = e.1.1.val + stepX j - stepX i ∧
        (b.1.2.val : ℤ) = e.1.2.val + stepY j - stepY i
        then oddValue a d b e * conj (oddValue a d b e') else 0 := by
    simp only [hw, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul, ite_mul,
      one_mul,
      zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hne : ∀ i j, i ≠ j → stepX i ≠ stepX j := by decide
  have hbound : ∀ i, stepX i ≤ 1 ∧ stepY i ≤ 1 ∧ -1 ≤ stepX i + stepY i := by decide
  have ht : ∀ i, (stepX i + 2 * stepY i) % 3 = 1 := by decide
  have hi := ht i
  have hj := ht j
  have hbi := hbound i
  have ha := a.2.1
  rw [hsum]
  by_cases hee : e = e'
  · subst hee
    rw [if_pos rfl, oddValue_mul_conj_self, hangle]
    by_cases hij : i = j
    · subst hij
      have h5 := (sin_angle_pos k).ne'
      rw [Finset.sum_eq_zero fun b _ => if_neg fun h => h.1 rfl, add_zero, axialAngle, sub_self,
        zero_add,
        div_self (pow_ne_zero 2 h5), Complex.ofReal_one]
    · have h5 : ∑ b : Vertex k, (if i ≠ j ∧
          (b.1.1.val : ℤ) = e.1.1.val + stepX j - stepX i ∧
          (b.1.2.val : ℤ) = e.1.2.val + stepY j - stepY i
          then oddValue a d b e * conj (oddValue a d b e) else 0) =
          (∑ b : Vertex k, (if (b.1.1.val : ℤ) = e.1.1.val + stepX j - stepX i ∧
            (b.1.2.val : ℤ) = e.1.2.val + stepY j - stepY i then 1 else 0) *
            (sineProduct k b.1.1.val b.1.2.val * (dimSine e / (dimSine a * dimSine d))) : ℝ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases h : (b.1.1.val : ℤ) = e.1.1.val + stepX j - stepX i ∧
          (b.1.2.val : ℤ) = e.1.2.val + stepY j - stepY i
        · have hbe : b ≠ e := by
            rintro rfl
            exact hne i j hij (by omega)
          rw [if_pos ⟨hij, h⟩, if_pos h, one_mul, oddValue_of_ne hbe, Complex.conj_ofReal,
            ← Complex.ofReal_mul, Real.mul_self_sqrt, mul_div_assoc]
          · rfl
          · have := dimSine_pos a; have := dimSine_pos b; have := dimSine_pos d; have :=
              dimSine_pos e
            positivity
        · rw [if_neg fun h' => h h'.2, if_neg h, zero_mul, Complex.ofReal_zero]
      rw [h5, sum_vertex_ite (fun x y => sineProduct k x y * (dimSine e / (dimSine a * dimSine d)))
        (by omega) fun h => by rw [sineProduct_eq_zero (by omega), zero_mul], ← Complex.ofReal_add]
      have h6 := sineTriple_mul_sineTriple (p := (e.1.1.val + 1) * (π / (k + 3)))
        (r := (e.1.2.val + 1) * (π / (k + 3))) (t := π / (k + 3)) hij
        (by rw [← dimSine_eq' h3 h4]; exact (dimSine_pos d).ne')
        (by rw [← dimSine_eq h1 h2]; exact (dimSine_pos a).ne')
      rw [← dimSine_eq' h3 h4, ← dimSine_eq h1 h2, ← dimSine_eq_sineTriple] at h6
      have h7 : sineProduct k (e.1.1.val + stepX j - stepX i) (e.1.2.val + stepY j - stepY i) =
          sineTriple ((e.1.1.val + 1) * (π / (k + 3)) + stepX j * (π / (k + 3)) -
            stepX i * (π / (k + 3))) ((e.1.2.val + 1) * (π / (k + 3)) + stepY j * (π / (k + 3)) -
            stepY i * (π / (k + 3))) := by
        rw [sineProduct, sineTriple]
        push_cast
        ring_nf
      rw [h7, ← mul_div_assoc (sineTriple _ _), h6, add_sub_cancel, Complex.ofReal_one]
  · have h5 := hw e'
    rw [if_neg (Ne.symm hee), zero_add] at h5
    have h6 : i ≠ j ∧ (e'.1.1.val : ℤ) = e.1.1.val + stepX j - stepX i ∧
        (e'.1.2.val : ℤ) = e.1.2.val + stepY j - stepY i := by
      by_contra h
      rw [if_neg h] at h5
      exact he' h5
    rw [if_neg hee, Finset.sum_eq_single e', if_pos h6, oddValue_of_ne hee, oddValue_of_ne
      (Ne.symm hee),
      Complex.conj_ofReal, mul_comm (dimSine e'), mul_comm (oddValue a d e e), ← mul_add,
        oddValue_self,
      oddValue_self, angle_add_angle h6.1 h1 h2 h3 h4 h6.2.1 h6.2.2, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    · rw [sin_neg, div_neg]
      push_cast
      ring_nf
    · intro b _ hb
      refine if_neg fun h => hb (Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;> omega
    · exact fun h => (h (Finset.mem_univ _)).elim

/-- An edge joins an even and an odd vertex. -/
theorem parity_of_adj (h : (principalGraph k).adj l m ≠ 0) :
    (l.1.1.val + 2 * l.1.2.val) % 3 = 0 ↔ ¬(m.1.1.val + 2 * m.1.2.val) % 3 = 0 := by
  have h1 := principalGraph_adj_ne_zero_iff.1 h
  have h2 := l.2.2
  have h3 := m.2.2
  omega

/-- Between two different even vertices there is at most one path of length two. -/
theorem eq_of_adj_of_adj {b' : Vertex k} (ha : (a.1.1.val + 2 * a.1.2.val) % 3 = 0) (had : a ≠ d)
    (hd : (d.1.1.val + 2 * d.1.2.val) % 3 = 0) (h1 : (principalGraph k).adj a b ≠ 0)
    (h2 : (principalGraph k).adj d b ≠ 0) (h1' : (principalGraph k).adj a b' ≠ 0)
    (h2' : (principalGraph k).adj d b' ≠ 0) : b = b' := by
  obtain ⟨i, hi, hi'⟩ := (adj_ne_zero_iff_of_even ha).1 h1
  obtain ⟨j, hj, hj'⟩ := (adj_ne_zero_iff_of_even hd).1 h2
  obtain ⟨i', h3, h3'⟩ := (adj_ne_zero_iff_of_even ha).1 h1'
  obtain ⟨j', h4, h4'⟩ := (adj_ne_zero_iff_of_even hd).1 h2'
  have key : ∀ i j i' j', stepX i - stepX j = stepX i' - stepX j' →
      stepY i - stepY j = stepY i' - stepY j' → i = i' ∨ i = j := by decide
  obtain rfl | rfl := key i j i' j' (by omega) (by omega)
  · exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · exact (had (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))).elim

/-- If there is a path between the conjugates, then there is one between the vertices. -/
theorem sum_adj_mul_adj (ha : (a.1.1.val + 2 * a.1.2.val) % 3 = 0) (had : a ≠ d)
    (hd : (d.1.1.val + 2 * d.1.2.val) % 3 = 0) (h1 : (principalGraph k).adj (conjugate a) c ≠ 0)
    (h2 : (principalGraph k).adj (conjugate d) c ≠ 0) :
    ∑ b, (principalGraph k).adj a b * (principalGraph k).adj d b = 1 := by
  obtain ⟨i, hi, hi'⟩ := (adj_conjugate_ne_zero_iff ha).1 h1
  obtain ⟨j, hj, hj'⟩ := (adj_conjugate_ne_zero_iff hd).1 h2
  obtain ⟨b, hb, hb'⟩ : ∃ b : Vertex k, (b.1.1.val : ℤ) = a.1.1.val + stepX j ∧
      (b.1.2.val : ℤ) = a.1.2.val + stepY j := by
    have hstep : ∀ i, stepX i = 1 ∧ stepY i = 0 ∨ stepX i = -1 ∧ stepY i = 1 ∨
        stepX i = 0 ∧ stepY i = -1 := by decide
    have h3 := hstep i
    have h4 := hstep j
    have h5 := a.2.1
    have h6 := c.2.1
    have h7 := d.2.1
    have hij : stepX i ≠ stepX j := fun h => had
      (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
    exact ⟨⟨(⟨(a.1.1.val + stepX j).toNat, by omega⟩, ⟨(a.1.2.val + stepY j).toNat, by omega⟩), by
      simp only; omega⟩, by simp only; omega, by simp only; omega⟩
  have h3 : (principalGraph k).adj a b ≠ 0 := (adj_ne_zero_iff_of_even ha).2 ⟨j, hb, hb'⟩
  have h4 : (principalGraph k).adj d b ≠ 0 := (adj_ne_zero_iff_of_even hd).2 ⟨i, by omega, by omega⟩
  rw [Finset.sum_eq_single b]
  · rw [(principalGraph_adj_eq a b).resolve_left h3, (principalGraph_adj_eq d b).resolve_left h4]
  · intro b' _ hb'
    by_contra h
    obtain ⟨h5, h6⟩ := mul_ne_zero_iff.1 h
    exact hb' (eq_of_adj_of_adj ha had hd h5 h6 h3 h4)
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem conjugate_parity (a : Vertex k) :
    ((conjugate a).1.1.val + 2 * (conjugate a).1.2.val) % 3 = 0 ↔
      (a.1.1.val + 2 * a.1.2.val) % 3 = 0 := by
  rw [← even_level_iff, ← even_level_iff, level_conjugate]

/-- Neighbours of an even vertex and of its conjugate are the corners of a cell. -/
theorem exists_cell (ha : (a.1.1.val + 2 * a.1.2.val) % 3 = 0) (hb : (principalGraph k).adj a b ≠ 0)
    (hc : (principalGraph k).adj (conjugate a) c ≠ 0) (hd : d = conjugate a) :
    ∃ (_ : Fin ((graphPair k).perronFourGraphs.upper.adj a b))
      (_ : (graphPair k).perronFourGraphs.Edge a c) (_ : (graphPair k).perronFourGraphs.Edge b d)
      (_ : Fin ((graphPair k).perronFourGraphs.lower.adj c d)), True := by
  have hb' := parity_of_adj hb
  have hc' := parity_of_adj hc
  rw [conjugate_parity] at hc'
  have h₂ : Fintype.card ((graphPair k).perronFourGraphs.Edge a c) ≠ 0 := by
    rwa [card_edge, if_pos ha, if_neg (by tauto)]
  have h₃ : Fintype.card ((graphPair k).perronFourGraphs.Edge b d) ≠ 0 := by
    rwa [card_edge, if_neg (by tauto), hd, if_pos ((conjugate_parity a).2 ha), conjugate_conjugate,
      (principalGraph k).adj_comm]
  have h₄ : (principalGraph k).adj c d ≠ 0 := by rwa [hd, (principalGraph k).adj_comm]
  exact ⟨⟨0, Nat.pos_of_ne_zero hb⟩, (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero h₂)).some,
    (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero h₃)).some, ⟨0, Nat.pos_of_ne_zero h₄⟩, trivial⟩

theorem val_eq_swap_iff (ha : (a.1.1.val + 2 * a.1.2.val) % 3 = 0) :
    d.1 = a.1.swap ↔ d = conjugate a := by
  rw [Subtype.ext_iff, conjugate_val ha]

theorem dimSine_conjugate (a : Vertex k) : dimSine (conjugate a) = dimSine a := by
  by_cases ha : (a.1.1.val + 2 * a.1.2.val) % 3 = 0
  · rw [dimSine_eq_sineTriple, dimSine_eq_sineTriple, conjugate_val ha, Prod.fst_swap,
      Prod.snd_swap,
      sineTriple, sineTriple, add_comm ((a.1.2.val + 1 : ℝ) * _), mul_comm (sin _)]
  · rw [conjugate, dif_neg ha]

theorem returnValue_conjugate (ha : (a.1.1.val + 2 * a.1.2.val) % 3 = 0) (b c : Vertex k) :
    returnValue (conjugate a) c b = returnValue a b c := by
  have h1 : halfCasimir (conjugate a) = halfCasimir a := by
    rw [halfCasimir, halfCasimir, conjugate_val ha, Prod.fst_swap, Prod.snd_swap]
    ring
  rw [returnValue, returnValue, angle, angle, h1, dimSine_conjugate, mul_comm (dimSine c), add_comm
    (halfCasimir c)]

theorem oddValue_comm (a d b e : Vertex k) : oddValue a d b e = oddValue a d e b := by
  obtain rfl | h := eq_or_ne b e
  · rfl
  · rw [oddValue_of_ne h, oddValue_of_ne h.symm, mul_comm (dimSine b)]

theorem cornerValue_of_odd (ha : ¬(a.1.1.val + 2 * a.1.2.val) % 3 = 0)
    (hb : (b.1.1.val + 2 * b.1.2.val) % 3 = 0) (c : Vertex k) :
    cornerValue a b c d = oddValue a d b (conjugate c) := by
  have h : c = conjugate b ↔ b = conjugate c :=
    ⟨fun h => by rw [h, conjugate_conjugate], fun h => by rw [h, conjugate_conjugate]⟩
  simp only [cornerValue, if_neg ha, oddValue, val_eq_swap_iff hb, apply_ite conj, map_one,
    dimSine_conjugate, h]

/-- Orthonormality for even corners `a` and `d`. -/
theorem sum_even (ha : (a.1.1.val + 2 * a.1.2.val) % 3 = 0)
    (hd : (d.1.1.val + 2 * d.1.2.val) % 3 = 0) {c' : Vertex k}
    (h1 : (principalGraph k).adj (conjugate a) c ≠ 0)
    (h2 : (principalGraph k).adj d c ≠ 0) (h1' : (principalGraph k).adj (conjugate a) c' ≠ 0)
    (h2' : (principalGraph k).adj d c' ≠ 0) :
    ∑ b, ((principalGraph k).adj a b * (principalGraph k).adj (conjugate d) b : ℂ) *
      ((if d = conjugate a then returnValue a b c else 1) *
        conj (if d = conjugate a then returnValue a b c' else 1)) = if c = c' then 1 else 0 := by
  by_cases h : d = conjugate a
  · subst h
    simp only [if_true, conjugate_conjugate]
    rw [← sum_returnValue ha h1 h1']
    refine Finset.sum_congr rfl fun b _ => ?_
    obtain h | h := principalGraph_adj_eq a b <;> simp [h]
  · have hda : conjugate a ≠ d := Ne.symm h
    have had : a ≠ conjugate d := fun h' => h (by rw [h', conjugate_conjugate])
    rw [if_pos (eq_of_adj_of_adj ((conjugate_parity a).2 ha) hda hd h1 h2 h1' h2')]
    have h3 := sum_adj_mul_adj ha had ((conjugate_parity d).2 hd) h1
      (by rwa [conjugate_conjugate] : (principalGraph k).adj (conjugate (conjugate d)) c ≠ 0)
    simp only [if_neg h, map_one, mul_one]
    exact_mod_cast h3

end Published2.SuThree

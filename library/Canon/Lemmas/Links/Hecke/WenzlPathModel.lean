/-
Wenzl's representations with two rows and the path model.
-/
import Canon.Lemmas.JonesRep.PathModel
import Canon.Lemmas.Links.Hecke.WenzlMatrix

/-!
# Wenzl's representations with two rows and the path model

For `k = 2` a `(2, r)`-admissible standard tableau is a walk on the line graph with the vertices
`1, …, r - 1`: the walk is at the vertex `λ₁ - λ₂ + 1` when the shape has the rows `λ₁` and `λ₂`.
The matrices of Wenzl's representations are those of the path model, divided by `[2] = 2 cos (π/r)`.
-/

namespace Published.Hecke

open Real Young OrthogonalForm

variable {r : ℕ} {μ : YoungDiagram} {n : ℕ}

theorem rowLen_truncatedShape_zero (t : StandardTableau μ.cells n) (a : ℕ) :
    (truncatedShape t 0).rowLen a = 0 := by
  refine Nat.eq_zero_of_not_pos fun h => ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_truncatedShape] at h
  exact Nat.not_lt_zero _ h.2

/-- The walk of a `(2, r)`-admissible standard tableau. -/
theorem exists_walk (t : AdmissibleTableau 2 r μ n) :
    ∃ p : JonesRep.Path r n (μ.rowLen 0 - μ.rowLen 1 + 1), ∀ j ≤ n,
      p.vertex j = (truncatedShape t.1 j).rowLen 0 - (truncatedShape t.1 j).rowLen 1 + 1 := by
  have hb (j : Fin (n + 1)) :
      (truncatedShape t.1 j).rowLen 0 - (truncatedShape t.1 j).rowLen 1 + 1 < r := by
    have h := (t.2 j (Nat.lt_succ_iff.1 j.2)).2
    have := (truncatedShape t.1 j).rowLen_anti 0 1 zero_le_one
    simp only [Nat.reduceSub] at h
    omega
  refine ⟨⟨fun j => ⟨_, hb j⟩, ?_, ?_, fun j => Nat.succ_ne_zero _, fun j => ?_⟩, fun j hj => ?_⟩
  · simp [rowLen_truncatedShape_zero]
  · simp [truncatedShape_self]
  · have h0 := rowLen_truncatedShape_succ t.1 j
    have := t.2.fst_lt j
    have := (truncatedShape t.1 j).rowLen_anti 0 1 zero_le_one
    have := (truncatedShape t.1 (j + 1)).rowLen_anti 0 1 zero_le_one
    have h1 := h0 1
    have h0 := h0 0
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs at * <;> omega
  · exact dif_pos (Nat.lt_succ_of_le hj)

/-- The two row lengths of the shapes of a `(2, r)`-admissible standard tableau add up to the
number of cells. -/
theorem rowLen_add_rowLen (t : AdmissibleTableau 2 r μ n) {j : ℕ} (hj : j ≤ n) :
    (truncatedShape t.1 j).rowLen 0 + (truncatedShape t.1 j).rowLen 1 = j := by
  induction j with
  | zero => simp [rowLen_truncatedShape_zero]
  | succ j ih =>
    have h := rowLen_truncatedShape_succ t.1 ⟨j, hj⟩
    have := t.2.fst_lt ⟨j, hj⟩
    have h1 := h 1
    have h0 := h 0
    have := ih (Nat.le_of_succ_le hj)
    simp only at h0 h1
    split_ifs at * <;> omega

/-- Two `(2, r)`-admissible standard tableaux with the same vertex after `j` steps have the same
shape after `j` steps. -/
theorem truncatedShape_eq (s t : AdmissibleTableau 2 r μ n) {j : ℕ} (hj : j ≤ n)
    (h : (truncatedShape s.1 j).rowLen 0 - (truncatedShape s.1 j).rowLen 1 =
      (truncatedShape t.1 j).rowLen 0 - (truncatedShape t.1 j).rowLen 1) :
    truncatedShape s.1 j = truncatedShape t.1 j := by
  have hs := rowLen_add_rowLen s hj
  have ht := rowLen_add_rowLen t hj
  have hs' := (truncatedShape s.1 j).rowLen_anti 0 1 zero_le_one
  have ht' := (truncatedShape t.1 j).rowLen_anti 0 1 zero_le_one
  have h2 (u : AdmissibleTableau 2 r μ n) (a : ℕ) : (truncatedShape u.1 j).rowLen (a + 2) = 0 := by
    refine Nat.eq_zero_of_not_pos fun h => ?_
    rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen] at h
    have := (u.2 j hj).1
    omega
  refine YoungDiagram.ext (Finset.ext fun ⟨a, b⟩ => ?_)
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen]
  rcases a with _ | _ | a
  · omega
  · simp only [zero_add]
    omega
  · rw [h2, h2]

/-- Two standard tableaux with the same shapes away from the step `i + 1` are equal or differ by the
exchange of `i` and `i + 1`. -/
theorem eq_or_eq_exchange {s t : StandardTableau μ.cells n} {i : Fin (n - 1)}
    (h : ∀ j ≤ n, j ≠ i + 1 → truncatedShape s j = truncatedShape t j) :
    s = t ∨ s.1 = exchange i t.1 := by
  have key (c : μ.cells) (j : ℕ) (hj : j ≤ n) (hji : j ≠ i + 1) :
      (s.1 c : ℕ) < j ↔ (t.1 c : ℕ) < j := by
    have h' := mem_truncatedShape s j c
    rw [h j hj hji, mem_truncatedShape] at h'
    simpa using h'.symm
  have h' (c : μ.cells) : (s.1 c : ℕ) = t.1 c ∨ (s.1 c : ℕ) = i ∧ (t.1 c : ℕ) = i + 1 ∨
      (s.1 c : ℕ) = i + 1 ∧ (t.1 c : ℕ) = i := by
    have h1 := key c (s.1 c) (s.1 c).2.le
    have h2 := key c (t.1 c) (t.1 c).2.le
    have h3 := key c (s.1 c + 1) (s.1 c).2
    have h4 := key c (t.1 c + 1) (t.1 c).2
    omega
  by_cases hc : ∀ c, (s.1 c : ℕ) = t.1 c
  · exact Or.inl (Subtype.ext (Equiv.ext fun c => Fin.ext (hc c)))
  · obtain ⟨d, hd⟩ := not_forall.1 hc
    refine Or.inr (Equiv.ext fun c => Fin.ext ?_)
    have hs : (s.1 c : ℕ) = s.1 d → (t.1 c : ℕ) = t.1 d := fun h => by
      rw [s.1.injective (Fin.ext h)]
    have ht : (t.1 c : ℕ) = t.1 d → (s.1 c : ℕ) = s.1 d := fun h => by
      rw [t.1.injective (Fin.ext h)]
    have := h' c
    have := h' d
    rw [exchange_apply_val]
    split_ifs <;> omega

/-- The diagonal coefficient in terms of the weights of the path model. -/
theorem wenzlCoefficient_eq_weight (r : ℕ) {z : ℕ} (hz : z ≠ 0) :
    wenzlCoefficient r z =
        JonesRep.weight r (z + 1) / JonesRep.weight r z / (2 * cos (π / r)) ∧
      wenzlCoefficient r (-z) =
        JonesRep.weight r (z - 1) / JonesRep.weight r z / (2 * cos (π / r)) := by
  have h1 (x : ℝ) : π * x / r = x * π / r := by ring
  constructor
  · simp only [wenzlCoefficient, JonesRep.weight, h1]
    push_cast
    rw [div_div, mul_comm (sin _)]
  · have h2 : ((-z : ℤ) + 1 : ℝ) * π / r = -((z - 1 : ℕ) * π / r) := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hz)]
      push_cast
      ring
    have h3 : ((-z : ℤ) : ℝ) * π / r = -(z * π / r) := by
      push_cast
      ring
    simp only [wenzlCoefficient, JonesRep.weight, h1]
    rw [h2, h3, sin_neg, sin_neg, mul_neg, neg_div_neg_eq, div_div, mul_comm (sin _)]

/-- The difference of the contents of the cells with the numbers `i` and `i + 1` in terms of the
vertices of the walk. -/
theorem difference_of_walk (t : AdmissibleTableau 2 r μ n) (i : Fin (n - 1)) {v : ℕ → ℕ}
    (hv : ∀ j ≤ n, v j = (truncatedShape t.1 j).rowLen 0 - (truncatedShape t.1 j).rowLen 1 + 1) :
    v i ≠ v (i + 2) ∧ difference (fun x : μ.cells => content x) i t.1.1 = -1 ∨
      v i = v (i + 2) ∧ v (i + 1) = v i + 1 ∧
          difference (fun x : μ.cells => content x) i t.1.1 = v i ∨
        v i = v (i + 2) ∧ v (i + 1) = v i - 1 ∧
          difference (fun x : μ.cells => content x) i t.1.1 = -v i := by
  have h0 : i.val < n := by omega
  have h1 : i.val + 1 < n := by omega
  have ha := t.2.fst_lt ⟨i, h0⟩
  have hb := t.2.fst_lt ⟨i + 1, h1⟩
  have e0 := rowLen_truncatedShape_succ t.1 ⟨i, h0⟩
  have e1 := rowLen_truncatedShape_succ t.1 ⟨i + 1, h1⟩
  have l0 := (truncatedShape t.1 i).rowLen_anti 0 1 zero_le_one
  have l1 := (truncatedShape t.1 (i + 1)).rowLen_anti 0 1 zero_le_one
  have l2 := (truncatedShape t.1 (i + 1 + 1)).rowLen_anti 0 1 zero_le_one
  simp only [difference, content, snd_symm]
  rw [hv i h0.le, hv (i + 1) h0, hv (i + 2) h1]
  generalize (t.1.1.symm ⟨i, h0⟩).1.1 = a at *
  generalize (t.1.1.symm ⟨i + 1, h1⟩).1.1 = b at *
  simp only [e0, e1] at *
  generalize (truncatedShape t.1 i).rowLen = L at *
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  all_goals
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    all_goals
      simp at *
      omega

/-- For `k = 2` the matrices of Wenzl's representations are those of the path model, divided by
`2 cos (π/r)`. -/
theorem wenzlMatrix_two (hr : 2 < r) : ∃ e : AdmissibleTableau 2 r μ n →
      JonesRep.Path r n (μ.rowLen 0 - μ.rowLen 1 + 1), e.Injective ∧
    ∀ i s t, wenzlMatrix 2 r μ n i s t = JonesRep.tl r n _ i (e s) (e t) / (2 * cos (π / r)) := by
  choose e he using exists_walk (r := r) (μ := μ) (n := n)
  have hsame {s t : AdmissibleTableau 2 r μ n} {j : ℕ} (hj : j ≤ n)
      (h : (e s).vertex j = (e t).vertex j) : truncatedShape s.1 j = truncatedShape t.1 j :=
    truncatedShape_eq s t hj (by rw [he s j hj, he t j hj] at h; omega)
  refine ⟨e, fun s t h => Subtype.ext (eq_of_truncatedShape_eq fun j hj => hsame hj (by rw [h])),
    fun i s t => ?_⟩
  have h1 : wenzlCoefficient r (-1) = 0 := by simp [wenzlCoefficient]
  have h0 : i.val < n := by omega
  have h2 : i.val + 2 ≤ n := by omega
  have hne (u : AdmissibleTableau 2 r μ n) : (e u).vertex i ≠ 0 := by
    rw [he u i h0.le]
    exact Nat.succ_ne_zero _
  have hw (u : AdmissibleTableau 2 r μ n) {j : ℕ} (hj : j ≤ n) :
      0 < JonesRep.weight r ((e u).vertex j) := by
    rw [JonesRep.Path.vertex_eq _ (Nat.lt_succ_of_le hj)]
    exact JonesRep.weight_pos ((e u).val_ne_zero _) ((e u).val_lt _)
  have ht := difference_of_walk t i (he t)
  rw [wenzlMatrix_eq]
  simp only [OrthogonalForm.matrix, JonesRep.tl]
  by_cases hst : s = t
  · subst hst
    rw [if_pos rfl]
    rcases ht with ⟨hv, hd⟩ | ⟨hv, hv', hd⟩ | ⟨hv, hv', hd⟩
    · rw [hd, h1, if_neg fun h => hv h.2, zero_div]
    · rw [hd, if_pos ⟨fun _ _ => rfl, hv⟩, sqrt_mul_self (hw s (by omega)).le, hv']
      exact (wenzlCoefficient_eq_weight r (hne s)).1
    · rw [hd, if_pos ⟨fun _ _ => rfl, hv⟩, sqrt_mul_self (hw s (by omega)).le, hv']
      exact (wenzlCoefficient_eq_weight r (hne s)).2
  · rw [if_neg hst]
    by_cases hex : s.1.1 = exchange i t.1.1
    · have hs := difference_of_walk s i (he s)
      have hv (j : ℕ) (hj : j ≤ n) (hji : j ≠ i + 1) : (e s).vertex j = (e t).vertex j := by
        rw [he s j hj, he t j hj, truncatedShape_of_exchange hex hji]
      have hd : difference (fun x : μ.cells => content x) i s.1.1 =
          -difference (fun x : μ.cells => content x) i t.1.1 := by
        rw [hex, difference_exchange]
      have hα := wenzlCoefficient_add_neg hr (not_dvd_difference hr i t)
      have hi := hne t
      have hc := cos_pi_div_pos hr
      rw [hd, hv i h0.le (by omega), hv (i + 2) h2 (by omega)] at hs
      have hcond : (∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → (e s).1 j = (e t).1 j) ∧
          (e t).vertex i = (e t).vertex (i + 2) := by
        refine ⟨fun j hj => Fin.ext ?_, by omega⟩
        have := hv j (Nat.lt_succ_iff.1 j.2) hj
        rwa [JonesRep.Path.vertex_eq _ j.2, JonesRep.Path.vertex_eq _ j.2] at this
      rw [if_pos hex, if_pos hcond, ← hα, add_sub_cancel_left]
      have hz := wenzlCoefficient_eq_weight r hi
      have key (x y : ℝ) : √(x / JonesRep.weight r ((e t).vertex i) / (2 * cos (π / r)) *
          (y / JonesRep.weight r ((e t).vertex i) / (2 * cos (π / r)))) =
            √(x * y) / JonesRep.weight r ((e t).vertex i) / (2 * cos (π / r)) := by
        have := hw t h0.le
        rw [div_div, div_div, div_div, div_mul_div_comm, sqrt_div' _ (by positivity),
          sqrt_mul_self (by positivity)]
      rcases (by omega : difference (fun x : μ.cells => content x) i t.1.1 = (e t).vertex i ∧
          (e t).vertex (i + 1) = (e t).vertex i + 1 ∧ (e s).vertex (i + 1) = (e t).vertex i - 1 ∨
        difference (fun x : μ.cells => content x) i t.1.1 = -(e t).vertex i ∧
          (e t).vertex (i + 1) = (e t).vertex i - 1 ∧
            (e s).vertex (i + 1) = (e t).vertex i + 1) with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
      · rw [h3, h4, h5, hz.1, hz.2, key, mul_comm (JonesRep.weight r _)]
      · rw [h3, h4, h5, neg_neg, hz.1, hz.2, key, mul_comm (JonesRep.weight r _)]
    · rw [if_neg hex, if_neg, zero_div]
      rintro ⟨h, -⟩
      have h' (j : ℕ) (hj : j ≤ n) (hji : j ≠ i + 1) := hsame (s := s) (t := t) hj (by
        have := h ⟨j, Nat.lt_succ_of_le hj⟩ hji
        rw [JonesRep.Path.vertex_eq _ (Nat.lt_succ_of_le hj),
          JonesRep.Path.vertex_eq _ (Nat.lt_succ_of_le hj), this])
      exact (eq_or_eq_exchange h').elim (fun h => hst (Subtype.ext h)) hex

end Published.Hecke

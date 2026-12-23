/-
Polygon codes of the closures of words.
-/
import Canon.Knot.PolygonCode
import Canon.Lemmas.LinkHomotopy.Decide.Standard
import Canon.Lemmas.LinkHomotopy.Decide.TriangleStrands
import Canon.Lemmas.LinkHomotopy.Decide.WordConfig
import Canon.Lemmas.LinkHomotopy.Markov.Classes
import Mathlib.Computability.Primrec.List

/-!
# Polygon codes of the closures of words

Over the rational points the configuration of a word has rational vertices, so its closure in the
triangular torus is a link of rational polygons, computed from the word by a primitive recursive
function.

## Main definitions and results

* `LinkHomotopy.stdFine`, `LinkHomotopy.closureCode`.
* `LinkHomotopy.linkHomotopic_closureCode`: the code is the closure of the value of the word.
* `LinkHomotopy.primrec_closureCode`: the code is computable.
-/

open Function AffineMap Encodable
open DiscStringLink (centres HomotopyClass)
open Knot.PolygonCode (point vertex components)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ}

/-- The fineness of the squares over the first `n` rational points. -/
def stdFine (n : ℕ) : ℕ := 10 * (n ^ 2 + 1)

/-- The fineness separates the rational points. -/
theorem isFine_stdPoints (n : ℕ) : IsFine (stdPoints n) (stdFine n) := by
  refine ⟨Nat.le_mul_of_pos_right _ (by positivity), fun j k l hlk => ?_⟩
  have h := le_norm_ratPoint_sub (fun e => hlk (Fin.ext e)) l.2 k.2
  rw [centres_stdPoints, centres_stdPoints, centres_stdPoints]
  have h1 : ‖ratPoint (k : ℕ) - ratPoint (j : ℕ)‖ ≤ 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_ratPoint, norm_ratPoint]
    norm_num
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _))
    (lt_of_lt_of_le ?_ h)
  rw [inv_eq_one_div, stdFine, Nat.cast_mul, Nat.cast_add, Nat.cast_pow]
  push_cast
  exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith [sq_nonneg (n : ℝ)])

/-! ### Rational vertices -/

/-- A rational point of the plane: two differences of natural numbers over one denominator. -/
abbrev Datum : Type := (ℕ × ℕ) × (ℕ × ℕ) × ℕ

/-- The point of a datum. -/
def datumPoint (v : Datum) : ℂ :=
  ⟨((v.1.1 : ℝ) - v.1.2) / v.2.2, ((v.2.1.1 : ℝ) - v.2.1.2) / v.2.2⟩

/-- The denominator of a rational point of the circle. -/
def centreDen (j : ℕ) : ℕ := 2 * (1 + j * j)

/-- The datum of a rational point of the circle. -/
def centreDatum (j : ℕ) : Datum := ((1, j * j), (2 * j, 0), centreDen j)

/-- The displacement between two rational points of the circle over the product of their
denominators, turned by `m - 1` right angles. -/
def turnDatum (j k m : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  if m = 1 ∨ m = 5 then
    ((centreDen k + k * k * centreDen j, j * j * centreDen k + centreDen j),
      (2 * j * centreDen k, 2 * k * centreDen j))
  else if m = 2 then
    ((2 * k * centreDen j, 2 * j * centreDen k),
      (centreDen k + k * k * centreDen j, j * j * centreDen k + centreDen j))
  else if m = 3 then
    ((j * j * centreDen k + centreDen j, centreDen k + k * k * centreDen j),
      (2 * k * centreDen j, 2 * j * centreDen k))
  else
    ((2 * j * centreDen k, 2 * k * centreDen j),
      (j * j * centreDen k + centreDen j, centreDen k + k * k * centreDen j))

/-- The datum of a vertex of a square. -/
def squareDatum (Q j k m : ℕ) : Datum :=
  if m = 0 ∨ 6 ≤ m then centreDatum j
  else
    ((Q * centreDen j + (turnDatum j k m).1.1, Q * centreDen j * (k * k) + (turnDatum j k m).1.2),
      (Q * centreDen j * (2 * k) + (turnDatum j k m).2.1, (turnDatum j k m).2.2),
      Q * centreDen j * centreDen k)

/-- The datum of a vertex of a letter. -/
def letterDatum (Q i : ℕ) (l : Letter) (m : ℕ) : Datum :=
  if i = l.1 then squareDatum Q l.1 l.2.1 (if l.2.2 then 6 - m else m) else centreDatum i

/-- The vertices of a strand of a word. -/
def strandData (Q i : ℕ) (w : List Letter) : List Datum :=
  (w.flatMap fun l => (List.range 6).map (letterDatum Q i l)) ++ [centreDatum i, centreDatum i]

/-- The code of a difference over a denominator. -/
def coordCode (a b d : ℕ) : ℤ × ℕ := ((a : ℤ) - b, d - 1)

/-- The code of the point over a datum at the seam of the triangle. -/
def axisVertex (v : Datum) : (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) :=
  (coordCode (4 * v.2.2 + v.1.1) v.1.2 v.2.2, (0, 0), coordCode v.2.1.1 v.2.1.2 v.2.2)

/-- The code of the point over a datum at the level `k` of `H` on the vertical side. -/
def bandVertex (H k : ℕ) (v : Datum) : (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) :=
  (coordCode v.1.2 (4 * v.2.2 + v.1.1) v.2.2,
    coordCode ((4 * v.2.2 + v.1.1) * (2 * H) + v.1.2 * (4 * k))
      ((4 * v.2.2 + v.1.1) * (4 * k) + v.1.2 * (2 * H)) (v.2.2 * H),
    coordCode v.2.1.1 v.2.1.2 v.2.2)

/-- The closed polygon of a strand of a word. -/
def strandCode (Q : ℕ) (w : List Letter) (i : ℕ) : Knot.RationalVertexList :=
  axisVertex (centreDatum i) :: (List.range (6 * w.length + 2)).map fun k =>
    bandVertex (6 * w.length + 1) k ((strandData Q i w).getD k (centreDatum i))

/-- The codes of the closure of a word over the first `n` rational points. -/
def closureCode (n : ℕ) (w : List Letter) : List Knot.RationalVertexList :=
  (List.range n).map (strandCode (stdFine n) w)

/-- The closure code has one member for each point. -/
theorem length_closureCode (n : ℕ) (w : List Letter) : (closureCode n w).length = n := by
  simp [closureCode]

/-! ### The geometry of the codes -/

/-- The datum of a rational point. -/
theorem datumPoint_centreDatum (j : ℕ) : datumPoint (centreDatum j) = ratPoint j := by
  refine Complex.ext ?_ ?_ <;>
    simp only [datumPoint, centreDatum, centreDen, ratPoint] <;> push_cast <;> field_simp <;>
    ring

/-- The datum of a vertex of a square. -/
theorem datumPoint_squareDatum {Q : ℕ} (hQ : Q ≠ 0) (j k : Fin n) (m : ℕ) :
    datumPoint (squareDatum Q j k m) = squareVerts (stdPoints n) Q j k m := by
  rw [squareDatum, squareVerts, centres_stdPoints, centres_stdPoints]
  by_cases hm : m = 0 ∨ 6 ≤ m
  · rw [if_pos hm, if_pos hm, datumPoint_centreDatum]
  rw [if_neg hm, if_neg hm]
  obtain ⟨h1, h5⟩ : 1 ≤ m ∧ m ≤ 5 := by omega
  interval_cases m <;> refine Complex.ext ?_ ?_ <;>
    simp [datumPoint, turnDatum, centreDen, ratPoint, pow_succ, pow_zero] <;> field_simp <;>
    ring

/-- The denominators are positive. -/
theorem centreDatum_den_pos (j : ℕ) : 0 < (centreDatum j).2.2 := by
  simp [centreDatum, centreDen]

/-- The data of a word have positive denominators. -/
theorem strandData_den_pos {Q : ℕ} (hQ : Q ≠ 0) (i : ℕ) (w : List Letter) :
    ∀ v ∈ strandData Q i w, 0 < v.2.2 := by
  intro v hv
  simp only [strandData, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false, or_self] at hv
  rcases hv with ⟨l, -, m, -, rfl⟩ | rfl
  · simp only [letterDatum, squareDatum]
    split_ifs <;> first | exact centreDatum_den_pos _ | (simp [centreDen]; omega)
  · exact centreDatum_den_pos i

/-- The data of a letter. -/
theorem datumPoint_letterDatum {Q : ℕ} (hQ : Q ≠ 0) (i : Fin n) {l : Letter}
    (hl : l.2.1 < l.1 ∧ l.1 < n) (m : ℕ) :
    datumPoint (letterDatum Q i l m) = letterVerts (stdPoints n) Q l i m := by
  rw [letterDatum, letterVerts, dif_pos ⟨hl.2, hl.1.trans hl.2⟩]
  split_ifs
  · exact datumPoint_squareDatum hQ ⟨l.1, hl.2⟩ ⟨l.2.1, hl.1.trans hl.2⟩ _
  · exact datumPoint_squareDatum hQ ⟨l.1, hl.2⟩ ⟨l.2.1, hl.1.trans hl.2⟩ _
  · rw [datumPoint_centreDatum, centres_stdPoints]

/-- A letter starts and ends at the points. -/
theorem letterVerts_ends (p : Fin n ↪ DiscStringLink.openDisc) (Q : ℕ) (l : Letter) (i : Fin n) :
    letterVerts p Q l i 0 = centres p i ∧ letterVerts p Q l i 6 = centres p i := by
  constructor <;> rw [letterVerts] <;> split_ifs with h1 h2 <;>
    simp_all [squareVerts, Fin.ext_iff]

/-- A word starts at the points. -/
theorem wordVerts_zero (p : Fin n ↪ DiscStringLink.openDisc) (Q : ℕ) :
    ∀ (w : List Letter) (i : Fin n), wordVerts p Q w i 0 = centres p i
  | [], _ => rfl
  | l :: _, i => by rw [wordVerts, glueVerts, if_pos (Nat.zero_le 6), (letterVerts_ends p Q l i).1]

/-- The number of levels of a word. -/
theorem wordLength_eq : ∀ w : List Letter, wordLength w = 6 * w.length + 1
  | [] => rfl
  | _ :: w => by rw [wordLength, wordLength_eq w, List.length_cons]; omega

/-- The data of a word are the vertices of its configuration. -/
theorem datumPoint_strandData {Q : ℕ} (hQ : Q ≠ 0) (i : Fin n) (d : Datum) :
    ∀ (w : List Letter), ValidWord n w → ∀ k ≤ wordLength w,
      datumPoint ((strandData Q i w).getD k d) = wordVerts (stdPoints n) Q w i k
  | [], _, k, hk => by
    show _ = centres (stdPoints n) i
    rw [centres_stdPoints, ← datumPoint_centreDatum]
    have : k = 0 ∨ k = 1 := by have : wordLength [] = 1 := rfl; omega
    rcases this with rfl | rfl <;> rfl
  | l :: w, hw, k, hk => by
    have hl := hw l (List.mem_cons_self ..)
    have ih := datumPoint_strandData hQ i d w fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have e : strandData Q i (l :: w) =
        (List.range 6).map (letterDatum Q i l) ++ strandData Q i w := by
      simp [strandData, List.flatMap_cons, List.append_assoc]
    rw [e, wordVerts, glueVerts]
    have hlen : ((List.range 6).map (letterDatum Q i l)).length = 6 := by simp
    rcases lt_or_ge k 6 with h | h
    · rw [if_pos h.le, List.getD_append _ _ _ _ (by rw [hlen]; exact h),
        List.getD_eq_getElem _ _ (by rw [hlen]; exact h), List.getElem_map, List.getElem_range,
        datumPoint_letterDatum hQ i hl]
    · have hkl : k - 6 ≤ wordLength w := by rw [wordLength] at hk; omega
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; exact h), hlen, ih _ hkl]
      rcases h.lt_or_eq with h6 | rfl
      · rw [if_neg (by omega)]
      · rw [if_pos le_rfl, (letterVerts_ends _ _ _ _).2, Nat.sub_self, wordVerts_zero]

/-- On each edge of the configuration of a word all strands but one rest. -/
theorem wordVerts_rest (p : Fin n ↪ DiscStringLink.openDisc) (Q : ℕ) :
    ∀ (w : List Letter) (k : ℕ) (i i' : Fin n), i ≠ i' →
      wordVerts p Q w i (k + 1) = wordVerts p Q w i k ∨
        wordVerts p Q w i' (k + 1) = wordVerts p Q w i' k
  | [], _, _, _, _ => Or.inl rfl
  | l :: w, k, i, i', hii => by
    have ih := wordVerts_rest p Q w
    have hval : ∀ (j : Fin n) (m : ℕ), wordVerts p Q (l :: w) j m =
        if m < 6 then letterVerts p Q l j m else wordVerts p Q w j (m - 6) := fun j m => by
      rw [wordVerts, glueVerts]
      rcases lt_trichotomy m 6 with h | rfl | h
      · rw [if_pos h.le, if_pos h]
      · rw [if_pos le_rfl, if_neg (lt_irrefl 6), Nat.sub_self, wordVerts_zero,
          (letterVerts_ends p Q l j).2]
      · rw [if_neg (by omega), if_neg (by omega)]
    rcases lt_or_ge k 6 with hk | hk
    · have hrest : ∀ j : Fin n, (j : ℕ) ≠ l.1 →
          wordVerts p Q (l :: w) j (k + 1) = wordVerts p Q (l :: w) j k := fun j hj => by
        have hL : ∀ m, letterVerts p Q l j m = centres p j := fun m => by
          simp [letterVerts, hj]
        rw [hval, hval, if_pos hk]
        split_ifs with h
        · rw [hL, hL]
        · rw [show k + 1 - 6 = 0 by omega, wordVerts_zero, hL]
      by_cases hi : (i : ℕ) = l.1
      · exact Or.inr (hrest i' fun e => hii (Fin.ext (hi.trans e.symm)))
      · exact Or.inl (hrest i hi)
    · rw [hval, hval, hval, hval, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), Nat.sub_add_comm hk]
      exact ih _ i i' hii

/-- The parameters of the levels: the seam, the vertical side, the seam. -/
def levelParam (H k : ℕ) : ℝ :=
  if k = 0 then 3 else if k ≤ H + 1 then 2 - 4 * ((k : ℝ) - 1) / H else -3

/-- The parameters of the levels decrease along the triangle. -/
theorem isLevels_levelParam {H : ℕ} (hH : H ≠ 0) : IsLevels (H + 2) (levelParam H) := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast Nat.pos_of_ne_zero hH
  have hmid : ∀ k, 1 ≤ k → k ≤ H + 1 → levelParam H k = 2 - 4 * ((k : ℝ) - 1) / H ∧
      |levelParam H k| ≤ 2 := fun k h1 h2 => by
    have e : levelParam H k = 2 - 4 * ((k : ℝ) - 1) / H := by
      rw [levelParam, if_neg (by omega), if_pos h2]
    have a1 : (1 : ℝ) ≤ k := by exact_mod_cast h1
    have a2 : (k : ℝ) ≤ H + 1 := by exact_mod_cast h2
    have b1 : 0 ≤ 4 * ((k : ℝ) - 1) / H := div_nonneg (by linarith) hH'.le
    have b2 : 4 * ((k : ℝ) - 1) / H ≤ 4 := (div_le_iff₀ hH').2 (by linarith)
    exact ⟨e, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hfirst : levelParam H 0 = 3 := if_pos rfl
  have hlast : levelParam H (H + 2) = -3 := by
    rw [levelParam, if_neg (by omega), if_neg (by omega)]
  refine ⟨hfirst, hlast, fun j k hjk hk => ?_, fun j hj => ?_⟩
  · rcases hk.lt_or_eq with hk | rfl
    · obtain ⟨ek, bk⟩ := hmid k (by omega) (by omega)
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [hfirst]; linarith [(abs_le.1 bk).2]
      · rw [ek, (hmid j hj (by omega)).1]
        have : (j : ℝ) < k := by exact_mod_cast hjk
        gcongr
    · rw [hlast]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [hfirst]; norm_num
      · linarith [(abs_le.1 (hmid j hj (by omega)).2).1]
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have e : levelParam H 1 = 2 := by rw [(hmid 1 le_rfl (by omega)).1]; simp
      exact Or.inl ⟨by norm_num [hfirst], e.ge, hfirst.le, by norm_num [e]⟩
    · rcases (Nat.le_of_lt_succ hj).lt_or_eq with h | rfl
      · exact Or.inr (Or.inl ⟨(hmid j hj0 (by omega)).2, (hmid _ (by omega) (by omega)).2⟩)
      · have e : levelParam H (H + 1) = -2 := by
          rw [(hmid _ (by omega) le_rfl).1]; push_cast; field_simp; ring
        exact Or.inr (Or.inr ⟨e.le, by rw [hlast]; norm_num, by norm_num [e], hlast.ge⟩)

/-- The value of a code of a difference. -/
theorem coordCode_value {a b d : ℕ} (hd : 0 < d) :
    ((coordCode a b d).1 : ℝ) / ((coordCode a b d).2 + 1) = ((a : ℝ) - b) / d := by
  have : ((d - 1 : ℕ) : ℝ) + 1 = d := by exact_mod_cast Nat.sub_add_cancel hd
  simp [coordCode, this]

/-- The code at the seam names the point of the triangular torus. -/
theorem point_axisVertex {v : Datum} (hv : 0 < v.2.2) :
    point (axisVertex v) = sidePoint (datumPoint v) 3 := by
  have : (v.2.2 : ℝ) ≠ 0 := by positivity
  simp only [point, axisVertex, coordCode_value hv, sidePoint, sideX, sideY, datumPoint]
  push_cast
  norm_num
  field_simp
  ring

/-- The code on the vertical side names the point of the triangular torus. -/
theorem point_bandVertex {v : Datum} (hv : 0 < v.2.2) {H k : ℕ} (hH : H ≠ 0) (hk : k ≤ H) :
    point (bandVertex H k v) = sidePoint (datumPoint v) (2 - 4 * (k : ℝ) / H) := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast Nat.pos_of_ne_zero hH
  have hk' : (k : ℝ) ≤ H := by exact_mod_cast hk
  have h0 : 0 ≤ 4 * (k : ℝ) / H := by positivity
  have h4 : 4 * (k : ℝ) / H ≤ 4 := (div_le_iff₀ hH').2 (by linarith)
  have hX : sideX (2 - 4 * (k : ℝ) / H) = 1 := by unfold sideX; grind
  have hY : sideY (2 - 4 * (k : ℝ) / H) = 2 - 4 * (k : ℝ) / H := by unfold sideY; grind
  have : (v.2.2 : ℝ) ≠ 0 := by positivity
  simp only [point, bandVertex, coordCode_value hv,
    coordCode_value (Nat.mul_pos hv (Nat.pos_of_ne_zero hH)), sidePoint, hX, hY, datumPoint]
  push_cast
  simp only [Prod.mk.injEq, and_true]
  constructor <;> field_simp <;> ring

/-- The curve of a code is the closed polygon through its vertices. -/
theorem curve_eq_closedPoly (c : Knot.RationalVertexList) :
    Knot.PolygonCode.curve c = closedPoly c.length (vertex c) := by
  funext θ
  simp [Knot.PolygonCode.curve, closedPoly, vertex]

/-- **The codes close the value of the word.**  The link of the codes is the closure of a string
link whose class is the value of the word. -/
theorem linkHomotopic_closureCode {n : ℕ} {w : List Letter} (hw : ValidWord (n + 1) w) :
    ∃ γ : DiscStringLink (stdPoints (n + 1)),
      classEquiv _ (.mk γ) = wordValue (gen (stdPoints (n + 1))) w ∧
      Knot.LinkHomotopic
        (fun i t => spaceToSphere (components (n + 1) (closureCode (n + 1) w) i t)) γ.closure := by
  set p := stdPoints (n + 1)
  set Q := stdFine (n + 1)
  set H := wordLength w with hH
  have hp := onCircle_stdPoints (n + 1)
  have hQ := isFine_stdPoints (n + 1)
  have hQ0 : Q ≠ 0 := by have := hQ.1; omega
  obtain ⟨h0, c0⟩ := isPlanar_wordVerts hp hQ [] (by simp [ValidWord])
  obtain ⟨hv, cv⟩ := isPlanar_wordVerts hp hQ w hw
  have hH0 : H ≠ 0 := (wordLength_pos w).ne'
  obtain ⟨h1, c1⟩ := isPlanar_glue hv h0 hH0 Nat.one_ne_zero
  obtain ⟨h2, c2⟩ := isPlanar_glue h0 h1 Nat.one_ne_zero (by omega)
  set e := glueVerts 1 (wordVerts p Q []) (glueVerts H (wordVerts p Q w) (wordVerts p Q []))
  have hM : 1 + (H + 1) = H + 2 := by omega
  have he : ∀ i k, e i k =
      if k = 0 then centres p i else if k ≤ H + 1 then wordVerts p Q w i (k - 1)
      else centres p i := fun i k => by
    simp only [e, glueVerts, wordVerts]
    split_ifs with a b c d f <;> try omega
    · rfl
    · rw [show k - 1 = 0 by omega, wordVerts_zero]
    · rfl
    · rfl
  have hrest : ∀ k < 1 + (H + 1), ∀ i i', i ≠ i' → e i (k + 1) = e i k ∨ e i' (k + 1) = e i' k := by
    intro k hk i i' hii
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · left
      rw [he, he, if_neg (by omega), if_pos (by omega), if_pos rfl]
      exact wordVerts_zero p Q w i
    rcases (show k ≤ H + 1 by omega).lt_or_eq with hk1 | rfl
    · simp only [he, if_neg (show ¬ k = 0 by omega), if_neg (show ¬ k + 1 = 0 by omega),
        if_pos (show k ≤ H + 1 by omega), if_pos (show k + 1 ≤ H + 1 by omega)]
      rw [show k + 1 - 1 = k - 1 + 1 by omega]
      exact wordVerts_rest p Q w (k - 1) i i' hii
    · left
      rw [he, he, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos le_rfl,
        Nat.add_sub_cancel]
      exact (hv.right i).symm
  have hS : IsLevels (1 + (H + 1)) (levelParam H) := hM.symm ▸ isLevels_levelParam hH0
  obtain ⟨c, hc, hcl⟩ := exists_triangleClosure_eq_closedPoly hS h2 hrest
  obtain ⟨x, hx⟩ := (classEquiv p).surjective (planarClass h2)
  obtain ⟨γ, rfl⟩ := x.exists_mk_eq
  refine ⟨γ, ?_, ?_⟩
  · rw [hx, c2, c1, c0, cv]
    simp [wordValue, p]
  have hγ : (Config.ofDisc γ).Homotopic (planarConfig h2) := by
    rw [classEquiv_mk] at hx
    exact ConfigClass.mk_eq_mk_iff.1 hx
  have hcode : (fun i t => spaceToSphere (components (n + 1) (closureCode (n + 1) w) i t)) =
      fun i t => spaceToSphere (c.triangleClosure i t) := by
    funext i t
    have hi : (closureCode (n + 1) w).getD i [] = strandCode Q w i := by
      rw [List.getD_eq_getElem _ _ (by rw [length_closureCode]; exact i.2)]
      simp [closureCode, Q]
    have hlen : (strandCode Q w i).length = 1 + (H + 1) := by
      simp [strandCode, hH, wordLength_eq]; omega
    rw [hcl, components, hi, curve_eq_closedPoly, hlen]
    refine congrArg spaceToSphere (closedPoly_congr _ (by omega) (fun k hk => ?_) t)
    show _ = sidePoint (e i k) _
    rw [vertex, hlen, Nat.mod_eq_of_lt hk, he]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [if_pos rfl, strandCode, List.getD_cons_zero, point_axisVertex (centreDatum_den_pos _),
        datumPoint_centreDatum, centres_stdPoints, levelParam, if_pos rfl]
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hlt : k < 6 * w.length + 2 := by rw [hH, wordLength_eq] at hk; omega
      rw [if_neg (by omega), if_pos (by omega), strandCode, List.getD_cons_succ,
        List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_range]
      have hkH : k ≤ H := by omega
      have hd : 0 < ((strandData Q i w).getD k (centreDatum i)).2.2 := by
        rcases lt_or_ge k (strandData Q i w).length with h | h
        · rw [List.getD_eq_getElem _ _ h]
          exact strandData_den_pos hQ0 i w _ (List.getElem_mem h)
        · rw [List.getD_eq_default _ _ h]
          exact centreDatum_den_pos i
      rw [← wordLength_eq, point_bandVertex hd hH0 hkH, datumPoint_strandData hQ0 i _ w hw k hkH,
        levelParam, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]
      push_cast
      rw [add_sub_cancel_right]
  rw [hcode, ← Config.closure_ofDisc]
  exact (Config.linkHomotopic_closure_triangleClosure c).symm.trans
    (Config.linkHomotopic_closure (hc.trans hγ.symm))

/-! ### Computability -/

/-- The difference of two natural numbers is primitive recursive. -/
theorem primrec_natCast_sub : Primrec₂ fun a b : ℕ => (a : ℤ) - b := by
  have hpos : ∀ m : ℕ, encode (Int.ofNat m) = 2 * m := fun m => by
    change Equiv.natSumNatEquivNat (Sum.inl m) = 2 * m
    rw [Equiv.natSumNatEquivNat_apply]
    rfl
  have hneg : ∀ m : ℕ, encode (Int.negSucc m) = 2 * m + 1 := fun m => by
    change Equiv.natSumNatEquivNat (Sum.inr m) = 2 * m + 1
    rw [Equiv.natSumNatEquivNat_apply]
    rfl
  have h : Primrec₂ fun a b : ℕ => if b ≤ a then 2 * (a - b) else 2 * (b - a - 1) + 1 :=
    Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1))))
  refine Primrec₂.encode_iff.1 (h.of_eq fun a b => ?_)
  split_ifs with hab
  · rw [show (a : ℤ) - b = Int.ofNat (a - b) by rw [Int.ofNat_eq_natCast]; omega, hpos]
  · rw [show (a : ℤ) - b = Int.negSucc (b - a - 1) by rw [Int.negSucc_eq]; omega, hneg]

/-- The code of a difference is primitive recursive. -/
theorem primrec_coordCode {α : Type*} [Primcodable α] {a b d : α → ℕ} (ha : Primrec a)
    (hb : Primrec b) (hd : Primrec d) : Primrec fun x => coordCode (a x) (b x) (d x) :=
  (primrec_natCast_sub.comp ha hb).pair (Primrec.nat_sub.comp hd (Primrec.const 1))

/-- The data of points of the circle are primitive recursive. -/
theorem primrec_centreDen : Primrec centreDen :=
  Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp Primrec.id Primrec.id))

/-- The datum of a point of the circle is primitive recursive. -/
theorem primrec_centreDatum : Primrec centreDatum :=
  ((Primrec.const 1).pair (Primrec.nat_mul.comp Primrec.id Primrec.id)).pair
    (((Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).pair (Primrec.const 0)).pair
      primrec_centreDen)

/-- The datum of a vertex of a square is primitive recursive. -/
theorem primrec_squareDatum {α : Type*} [Primcodable α] {q j k m : α → ℕ} (hq : Primrec q)
    (hj : Primrec j) (hk : Primrec k) (hm : Primrec m) :
    Primrec fun x => squareDatum (q x) (j x) (k x) (m x) := by
  have Dj := primrec_centreDen.comp hj
  have Dk := primrec_centreDen.comp hk
  have a1 := Primrec.nat_add.comp Dk (Primrec.nat_mul.comp (Primrec.nat_mul.comp hk hk) Dj)
  have a2 := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hj hj) Dk) Dj
  have b1 := Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hj) Dk
  have b2 := Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hk) Dj
  have heq : ∀ c : ℕ, PrimrecPred fun x => m x = c := fun c => Primrec.eq.comp hm (Primrec.const c)
  have hT : Primrec fun x => turnDatum (j x) (k x) (m x) :=
    Primrec.ite ((heq 1).or (heq 5)) ((a1.pair a2).pair (b1.pair b2))
      (Primrec.ite (heq 2) ((b2.pair b1).pair (a1.pair a2))
        (Primrec.ite (heq 3) ((a2.pair a1).pair (b2.pair b1))
          ((b1.pair b2).pair (a2.pair a1))))
  have QD := Primrec.nat_mul.comp hq Dj
  exact Primrec.ite ((heq 0).or (Primrec.nat_le.comp (Primrec.const 6) hm))
    (primrec_centreDatum.comp hj)
    (((Primrec.nat_add.comp QD (Primrec.fst.comp (Primrec.fst.comp hT))).pair
        (Primrec.nat_add.comp (Primrec.nat_mul.comp QD (Primrec.nat_mul.comp hk hk))
          (Primrec.snd.comp (Primrec.fst.comp hT)))).pair
      (((Primrec.nat_add.comp (Primrec.nat_mul.comp QD (Primrec.nat_mul.comp (Primrec.const 2) hk))
          (Primrec.fst.comp (Primrec.snd.comp hT))).pair
        (Primrec.snd.comp (Primrec.snd.comp hT))).pair (Primrec.nat_mul.comp QD Dk)))

/-- The datum of a vertex of a letter is primitive recursive. -/
theorem primrec_letterDatum {α : Type*} [Primcodable α] {q i m : α → ℕ} {l : α → Letter}
    (hq : Primrec q) (hi : Primrec i) (hl : Primrec l) (hm : Primrec m) :
    Primrec fun x => letterDatum (q x) (i x) (l x) (m x) := by
  have hm' : Primrec fun x => if (l x).2.2 then 6 - m x else m x :=
    (Primrec.cond (Primrec.snd.comp (Primrec.snd.comp hl))
      (Primrec.nat_sub.comp (Primrec.const 6) hm) hm).of_eq fun x => by
        cases (l x).2.2 <;> rfl
  exact Primrec.ite (Primrec.eq.comp hi (Primrec.fst.comp hl))
    (primrec_squareDatum hq (Primrec.fst.comp hl) (Primrec.fst.comp (Primrec.snd.comp hl)) hm')
    (primrec_centreDatum.comp hi)

/-- The codes on the vertical side are primitive recursive. -/
theorem primrec_bandVertex {α : Type*} [Primcodable α] {H k : α → ℕ} {v : α → Datum}
    (hH : Primrec H) (hk : Primrec k) (hv : Primrec v) :
    Primrec fun x => bandVertex (H x) (k x) (v x) := by
  have x1 := Primrec.fst.comp (Primrec.fst.comp hv)
  have x2 := Primrec.snd.comp (Primrec.fst.comp hv)
  have d := Primrec.snd.comp (Primrec.snd.comp hv)
  have y1 := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp hv))
  have y2 := Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp hv))
  have R := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) d) x1
  have H2 := Primrec.nat_mul.comp (Primrec.const 2) hH
  have k4 := Primrec.nat_mul.comp (Primrec.const 4) hk
  exact (primrec_coordCode x2 R d).pair
    ((primrec_coordCode (Primrec.nat_add.comp (Primrec.nat_mul.comp R H2) (Primrec.nat_mul.comp x2 k4))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp R k4) (Primrec.nat_mul.comp x2 H2))
      (Primrec.nat_mul.comp d hH)).pair (primrec_coordCode y1 y2 d))

/-- **The codes of closures are primitive recursive.** -/
theorem primrec_closureCode : Primrec₂ closureCode := by
  have hf : Primrec stdFine :=
    (Primrec.nat_mul.comp (Primrec.const 10) (Primrec.nat_add.comp
      (Primrec.nat_mul.comp Primrec.id Primrec.id) (Primrec.const 1))).of_eq fun m => by
        simp [stdFine, sq]
  have hdata : Primrec fun x : (ℕ × List Letter) × ℕ => strandData (stdFine x.1.1) x.2 x.1.2 := by
    have hc := primrec_centreDatum.comp (Primrec.snd (α := ℕ × List Letter) (β := ℕ))
    refine Primrec.list_append.comp (Primrec.list_flatMap (Primrec.snd.comp Primrec.fst) ?_)
      (Primrec.list_cons.comp hc (Primrec.list_cons.comp hc (Primrec.const [])))
    refine Primrec.list_map (Primrec.const (List.range 6)) ?_
    exact (primrec_letterDatum
      (hf.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
      Primrec.snd).to₂
  have haxis : Primrec fun x : (ℕ × List Letter) × ℕ => axisVertex (centreDatum x.2) := by
    have hv := primrec_centreDatum.comp (Primrec.snd (α := ℕ × List Letter) (β := ℕ))
    have d := Primrec.snd.comp (Primrec.snd.comp hv)
    exact (primrec_coordCode
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) d)
        (Primrec.fst.comp (Primrec.fst.comp hv)))
      (Primrec.snd.comp (Primrec.fst.comp hv)) d).pair
        ((Primrec.const ((0 : ℤ), (0 : ℕ))).pair (primrec_coordCode
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp hv)))
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp hv))) d))
  have hlen : Primrec fun x : (ℕ × List Letter) × ℕ => 6 * x.1.2.length :=
    Primrec.nat_mul.comp (Primrec.const 6)
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
  have hstrand : Primrec₂ fun (x : ℕ × List Letter) (i : ℕ) => strandCode (stdFine x.1) x.2 i := by
    have hband : Primrec₂ fun (x : (ℕ × List Letter) × ℕ) (k : ℕ) =>
        bandVertex (6 * x.1.2.length + 1) k
          ((strandData (stdFine x.1.1) x.2 x.1.2).getD k (centreDatum x.2)) :=
      (primrec_bandVertex
        (Primrec.nat_add.comp (hlen.comp Primrec.fst) (Primrec.const 1)) Primrec.snd
        ((Primrec.option_getD.comp (Primrec.list_getElem?.comp (hdata.comp Primrec.fst) Primrec.snd)
        (primrec_centreDatum.comp (Primrec.snd.comp Primrec.fst))).of_eq fun x =>
          (List.getD_eq_getElem?_getD ..).symm)).to₂
    exact (Primrec.list_cons.comp haxis (Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_add.comp hlen (Primrec.const 2))) hband)).to₂
  exact (Primrec.list_map (Primrec.list_range.comp Primrec.fst) hstrand).to₂

end LinkHomotopy

end

/-
The sum of the Hennings algorithm on the circle, the curl and the Hopf link, from every entrance.
-/
import Canon.Lemmas.Hennings.SlicedSum
import Canon.Lemmas.Hopf.IntegralField
import Canon.Lemmas.Hopf.QuantumTrace
import Canon.Lemmas.Hopf.RibbonIntegral

/-!
# Base points and directions in the Hennings algorithm: the curl and the Hopf link

The sum `Hennings.closureBracket.sum` of the products of the beads of a sliced word depends on
the entrances from which its components are followed.  For a pivotal element `G` it is the
bracket of Kauffman and Radford of the diagram with all crossings switched, for the form
`λ = σ ∘ S` (`Hennings.closureBracket.sum_eq_bracket`).  Under three laws on the unit `G` and the
linear form `λ`,

* `G` is a pivotal element: group-like, with `S² x = G x G⁻¹`,
* `λ (x y) = λ (S² y x)`,
* `λ (S x) = λ (G² x)`,

the sums of the sliced curl and of the sliced Hopf link are the same from every lower end of a
row: the first two laws move the base point along a component, the third reverses its direction.
The three laws hold for the balancing element and a right integral of a finite-dimensional
unimodular ribbon Hopf algebra over a field, hence for the form `σ ∘ S` of a left integral `σ`,
so that there the scalar `Hennings.closureBracket.sliced` of two families of base points is the same
as soon as the sums agree under the laws.

The curl and the Hopf link are drawn here with `crossNeg`, so that the words of Kauffman and
Radford that appear are those of the diagrams with `crossPos`.

## Main results

* `Hennings.closureBracket.sum_singleton_eq`, `Hennings.closureBracket.sum_pair_eq`: the sum of a
  word with one or two entrances, from the Whitney degrees and the passages read off the word.
* `Hennings.closureBracket.sum_curl_entrances`, `Hennings.closureBracket.sum_hopf_entrances`: the
  sums of the curl and of the Hopf link from all lower ends.
* `Hennings.closureBracket.sliced_congr`: equal sums under the three laws give equal scalars.
-/

namespace Hennings

open Diagram HopfAlgebra TensorProduct

section Sum

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] (G : Hˣ) (lam : H →ₗ[k] k)

/-! ### The three laws -/

section Laws

variable (hG : Hopf.IsPivotalElem k (G : H))
  (hT : ∀ x y : H, lam (x * y) = lam (antipode k (antipode k y) * x))
  (hD : ∀ x : H, lam (antipode k x) = lam ((G : H) ^ 2 * x))

include hG in
/-- The antipode of a pivotal unit is its inverse. -/
theorem antipode_pivotal : antipode k (G : H) = ↑G⁻¹ := by
  rw [← mul_one (antipode k (G : H)), ← Units.mul_inv G, ← mul_assoc, hG.antipode_mul_cancel,
    one_mul]

include hG in
/-- The antipode of the inverse of a pivotal unit is that unit. -/
theorem antipode_pivotal_inv : antipode k ((G⁻¹ : Hˣ) : H) = ↑G := by
  have h : antipode k ((G⁻¹ : Hˣ) : H) * antipode k (G : H) = 1 := by
    rw [← antipode_mul_antidistrib, Units.mul_inv, antipode_one]
  rw [antipode_pivotal G hG] at h
  rw [← mul_one (antipode k ((G⁻¹ : Hˣ) : H)), ← Units.inv_mul G, ← mul_assoc, h, one_mul]

include hG hT in
/-- Under the first two laws `λ` does not see the conjugation by `G`. -/
theorem apply_conj_pivotal (x : H) : lam (↑G * x * ↑G⁻¹) = lam x := by
  have h := hT 1 x
  rw [one_mul, mul_one, hG.antipode_antipode, antipode_pivotal G hG] at h
  exact h.symm

include hG hT in
/-- Under the first two laws `G` passes from the right to the left under `λ`. -/
theorem apply_mul_pivotal (x : H) : lam (x * ↑G) = lam (↑G * x) := by
  rw [hT, hG.antipode_antipode, antipode_pivotal G hG, Units.mul_inv_cancel_right]

include hG hT in
/-- Under the first two laws, `λ (x y) = λ (G y G⁻¹ x)`. -/
theorem apply_mul_comm_conj (x y : H) : lam (x * y) = lam (↑G * y * ↑G⁻¹ * x) := by
  rw [hT, hG.antipode_antipode, antipode_pivotal G hG]

include hG hT in
/-- The first component of the Hopf link, counterclockwise from the top: both beads met after
two half-turns. -/
theorem apply_hopf_fst_top (a b : H) :
    lam (↑G * a * ↑G⁻¹ * (↑G * b * ↑G⁻¹)) = lam (↑G * b * ↑G⁻¹ * a) :=
  calc lam (↑G * a * ↑G⁻¹ * (↑G * b * ↑G⁻¹)) = lam (↑G * (a * b) * ↑G⁻¹) := by
        congr 1
        simp only [mul_assoc, Units.inv_mul_cancel_left]
    _ = lam (a * b) := apply_conj_pivotal G lam hG hT _
    _ = lam (↑G * b * ↑G⁻¹ * a) := apply_mul_comm_conj G lam hG hT a b

include hG hT hD in
/-- The first component of the Hopf link, clockwise: both beads met after one half-turn
backwards, with `G²` for the Whitney degree `-1`. -/
theorem apply_hopf_fst_clockwise (a b : H) :
    lam ((G : H) ^ 2 * (↑G⁻¹ * antipode k b * ↑G * (↑G⁻¹ * antipode k a * ↑G))) =
      lam (↑G * b * ↑G⁻¹ * a) :=
  calc lam ((G : H) ^ 2 * (↑G⁻¹ * antipode k b * ↑G * (↑G⁻¹ * antipode k a * ↑G)))
      = lam (↑G * antipode k (a * b) * ↑G) := by
        congr 1
        rw [antipode_mul_antidistrib]
        simp only [pow_two, mul_assoc, Units.mul_inv_cancel_left]
    _ = lam (↑G * (↑G * antipode k (a * b))) := apply_mul_pivotal G lam hG hT _
    _ = lam ((G : H) ^ 2 * antipode k (a * b)) := by
        congr 1
        simp only [pow_two, mul_assoc]
    _ = lam (antipode k (antipode k (a * b))) := (hD _).symm
    _ = lam (↑G * (a * b) * ↑G⁻¹) := by rw [hG.antipode_antipode, antipode_pivotal G hG]
    _ = lam (a * b) := apply_conj_pivotal G lam hG hT _
    _ = lam (↑G * b * ↑G⁻¹ * a) := apply_mul_comm_conj G lam hG hT a b

include hD in
/-- The second component of the Hopf link, clockwise from its lowest crossing: both beads met
without half-turns, with `G²` for the Whitney degree `-1`. -/
theorem apply_hopf_snd_clockwise (c d : H) :
    lam ((G : H) ^ 2 * (c * d)) = lam (antipode k d * antipode k c) := by
  rw [← antipode_mul_antidistrib, hD]

include hG hT hD in
/-- The second component of the Hopf link, clockwise from between its crossings. -/
theorem apply_hopf_snd_clockwise_mid (c d : H) :
    lam ((G : H) ^ 2 * (↑G⁻¹ * d * ↑G * c)) = lam (antipode k d * antipode k c) :=
  calc lam ((G : H) ^ 2 * (↑G⁻¹ * d * ↑G * c)) = lam (↑G * d * (↑G * c)) := by
        congr 1
        simp only [pow_two, mul_assoc, Units.mul_inv_cancel_left]
    _ = lam (↑G * (↑G * c) * ↑G⁻¹ * (↑G * d)) := apply_mul_comm_conj G lam hG hT _ _
    _ = lam ((G : H) ^ 2 * (c * d)) := by
        congr 1
        simp only [pow_two, mul_assoc, Units.inv_mul_cancel_left]
    _ = lam (antipode k d * antipode k c) := apply_hopf_snd_clockwise G lam hD c d

include hG hT hD in
/-- The second component of the Hopf link, clockwise from the top: both beads met after two
half-turns backwards. -/
theorem apply_hopf_snd_clockwise_top (c d : H) :
    lam ((G : H) ^ 2 * (↑G⁻¹ * c * ↑G * (↑G⁻¹ * d * ↑G))) = lam (antipode k d * antipode k c) :=
  calc lam ((G : H) ^ 2 * (↑G⁻¹ * c * ↑G * (↑G⁻¹ * d * ↑G))) = lam (↑G * (c * d) * ↑G) := by
        congr 1
        simp only [pow_two, mul_assoc, Units.mul_inv_cancel_left]
    _ = lam (↑G * (↑G * (c * d))) := apply_mul_pivotal G lam hG hT _
    _ = lam ((G : H) ^ 2 * (c * d)) := by
        congr 1
        simp only [pow_two, mul_assoc]
    _ = lam (antipode k d * antipode k c) := apply_hopf_snd_clockwise G lam hD c d

include hG hT in
/-- The curl from its left strand, in the direction of the walk from its right strand: the two
beads change places. -/
theorem apply_curl_left (a b : H) :
    lam (↑G * (antipode k b * (↑G⁻¹ * antipode k a * ↑G))) =
      lam (↑G * (↑G⁻¹ * antipode k a * ↑G * antipode k b)) :=
  calc lam (↑G * (antipode k b * (↑G⁻¹ * antipode k a * ↑G)))
      = lam (↑G * antipode k b * ↑G⁻¹ * (antipode k a * ↑G)) := by
        congr 1
        simp only [mul_assoc]
    _ = lam (↑G * (antipode k a * ↑G) * ↑G⁻¹ * (↑G * antipode k b * ↑G⁻¹)) :=
        apply_mul_comm_conj G lam hG hT _ _
    _ = lam (↑G * (antipode k a * ↑G * antipode k b) * ↑G⁻¹) := by
        congr 1
        simp only [mul_assoc, Units.mul_inv, mul_one]
    _ = lam (antipode k a * ↑G * antipode k b) := apply_conj_pivotal G lam hG hT _
    _ = lam (↑G * (↑G⁻¹ * antipode k a * ↑G * antipode k b)) := by
        congr 1
        simp only [mul_assoc, Units.mul_inv_cancel_left]

include hG hD in
/-- The curl in the reversed direction: the third law turns the product of its beads into the
product read in the direction of the walk from its right strand. -/
theorem apply_curl_reversed (a b : H) :
    lam ((G : H) ^ 2 * (b * ↑G⁻¹ * a)) = lam (↑G * (↑G⁻¹ * antipode k a * ↑G * antipode k b)) :=
  calc lam ((G : H) ^ 2 * (b * ↑G⁻¹ * a)) = lam (antipode k (b * ↑G⁻¹ * a)) := (hD _).symm
    _ = lam (↑G * (↑G⁻¹ * antipode k a * ↑G * antipode k b)) := by
        congr 1
        rw [antipode_mul_antidistrib, antipode_mul_antidistrib, antipode_pivotal_inv G hG]
        simp only [mul_assoc, Units.mul_inv_cancel_left]

include hG hT in
/-- The reversed curl from the right lower end of its first row. -/
theorem apply_curl_reversed_top (a b : H) :
    lam (↑G * (a * (↑G * b * ↑G⁻¹))) = lam ((G : H) ^ 2 * (b * ↑G⁻¹ * a)) :=
  calc lam (↑G * (a * (↑G * b * ↑G⁻¹))) = lam (↑G * a * (↑G * b * ↑G⁻¹)) := by
        congr 1
        simp only [mul_assoc]
    _ = lam (↑G * (↑G * b * ↑G⁻¹) * ↑G⁻¹ * (↑G * a)) := apply_mul_comm_conj G lam hG hT _ _
    _ = lam ((G : H) ^ 2 * (b * ↑G⁻¹ * a)) := by
        congr 1
        simp only [pow_two, mul_assoc, Units.inv_mul_cancel_left]

include hG hT in
/-- The reversed curl from the left lower end of its first row. -/
theorem apply_curl_reversed_top_left (a b : H) :
    lam (↑G * (b * (↑G⁻¹ * a * ↑G))) = lam ((G : H) ^ 2 * (b * ↑G⁻¹ * a)) :=
  calc lam (↑G * (b * (↑G⁻¹ * a * ↑G))) = lam (↑G * (b * ↑G⁻¹ * a) * ↑G) := by
        congr 1
        simp only [mul_assoc]
    _ = lam (↑G * (↑G * (b * ↑G⁻¹ * a))) := apply_mul_pivotal G lam hG hT _
    _ = lam ((G : H) ^ 2 * (b * ↑G⁻¹ * a)) := by
        congr 1
        simp only [pow_two, mul_assoc]

include hG hT in
/-- The reversed curl from the left lower end of its crossing. -/
theorem apply_curl_reversed_cross_left (a b : H) :
    lam (↑G * (↑G⁻¹ * a * ↑G * b)) = lam ((G : H) ^ 2 * (b * ↑G⁻¹ * a)) :=
  calc lam (↑G * (↑G⁻¹ * a * ↑G * b)) = lam (a * (↑G * b)) := by
        congr 1
        simp only [mul_assoc, Units.mul_inv_cancel_left]
    _ = lam (↑G * (↑G * b) * ↑G⁻¹ * a) := apply_mul_comm_conj G lam hG hT _ _
    _ = lam ((G : H) ^ 2 * (b * ↑G⁻¹ * a)) := by
        congr 1
        simp only [pow_two, mul_assoc]

/-- The reversed curl from the right lower end of its crossing. -/
theorem apply_curl_reversed_cross_right (a b : H) :
    lam (↑G * (↑G * b * ↑G⁻¹ * a)) = lam ((G : H) ^ 2 * (b * ↑G⁻¹ * a)) := by
  congr 1
  simp only [pow_two, mul_assoc]

end Laws

/-! ### Reading the sum off the entrances -/

section Read

variable {ι : Type*} [Fintype ι] (s t : ι → H)

/-- A list of passages through crossings with numbers below `m`, over and under exchanged, is
turned back by the filter of `Hennings.closureBracket.sum_eq_bracket`. -/
theorem filterMap_map_val {m : ℕ} (code : List (Fin m × Bool × ℤ)) :
    ((code.map fun p => (p.1.val, !p.2.1, p.2.2)).filterMap fun p : ℕ × Bool × ℤ =>
      if h : p.1 < m then some ((⟨p.1, h⟩ : Fin m), !p.2.1, p.2.2) else none) = code := by
  induction code with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons, List.filterMap_cons, ih]
    simp

/-- The sum of a word with `m` crossings followed from one entrance, for a pivotal element `G`,
from the types of the crossings, the Whitney degree and the passages read off the word: the
value of `λ ∘ S` at the word of Kauffman and Radford for the crossings of the other sign and
the passages with over and under exchanged. -/
theorem closureBracket.sum_singleton_eq (hG : Hopf.IsPivotalElem k (G : H))
    (w : List (List Elementary))
    (g : ℕ × Bool × ℕ) {m : ℕ}
    (hm : (Sliced.dartEnds w).length / 4 = m) (pos : Fin m → Bool)
    (hpos : ∀ c : Fin m,
      pos c = Sliced.isNegEnd w ((Sliced.dartEnds w).getD (4 * c.val) (0, false, 0)))
    (W : ℤ) (hW : Sliced.whitneyDegree w g = W) (code : List (Fin m × Bool × ℤ))
    (hcode : Sliced.passages w g = code.map fun p => (p.1.val, !p.2.1, p.2.2)) :
    closureBracket.sum lam G s t w [g] =
      ∑ f : Fin m → ι, (lam ∘ₗ antipode k) (↑(G ^ (1 - W)) * word k G s t pos f code) := by
  subst hm
  obtain rfl : pos = fun c => Sliced.isNegEnd w ((Sliced.dartEnds w).getD (4 * c.val)
    (0, false, 0)) := funext hpos
  rw [closureBracket.sum_eq_bracket s t w lam hG]
  unfold bracket
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [show (∏ i : Fin [g].length, _) = ∏ i : Fin 1, _ from rfl, Fin.prod_univ_one]
  show (lam ∘ₗ antipode k) (↑(G ^ (1 - Sliced.whitneyDegree w g)) * word k G s t _ f
    ((Sliced.passages w g).filterMap _)) = _
  rw [hW, hcode, filterMap_map_val]

/-- The sum of a word with `m` crossings followed from two entrances, for a pivotal element
`G`, from the types of the crossings, the Whitney degrees and the passages read off the word. -/
theorem closureBracket.sum_pair_eq (hG : Hopf.IsPivotalElem k (G : H)) (w : List (List Elementary))
    (g g' : ℕ × Bool × ℕ) {m : ℕ}
    (hm : (Sliced.dartEnds w).length / 4 = m) (pos : Fin m → Bool)
    (hpos : ∀ c : Fin m,
      pos c = Sliced.isNegEnd w ((Sliced.dartEnds w).getD (4 * c.val) (0, false, 0)))
    (W W' : ℤ) (hW : Sliced.whitneyDegree w g = W) (hW' : Sliced.whitneyDegree w g' = W')
    (code code' : List (Fin m × Bool × ℤ))
    (hcode : Sliced.passages w g = code.map fun p => (p.1.val, !p.2.1, p.2.2))
    (hcode' : Sliced.passages w g' = code'.map fun p => (p.1.val, !p.2.1, p.2.2)) :
    closureBracket.sum lam G s t w [g, g'] =
      ∑ f : Fin m → ι, (lam ∘ₗ antipode k) (↑(G ^ (1 - W)) * word k G s t pos f code) *
        (lam ∘ₗ antipode k) (↑(G ^ (1 - W')) * word k G s t pos f code') := by
  subst hm
  obtain rfl : pos = fun c => Sliced.isNegEnd w ((Sliced.dartEnds w).getD (4 * c.val)
    (0, false, 0)) := funext hpos
  rw [closureBracket.sum_eq_bracket s t w lam hG]
  unfold bracket
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [show (∏ i : Fin [g, g'].length, _) = ∏ i : Fin 2, _ from rfl, Fin.prod_univ_two]
  show (lam ∘ₗ antipode k) (↑(G ^ (1 - Sliced.whitneyDegree w g)) * word k G s t _ f
      ((Sliced.passages w g).filterMap _)) *
    (lam ∘ₗ antipode k) (↑(G ^ (1 - Sliced.whitneyDegree w g')) * word k G s t _ f
      ((Sliced.passages w g').filterMap _)) = _
  rw [hW, hW', hcode, hcode', filterMap_map_val, filterMap_map_val]

end Read

/-! ### The curl and the Hopf link from all lower ends -/

section Examples

variable {ι : Type*} (s t : ι → H)
  (hG : Hopf.IsPivotalElem k (G : H))
  (hT : ∀ x y : H, lam (x * y) = lam (antipode k (antipode k y) * x))
  (hD : ∀ x : H, lam (antipode k x) = lam ((G : H) ^ 2 * x))

include hG hT hD in
/-- The first component of the sliced Hopf link, from each of its six lower ends: the Whitney
degree, the passages, and the value of `λ` at the product of the beads, which under the three
laws is `λ (G t S(s) G⁻¹ …)` in the form read from the lower right end of its first crossing. -/
theorem hopf_read_fst :
    ∀ g ∈ [((0 : ℕ), false, (0 : ℕ)), (1, false, 0), (2, false, 0), (0, false, 1), (1, false, 2),
      (2, false, 1)],
      ∃ (W : ℤ) (code : List (Fin 2 × Bool × ℤ)),
        Sliced.whitneyDegree
          [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]] g = W ∧
        Sliced.passages
          [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]] g =
            code.map (fun p => (p.1.val, !p.2.1, p.2.2)) ∧
        ∀ f : Fin 2 → ι, lam (↑(G ^ (1 - W)) * word k G s t (fun _ => true) f code) =
          lam (↑G * t (f 1) * ↑G⁻¹ * antipode k (s (f 0))) := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨-1, [(0, false, -1), (1, true, -1)], by decide, by decide, fun f => by
      simp only [word, bead, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        antipodePow, if_true, Bool.false_eq_true, if_false]
      norm_num
      exact apply_hopf_fst_clockwise G lam hG hT hD _ _⟩
  · exact ⟨-1, [(0, false, -1), (1, true, -1)], by decide, by decide, fun f => by
      simp only [word, bead, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        antipodePow, if_true, Bool.false_eq_true, if_false]
      norm_num
      exact apply_hopf_fst_clockwise G lam hG hT hD _ _⟩
  · exact ⟨-1, [(0, false, -1), (1, true, -1)], by decide, by decide, fun f => by
      simp only [word, bead, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        antipodePow, if_true, Bool.false_eq_true, if_false]
      norm_num
      exact apply_hopf_fst_clockwise G lam hG hT hD _ _⟩
  · exact ⟨1, [(1, true, 2), (0, false, 2)], by decide, by decide, fun f => by
      simp only [word, bead, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        antipodePow, if_true, Bool.false_eq_true, if_false]
      norm_num
      exact apply_hopf_fst_top G lam hG hT _ _⟩
  · exact ⟨1, [(0, false, 0), (1, true, 2)], by decide, by decide, fun f => by
      simp only [word, bead, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        antipodePow, if_true, Bool.false_eq_true, if_false]
      norm_num⟩
  · exact ⟨1, [(1, true, 0), (0, false, 0)], by decide, by decide, fun f => by
      simp only [word, bead, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        antipodePow, if_true, Bool.false_eq_true, if_false]
      norm_num
      exact apply_mul_comm_conj G lam hG hT _ _⟩

include hG hT hD in
/-- The second component of the sliced Hopf link, from each of its six lower ends: the Whitney
degree, the passages, and the value of `λ` at the product of the beads, which under the three
laws is the one read from the lower right end of the first row of crossings. -/
theorem hopf_read_snd :
    ∀ g ∈ [((0 : ℕ), false, (3 : ℕ)), (1, false, 3), (2, false, 3), (0, false, 2), (1, false, 1),
      (2, false, 2)],
      ∃ (W : ℤ) (code : List (Fin 2 × Bool × ℤ)),
        Sliced.whitneyDegree
          [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]] g = W ∧
        Sliced.passages
          [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]] g =
            code.map (fun p => (p.1.val, !p.2.1, p.2.2)) ∧
        ∀ f : Fin 2 → ι, lam (↑(G ^ (1 - W)) * word k G s t (fun _ => true) f code) =
          lam (antipode k (antipode k (s (f 1))) * antipode k (t (f 0))) := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, [(0, true, 1), (1, false, 1)], by decide, by decide, fun f => by
      simp only [word, bead, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        antipodePow, if_true, Bool.false_eq_true, if_false]
      norm_num⟩
  · exact ⟨1, [(0, true, 1), (1, false, 1)], by decide, by decide, fun f => by
      simp only [word, bead, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        antipodePow, if_true, Bool.false_eq_true, if_false]
      norm_num⟩
  · exact ⟨1, [(0, true, 1), (1, false, 1)], by decide, by decide, fun f => by
      simp only [word, bead, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        antipodePow, if_true, Bool.false_eq_true, if_false]
      norm_num⟩
  · exact ⟨-1, [(1, false, -2), (0, true, -2)], by decide, by decide, fun f => by
      simp only [word, bead, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        antipodePow, if_true, Bool.false_eq_true, if_false]
      norm_num
      exact apply_hopf_snd_clockwise_top G lam hG hT hD _ _⟩
  · exact ⟨-1, [(0, true, 0), (1, false, -2)], by decide, by decide, fun f => by
      simp only [word, bead, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        antipodePow, if_true, Bool.false_eq_true, if_false]
      norm_num
      exact apply_hopf_snd_clockwise_mid G lam hG hT hD _ _⟩
  · exact ⟨-1, [(1, false, 0), (0, true, 0)], by decide, by decide, fun f => by
      simp only [word, bead, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        antipodePow, if_true, Bool.false_eq_true, if_false]
      norm_num
      exact apply_hopf_snd_clockwise G lam hD _ _⟩

include hG hT hD in
/-- The sliced curl with a `crossNeg`, from each of its eight lower ends: the Whitney degree is
`0`, and the value of `λ` at the product of the beads is, under the three laws, the one read
from the lower right end of the first row. -/
theorem curl_read :
    ∀ g ∈ [((0 : ℕ), false, (3 : ℕ)), (1, false, 3), (0, false, 0), (1, false, 0), (0, false, 1),
      (0, false, 2), (1, false, 1), (1, false, 2)],
      ∃ code : List (Fin 1 × Bool × ℤ),
        Sliced.whitneyDegree [[.max, .max], [.id, .crossNeg, .id], [.min, .min]] g = 0 ∧
        Sliced.passages [[.max, .max], [.id, .crossNeg, .id], [.min, .min]] g =
            code.map (fun p => (p.1.val, !p.2.1, p.2.2)) ∧
        ∀ f : Fin 1 → ι, lam (↑(G ^ (1 - (0 : ℤ))) * word k G s t (fun _ => true) f code) =
          lam (↑G * (↑G⁻¹ * antipode k (antipode k (s (f 0))) * ↑G * antipode k (t (f 0)))) := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[(0, true, 1), (0, false, -1)], by decide, by decide, fun f => by
      simp only [word, bead, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        antipodePow, if_true, Bool.false_eq_true, if_false]
      norm_num⟩
  · exact ⟨[(0, true, 1), (0, false, -1)], by decide, by decide, fun f => by
      simp only [word, bead, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        antipodePow, if_true, Bool.false_eq_true, if_false]
      norm_num⟩
  · exact ⟨[(0, false, -1), (0, true, 1)], by decide, by decide, fun f => by
      simp only [word, bead, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        antipodePow, if_true, Bool.false_eq_true, if_false]
      norm_num
      exact apply_curl_left G lam hG hT _ _⟩
  · exact ⟨[(0, false, -1), (0, true, 1)], by decide, by decide, fun f => by
      simp only [word, bead, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        antipodePow, if_true, Bool.false_eq_true, if_false]
      norm_num
      exact apply_curl_left G lam hG hT _ _⟩
  · exact ⟨[(0, true, 2), (0, false, 0)], by decide, by decide, fun f => by
      simp only [word, bead, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        antipodePow, if_true, Bool.false_eq_true, if_false]
      norm_num
      exact (apply_curl_reversed_top G lam hG hT _ _).trans (apply_curl_reversed G lam hG hD _ _)⟩
  · exact ⟨[(0, false, -2), (0, true, 0)], by decide, by decide, fun f => by
      simp only [word, bead, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        antipodePow, if_true, Bool.false_eq_true, if_false]
      norm_num
      exact (apply_curl_reversed_top_left G lam hG hT _ _).trans
        (apply_curl_reversed G lam hG hD _ _)⟩
  · exact ⟨[(0, true, 0), (0, false, -2)], by decide, by decide, fun f => by
      simp only [word, bead, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        antipodePow, if_true, Bool.false_eq_true, if_false]
      norm_num
      exact (apply_curl_reversed_cross_left G lam hG hT _ _).trans
        (apply_curl_reversed G lam hG hD _ _)⟩
  · exact ⟨[(0, false, 0), (0, true, 2)], by decide, by decide, fun f => by
      simp only [word, bead, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        antipodePow, if_true, Bool.false_eq_true, if_false]
      norm_num
      exact (apply_curl_reversed_cross_right G lam _ _).trans
        (apply_curl_reversed G lam hG hD _ _)⟩

end Examples

/-! ### The sums of the curl and of the Hopf link -/

section Entrances

variable {ι : Type*} [Fintype ι] (s t : ι → H)
  (hG : Hopf.IsPivotalElem k (G : H))
  (hT : ∀ x y : H,
    (lam ∘ₗ antipode k) (x * y) = (lam ∘ₗ antipode k) (antipode k (antipode k y) * x))
  (hD : ∀ x : H, (lam ∘ₗ antipode k) (antipode k x) = (lam ∘ₗ antipode k) ((G : H) ^ 2 * x))

include hG hT hD in
/-- Under the three laws for `G` and `λ ∘ S`, the sum of the sliced Hopf link is the same from
every pair of lower ends, one on each component, in either direction. -/
theorem closureBracket.sum_hopf_entrances :
    ∀ g ∈ [((0 : ℕ), false, (0 : ℕ)), (1, false, 0), (2, false, 0), (0, false, 1), (1, false, 2),
        (2, false, 1)],
      ∀ g' ∈ [((0 : ℕ), false, (3 : ℕ)), (1, false, 3), (2, false, 3), (0, false, 2),
        (1, false, 1), (2, false, 2)],
      closureBracket.sum lam G s t
          [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]] [g, g'] =
        closureBracket.sum lam G s t
          [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]]
          [(1, false, 2), (1, false, 3)] := by
  intro g hg g' hg'
  obtain ⟨W, c, hW, hc, hf⟩ := hopf_read_fst G (lam ∘ₗ antipode k) s t hG hT hD g hg
  obtain ⟨W', c', hW', hc', hf'⟩ := hopf_read_snd G (lam ∘ₗ antipode k) s t hG hT hD g' hg'
  obtain ⟨W₀, c₀, hW₀, hc₀, hf₀⟩ :=
    hopf_read_fst G (lam ∘ₗ antipode k) s t hG hT hD (1, false, 2) (by decide)
  obtain ⟨W₀', c₀', hW₀', hc₀', hf₀'⟩ :=
    hopf_read_snd G (lam ∘ₗ antipode k) s t hG hT hD (1, false, 3) (by decide)
  rw [closureBracket.sum_pair_eq G lam s t hG _ g g' (m := 2) (by decide) (fun _ => true)
    (by decide)
      W W' hW hW' c c' hc hc',
    closureBracket.sum_pair_eq G lam s t hG _ (1, false, 2) (1, false, 3) (m := 2) (by decide)
      (fun _ => true) (by decide) W₀ W₀' hW₀ hW₀' c₀ c₀' hc₀ hc₀']
  exact Finset.sum_congr rfl fun f _ => by rw [hf f, hf' f, hf₀ f, hf₀' f]

include hG hT hD in
/-- Under the three laws for `G` and `λ ∘ S`, the sum of the sliced curl with a `crossNeg` is
the same from every lower end, in either direction. -/
theorem closureBracket.sum_curl_entrances :
    ∀ g ∈ [((0 : ℕ), false, (3 : ℕ)), (1, false, 3), (0, false, 0), (1, false, 0), (0, false, 1),
      (0, false, 2), (1, false, 1), (1, false, 2)],
      closureBracket.sum lam G s t [[.max, .max], [.id, .crossNeg, .id], [.min, .min]] [g] =
        closureBracket.sum lam G s t [[.max, .max], [.id, .crossNeg, .id], [.min, .min]]
          [(0, false, 3)] := by
  intro g hg
  obtain ⟨c, hW, hc, hf⟩ := curl_read G (lam ∘ₗ antipode k) s t hG hT hD g hg
  obtain ⟨c₀, hW₀, hc₀, hf₀⟩ :=
    curl_read G (lam ∘ₗ antipode k) s t hG hT hD (0, false, 3) (by decide)
  rw [closureBracket.sum_singleton_eq G lam s t hG _ g (m := 1) (by decide) (fun _ => true)
    (by decide)
      0 hW c hc,
    closureBracket.sum_singleton_eq G lam s t hG _ (0, false, 3) (m := 1) (by decide)
      (fun _ => true)
      (by decide) 0 hW₀ c₀ hc₀]
  exact Finset.sum_congr rfl fun f _ => by rw [hf f, hf₀ f]

end Entrances


end Sum

/-! ### From the sum to the scalar -/

section Scalar

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (G : Hˣ)
  (lam : H →ₗ[k] k) {ι : Type*} [Fintype ι] (s t : ι → H)

/-- Two families of entrances of a word that are base points together have the same scalar as
soon as they have the same sum of products of beads whenever `H` is finite-dimensional, `G` is a
pivotal element and the form `μ = λ ∘ S` satisfies `μ (x y) = μ (S² y x)` and
`μ (S x) = μ (G² x)`: the three laws hold in a finite-dimensional unimodular ribbon Hopf algebra
with balancing element `G` for the right integral `λ ∘ S` of a left integral `λ`, and otherwise
both scalars are `0`. -/
theorem closureBracket.sliced_congr {w : List (List Elementary)} {gs gs' : List (ℕ × Bool × ℕ)}
    (hgs : closureBracket.IsBasePoints w gs ↔ closureBracket.IsBasePoints w gs')
    (h : Module.Finite k H → Hopf.IsPivotalElem k (G : H) →
      (∀ x y : H,
        (lam ∘ₗ antipode k) (x * y) = (lam ∘ₗ antipode k) (antipode k (antipode k y) * x)) →
      (∀ x : H, (lam ∘ₗ antipode k) (antipode k x) = (lam ∘ₗ antipode k) ((G : H) ^ 2 * x)) →
      closureBracket.sum lam G s t w gs = closureBracket.sum lam G s t w gs') :
    closureBracket.sliced lam G s t w gs = closureBracket.sliced lam G s t w gs' := by
  unfold closureBracket.sliced
  by_cases hc : Module.Finite k H ∧
      (∃ v : H, Hopf.IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v ∧
        (G : H) = Hopf.balancingElement k (∑ j, s j ⊗ₜ[k] t j) v) ∧
      Hopf.IsUnimodular k H ∧
      (∀ x : H, TensorProduct.rid k H (lam.lTensor H (Coalgebra.comul x)) = lam x • (1 : H)) ∧
      closureBracket.IsBasePoints w gs
  · obtain ⟨hfin, ⟨v, hv, hGv⟩, hU, hlam, hb⟩ := hc
    have hlam' : Hopf.IsRightIntegralOn k (lam ∘ₗ antipode k) :=
      Hopf.isRightIntegralOn_comp_antipode_iff.2 hlam
    rw [if_pos ⟨hfin, ⟨v, hv, hGv⟩, hU, hlam, hb⟩,
      if_pos ⟨hfin, ⟨v, hv, hGv⟩, hU, hlam, hgs.1 hb⟩]
    refine h hfin (hGv ▸ hv.isPivotalElem_balancingElement) (hlam'.mul_comm hU) fun x => ?_
    rw [pow_two, hGv]
    exact hv.rightIntegralOn_antipode hU hlam' x
  · rw [if_neg hc,
      if_neg fun hc' => hc ⟨hc'.1, hc'.2.1, hc'.2.2.1, hc'.2.2.2.1, hgs.2 hc'.2.2.2.2⟩]

end Scalar

end Hennings

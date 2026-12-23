/-
The sum of the graphical calculus on a sliced word and the bracket of Kauffman and Radford.
-/
import Canon.Hennings.GraphicalCalculus
import Canon.Lemmas.Hennings.Reversal
import Canon.Lemmas.Hennings.SlicedSum
import Canon.Lemmas.Hopf.RibbonIntegral

/-!
# The graphical calculus on a sliced word and the bracket of Kauffman and Radford

The sum `Hennings.graphicalValue.sum` reads the beads of a sliced word along walks that leave
their base points downwards, pushes them back to the base points and multiplies them, later ones
to the left.  This is the word of Kauffman and Radford (`Hennings.word`) for the same passages
with the half-turns counted clockwise: the sum is their bracket, for the linear form
`x ↦ σ (κ⁻² x)`, of the diagram reflected in a vertical line.

The walk that leaves a base point downwards is the walk upwards from it, read backwards.  Hence
the word of a component is `κ⁻¹ x₁ ⋯ xₙ κ ^ (-W)` for the letters `x₁, …, xₙ` of the passages of
the walk upwards and its rotation number `W`, and the lemmas on base points moved along a
component and on components followed in the other direction apply: under the laws
`S² x = κ x κ⁻¹`, `σ (x y) = σ (y S² x)` and `σ (S x) = σ (κ⁻² x)` the sum does not depend on the
base points.

## Main results

* `Diagram.Sliced.IsEnd.passages_cross`, `Diagram.Sliced.IsEnd.whitneyDegree_cross`: the passages
  and the rotation number of a component followed downwards.
* `Hennings.graphicalValue.sum_eq_bracket`: the sum as a bracket of Kauffman and Radford.
* `Hennings.bracket_comp_equiv`: that bracket does not depend on the numbering of the crossings.
* `Hennings.graphicalValue.word_eq`: the word of a component from the walk upwards.
* `Hennings.graphicalValue.sum_move_base_point`, `Hennings.graphicalValue.sum_reverse_direction`:
  the sum does not change when a base point is moved to another lower end of a row on its
  component.
* `Hennings.graphicalValue.laws_of_isRibbonElement`: the laws hold in a unimodular ribbon Hopf
  algebra of finite dimension over a field.
-/

namespace Diagram

namespace Sliced

/-- **A component followed downwards.**  In a sliced link diagram the walk that leaves an end of
a piece into the neighbouring row meets the passages of the walk from that end in the reversed
order, and the half-turns are counted back from a full walk. -/
theorem IsEnd.passages_cross {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g : ℕ × Bool × ℕ} (hg : IsEnd w g) :
    passages w (Sliced.cross g) =
      ((passages w g).map fun q => (q.1, q.2.1, q.2.2 - 2 * whitneyDegree w g)).reverse := by
  obtain ⟨-, hend, -, -, -⟩ := hg.orbit_closed hw
  unfold passages
  rw [hg.orbit_cross hw]
  have h := passagesAux_map_exit_reverse (orbit w g) hend (-(2 * whitneyDegree w g))
  rw [hg.sum_bend_orbit hw, neg_add_cancel] at h
  rw [h]
  have h2 := passagesAux_add w (orbit w g) 0 (-(2 * whitneyDegree w g))
  rw [zero_add] at h2
  rw [h2]
  simp only [sub_eq_add_neg]

/-- In a sliced link diagram the walk that leaves an end of a piece into the neighbouring row
has the opposite rotation number. -/
theorem IsEnd.whitneyDegree_cross {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g : ℕ × Bool × ℕ} (hg : IsEnd w g) :
    whitneyDegree w (Sliced.cross g) = -whitneyDegree w g := by
  obtain ⟨-, hend, -, -, -⟩ := hg.orbit_closed hw
  have h1 := (hg.cross hw).sum_bend_orbit hw
  rw [hg.orbit_cross hw, sum_bend_map_exit_reverse _ hend, hg.sum_bend_orbit hw] at h1
  omega

end Sliced

end Diagram

namespace Hennings

open Diagram HopfAlgebra

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {ι : Type*} (κ : Hˣ)
  (s t : ι → H) (w : List (List Elementary))

/-- The product of the letters of `Hennings.graphicalValue.sum` along a list of passages, later
ones to the left, is the word of Kauffman and Radford for these passages with the opposite
numbers of half-turns, through crossings that are positive where the word has a `crossNeg`. -/
theorem graphicalValue.prod_map_letter (f : Fin ((Sliced.dartEnds w).length / 4) → ι)
    (l : List (ℕ × Bool × ℤ)) :
    (l.reverse.map (graphicalValue.letter k κ s t w f)).prod =
      word k κ s t
        (fun c : Fin ((Sliced.dartEnds w).length / 4) =>
          Sliced.isNegEnd w ((Sliced.dartEnds w).getD (4 * c.val) (0, false, 0))) f
        (l.filterMap fun p =>
          if h : p.1 < (Sliced.dartEnds w).length / 4 then some (⟨p.1, h⟩, p.2.1, -p.2.2)
          else none) := by
  induction l with
  | nil => simp [word]
  | cons p l ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, ih, List.map_singleton,
      List.prod_singleton]
    by_cases h : p.1 < (Sliced.dartEnds w).length / 4
    · rw [List.filterMap_cons_some (dif_pos h)]
      simp only [word, List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton]
      congr 1
      rw [graphicalValue.letter, dif_pos h, Hennings.bead]
    · rw [List.filterMap_cons_none (dif_neg h), graphicalValue.letter, dif_neg h, mul_one]

variable [Fintype ι] (σ : H →ₗ[k] k)

/-- **The sum of the graphical calculus is a bracket of Kauffman and Radford**, for any elements
and any linear form `σ`: the bracket for the form `x ↦ σ (κ⁻² x)` and for the rotational Gauss
code read along the walks that leave the entrances downwards, with the half-turns and the
rotation numbers counted clockwise and with the crossings `crossNeg` as the positive ones: the
code of the diagram reflected in a vertical line. -/
theorem graphicalValue.sum_eq_bracket (gs : List (ℕ × Bool × ℕ)) :
    graphicalValue.sum σ κ s t w gs =
      bracket (σ ∘ₗ LinearMap.mulLeft k ((κ ^ (-2 : ℤ) : Hˣ) : H)) κ s t
        (fun c : Fin ((Sliced.dartEnds w).length / 4) =>
          Sliced.isNegEnd w ((Sliced.dartEnds w).getD (4 * c.val) (0, false, 0)))
        (fun i : Fin gs.length => -Sliced.whitneyDegree w (Sliced.cross (gs.get i)))
        (fun i : Fin gs.length =>
          (Sliced.passages w (Sliced.cross (gs.get i))).filterMap fun p =>
            if h : p.1 < (Sliced.dartEnds w).length / 4 then some (⟨p.1, h⟩, p.2.1, -p.2.2)
            else none) := by
  unfold graphicalValue.sum bracket
  refine Finset.sum_congr rfl fun f _ => ?_
  have key := Fin.prod_univ_fun_getElem gs fun g =>
    (σ ∘ₗ LinearMap.mulLeft k ((κ ^ (-2 : ℤ) : Hˣ) : H))
      (↑(κ ^ (1 - -Sliced.whitneyDegree w (Sliced.cross g))) * word k κ s t
        (fun c : Fin ((Sliced.dartEnds w).length / 4) =>
          Sliced.isNegEnd w ((Sliced.dartEnds w).getD (4 * c.val) (0, false, 0))) f
        ((Sliced.passages w (Sliced.cross g)).filterMap fun p =>
          if h : p.1 < (Sliced.dartEnds w).length / 4 then some (⟨p.1, h⟩, p.2.1, -p.2.2)
          else none))
  simp only [List.get_eq_getElem]
  rw [key]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc, ← Units.val_mul,
    graphicalValue.prod_map_letter, ← zpow_add]
  congr 4
  ring

/-- The bracket of Kauffman and Radford does not depend on the numbering of the crossings. -/
theorem bracket_comp_equiv {m n : ℕ} (G : Hˣ) (e : Fin m ≃ Fin m) (pos : Fin m → Bool)
    (W : Fin n → ℤ) (code : Fin n → List (Fin m × Bool × ℤ)) :
    bracket σ G s t (pos ∘ e) W (fun i => (code i).map fun p => (e.symm p.1, p.2)) =
      bracket σ G s t pos W code := by
  unfold bracket
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl ι)) _ _ fun f => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 2
  unfold word
  rw [← List.map_reverse, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  simp [bead]

/-! ### The walk downwards and the walk upwards -/

omit [Fintype ι] in
/-- Lowering the exponent by `2 * b` conjugates by `G ^ (-b)`. -/
theorem antipodePow_sub_two_mul (G : Hˣ) (h b : ℤ) (x : H) :
    antipodePow k G (h - 2 * b) x = ↑(G ^ (-b)) * antipodePow k G h x * ↑(G ^ b) := by
  have h1 : (h - 2 * b) / 2 = h / 2 - b := by omega
  have h2 : (h - 2 * b) % 2 = h % 2 := by omega
  have e1 : (G ^ (h / 2 - b) : Hˣ) = G ^ (-b) * G ^ (h / 2) := by
    rw [← zpow_add]
    congr 1
    ring
  have e2 : (G ^ (-(h / 2 - b)) : Hˣ) = G ^ (-(h / 2)) * G ^ b := by
    rw [← zpow_add]
    congr 1
    ring
  simp only [antipodePow, h1, h2, e1, e2, Units.val_mul, mul_assoc]

omit [Fintype ι] in
/-- The letter of a passage met `b` full turns later is the letter conjugated by `κ ^ (-b)`. -/
theorem graphicalValue.letter_add_two_mul (f : Fin ((Sliced.dartEnds w).length / 4) → ι)
    (p : ℕ × Bool × ℤ) (b : ℤ) :
    graphicalValue.letter k κ s t w f (p.1, p.2.1, p.2.2 + 2 * b) =
      ↑(κ ^ (-b)) * graphicalValue.letter k κ s t w f p * ↑(κ ^ b) := by
  unfold graphicalValue.letter
  by_cases h : p.1 < (Sliced.dartEnds w).length / 4
  · simp only [dif_pos h]
    rw [show -(p.2.2 + 2 * b) = -p.2.2 - 2 * b by ring, antipodePow_sub_two_mul]
  · simp only [dif_neg h]
    rw [mul_one, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]

omit [Fintype ι] in
/-- The product of the letters of a list of passages met `b` full turns later is the product of
the letters conjugated by `κ ^ (-b)`. -/
theorem graphicalValue.prod_map_letter_add_two_mul
    (f : Fin ((Sliced.dartEnds w).length / 4) → ι) (l : List (ℕ × Bool × ℤ)) (b : ℤ) :
    ((l.map fun q => (q.1, q.2.1, q.2.2 + 2 * b)).map (graphicalValue.letter k κ s t w f)).prod =
      ↑(κ ^ (-b)) * (l.map (graphicalValue.letter k κ s t w f)).prod * ↑(κ ^ b) := by
  have e : ((κ ^ b : Hˣ) : H) * ↑(κ ^ (-b)) = 1 := by
    rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  induction l with
  | nil =>
    rw [List.map_nil, List.map_nil, List.prod_nil, mul_one, ← Units.val_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one]
  | cons p l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, ih, graphicalValue.letter_add_two_mul,
      List.map_cons, List.prod_cons]
    calc ↑(κ ^ (-b)) * graphicalValue.letter k κ s t w f p * ↑(κ ^ b) *
          (↑(κ ^ (-b)) * (l.map (graphicalValue.letter k κ s t w f)).prod * ↑(κ ^ b))
        = ↑(κ ^ (-b)) * graphicalValue.letter k κ s t w f p * (↑(κ ^ b) * ↑(κ ^ (-b))) *
            (l.map (graphicalValue.letter k κ s t w f)).prod * ↑(κ ^ b) := by
          simp only [mul_assoc]
      _ = _ := by
          rw [e, mul_one]
          simp only [mul_assoc]

omit [Fintype ι] in
/-- **The word of a component from the walk upwards.**  In a sliced link diagram the word that
`Hennings.graphicalValue.sum` reads along the walk leaving an end `g` of a piece downwards is
`κ⁻¹ x₁ ⋯ xₙ κ ^ (-W)`, where `x₁, …, xₙ` are the letters of the passages of the walk from `g`
upwards, in the order of that walk, and `W` is its rotation number. -/
theorem graphicalValue.word_eq {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g : ℕ × Bool × ℕ} (hg : Sliced.IsEnd w g)
    (f : Fin ((Sliced.dartEnds w).length / 4) → ι) :
    (↑(κ ^ (Sliced.whitneyDegree w (Sliced.cross g) - 1)) : H) *
        ((Sliced.passages w (Sliced.cross g)).reverse.map
          (graphicalValue.letter k κ s t w f)).prod =
      ↑κ⁻¹ * ((Sliced.passages w g).map (graphicalValue.letter k κ s t w f)).prod *
        ↑(κ ^ (-Sliced.whitneyDegree w g)) := by
  have h := graphicalValue.prod_map_letter_add_two_mul (k := k) κ s t w f (Sliced.passages w g)
    (-Sliced.whitneyDegree w g)
  have e : (fun q : ℕ × Bool × ℤ => (q.1, q.2.1, q.2.2 - 2 * Sliced.whitneyDegree w g)) =
      fun q => (q.1, q.2.1, q.2.2 + 2 * -Sliced.whitneyDegree w g) := by
    funext q
    rw [mul_neg, sub_eq_add_neg]
  rw [hg.passages_cross hw, hg.whitneyDegree_cross hw, List.reverse_reverse, e, h, neg_neg,
    ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← zpow_add,
    show -Sliced.whitneyDegree w g - 1 + Sliced.whitneyDegree w g = -1 by ring, zpow_neg_one]

omit [Fintype ι] in
/-- For a pivotal element `κ`, the antipode of the letter of a passage met one half-turn later
is the letter of the passage. -/
theorem graphicalValue.antipode_letter_succ (hκ : Hopf.IsPivotalElem k (κ : H))
    (f : Fin ((Sliced.dartEnds w).length / 4) → ι) (p : ℕ × Bool × ℤ) :
    antipode k (graphicalValue.letter k κ s t w f (p.1, p.2.1, p.2.2 + 1)) =
      graphicalValue.letter k κ s t w f p := by
  unfold graphicalValue.letter
  by_cases h : p.1 < (Sliced.dartEnds w).length / 4
  · simp only [dif_pos h]
    rw [antipode_antipodePow hκ, show -(p.2.2 + 1) + 1 = -p.2.2 by ring]
  · simp only [dif_neg h]
    exact antipode_one

omit [Fintype ι] in
/-- For a pivotal element `κ`, the antipode of the product of the letters of a list of passages
read backwards, one half-turn later, is the product of the letters of the list. -/
theorem graphicalValue.antipode_prod_reverse (hκ : Hopf.IsPivotalElem k (κ : H))
    (f : Fin ((Sliced.dartEnds w).length / 4) → ι) (l : List (ℕ × Bool × ℤ)) :
    antipode k (((l.map fun q => (q.1, q.2.1, q.2.2 + 1)).reverse.map
        (graphicalValue.letter k κ s t w f)).prod) =
      (l.map (graphicalValue.letter k κ s t w f)).prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.reverse_cons, List.map_append, List.prod_append,
      antipode_mul_antidistrib, ih, List.map_singleton, List.prod_singleton,
      graphicalValue.antipode_letter_succ κ s t w hκ, List.map_cons, List.prod_cons]

/-! ### The laws under which the base points do not matter -/

section Laws

variable (hκ : Hopf.IsPivotalElem k (κ : H))
  (hT : ∀ x y : H, σ (x * y) = σ (y * antipode k (antipode k x)))
  (hD : ∀ x : H, σ (antipode k x) = σ (↑(κ ^ (-2 : ℤ)) * x))

include hκ hT in
/-- If `κ` is a pivotal element and `σ (x y) = σ (y S² x)`, a factor passes from the left to the
right under `σ`, the powers of `κ` around it being recounted. -/
theorem graphicalValue.apply_cyclic (a b c : ℤ) (x y : H) :
    σ (↑(κ ^ a) * x * ↑(κ ^ b) * y * ↑(κ ^ c)) =
      σ (y * ↑(κ ^ (c + a + 1)) * x * ↑(κ ^ (b - 1))) := by
  have e1 : (↑(κ ^ a) : H) * x * ↑(κ ^ b) * y * ↑(κ ^ c) =
      (↑(κ ^ a) * x * ↑(κ ^ b)) * (y * ↑(κ ^ c)) := by simp only [mul_assoc]
  have e2 : y * ↑(κ ^ c) * (↑κ * (↑(κ ^ a) * x * ↑(κ ^ b)) * ↑κ⁻¹) =
      y * ↑(κ ^ (c + a + 1)) * x * ↑(κ ^ (b - 1)) := by
    rw [show c + a + 1 = c + (1 + a) by ring, zpow_add, zpow_add, zpow_one, sub_eq_add_neg,
      zpow_add, zpow_neg_one]
    simp only [Units.val_mul, mul_assoc]
  rw [e1, hT, hκ.antipode_antipode, antipode_pivotal κ hκ, e2]

include hκ hT in
/-- The letters of a component read from another base point.  If `κ` is a pivotal element and
`σ (x y) = σ (y S² x)`, the letters `x` met first on the way up may be met last, the half-turns
being recounted from the new base point, `a` full turns further on a component of rotation
number `W`. -/
theorem graphicalValue.apply_move (W a : ℤ) (x y : H) :
    σ (↑κ⁻¹ * (x * (↑(κ ^ (-a)) * y * ↑(κ ^ a))) * ↑(κ ^ (-W))) =
      σ (↑κ⁻¹ * (y * (↑(κ ^ (-(W - a))) * x * ↑(κ ^ (W - a)))) * ↑(κ ^ (-W))) := by
  have e1 : (↑κ⁻¹ : H) * (x * (↑(κ ^ (-a)) * y * ↑(κ ^ a))) * ↑(κ ^ (-W)) =
      ↑(κ ^ (-1 : ℤ)) * x * ↑(κ ^ (-a)) * y * ↑(κ ^ (a - W)) := by
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
    simp only [Units.val_mul, mul_assoc]
  have e2 : (↑κ⁻¹ : H) * (y * (↑(κ ^ (-(W - a))) * x * ↑(κ ^ (W - a)))) * ↑(κ ^ (-W)) =
      ↑(κ ^ (-1 : ℤ)) * y * ↑(κ ^ (a - W)) * x * ↑(κ ^ (-a)) := by
    have h1 : ((κ ^ (W - a) : Hˣ) : H) * ↑(κ ^ (-W)) = ↑(κ ^ (-a)) := by
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      ring
    rw [show -(W - a) = a - W by ring, zpow_neg_one]
    simp only [mul_assoc, h1]
  have e3 : x * ↑(κ ^ (-a + -1 + 1)) * y * ↑(κ ^ (a - W - 1)) =
      ↑(κ ^ (0 : ℤ)) * x * ↑(κ ^ (-a)) * y * ↑(κ ^ (a - W - 1)) := by
    rw [show -a + -1 + 1 = -a by ring, zpow_zero, Units.val_one, one_mul]
  rw [e1, e2, graphicalValue.apply_cyclic κ σ hκ hT, graphicalValue.apply_cyclic κ σ hκ hT, e3,
    graphicalValue.apply_cyclic κ σ hκ hT]
  rw [show a - W + -1 + 1 = a - W - 1 + 0 + 1 by ring]

include hκ hT hD in
/-- The letters of a component read in the other direction.  If `κ` is a pivotal element,
`σ (x y) = σ (y S² x)` and `σ (S x) = σ (κ⁻² x)`, the value of `σ` at the product of two
stretches of letters is its value at the product of their preimages under the antipode, turned
by `d` full turns and by the rotation number `W`, with the opposite power of `κ`. -/
theorem graphicalValue.apply_reverse (W d : ℤ) (x y : H) :
    σ (↑κ⁻¹ * (↑(κ ^ (-d)) * x * ↑(κ ^ d) * (↑(κ ^ (-(d - W))) * y * ↑(κ ^ (d - W)))) *
        ↑(κ ^ (- -W))) =
      σ (↑κ⁻¹ * (antipode k x * antipode k y) * ↑(κ ^ (-W))) := by
  have e1 : (↑κ⁻¹ : H) * (↑(κ ^ (-d)) * x * ↑(κ ^ d) * (↑(κ ^ (-(d - W))) * y * ↑(κ ^ (d - W)))) *
        ↑(κ ^ (- -W)) = ↑(κ ^ (-1 - d)) * x * ↑(κ ^ W) * y * ↑(κ ^ d) := by
    have h1 : ((κ⁻¹ : Hˣ) : H) * ↑(κ ^ (-d)) = ↑(κ ^ (-1 - d)) := by
      rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add]
      congr 2
    have h2 : ((κ ^ d : Hˣ) : H) * ↑(κ ^ (-(d - W))) = ↑(κ ^ W) := by
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      ring
    have h3 : ((κ ^ (d - W) : Hˣ) : H) * ↑(κ ^ (- -W)) = ↑(κ ^ d) := by
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      ring
    calc (↑κ⁻¹ : H) * (↑(κ ^ (-d)) * x * ↑(κ ^ d) *
          (↑(κ ^ (-(d - W))) * y * ↑(κ ^ (d - W)))) * ↑(κ ^ (- -W))
        = (↑κ⁻¹ * ↑(κ ^ (-d))) * x * (↑(κ ^ d) * ↑(κ ^ (-(d - W)))) * y *
            (↑(κ ^ (d - W)) * ↑(κ ^ (- -W))) := by simp only [mul_assoc]
      _ = _ := by rw [h1, h2, h3]
  have e2 : antipode k (↑(κ ^ (2 : ℤ)) * (↑(κ ^ (-1 - d)) * x * ↑(κ ^ W) * y * ↑(κ ^ d))) =
      ↑(κ ^ (-d)) * antipode k y * ↑(κ ^ (-W)) * antipode k x * ↑(κ ^ (d - 1)) := by
    have h1 : ((κ ^ (- (-1 - d)) : Hˣ) : H) * ↑(κ ^ (-2 : ℤ)) = ↑(κ ^ (d - 1)) := by
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      ring
    simp only [antipode_mul_antidistrib, antipode_zpow hκ, mul_assoc, h1]
  have e3 : (↑(κ ^ (-2 : ℤ)) : H) * (↑(κ ^ (2 : ℤ)) * (↑(κ ^ (-1 - d)) * x * ↑(κ ^ W) * y *
      ↑(κ ^ d))) = ↑(κ ^ (-1 - d)) * x * ↑(κ ^ W) * y * ↑(κ ^ d) := by
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add]
    norm_num
  have e4 : (↑κ⁻¹ : H) * (antipode k x * antipode k y) * ↑(κ ^ (-W)) =
      ↑(κ ^ (-1 : ℤ)) * antipode k x * ↑(κ ^ (0 : ℤ)) * antipode k y * ↑(κ ^ (-W)) := by
    rw [zpow_zero, Units.val_one, mul_one, zpow_neg_one]
    simp only [mul_assoc]
  have e5 : antipode k x * ↑(κ ^ (d - 1 + -d + 1)) * antipode k y * ↑(κ ^ (-W - 1)) =
      ↑(κ ^ (0 : ℤ)) * antipode k x * ↑(κ ^ (0 : ℤ)) * antipode k y * ↑(κ ^ (-W - 1)) := by
    rw [show d - 1 + -d + 1 = 0 by ring, zpow_zero, Units.val_one, one_mul]
  rw [e1, ← e3, ← hD, e2, e4, graphicalValue.apply_cyclic κ σ hκ hT, e5,
    graphicalValue.apply_cyclic κ σ hκ hT, graphicalValue.apply_cyclic κ σ hκ hT]
  rw [show -W - 1 + 0 + 1 = -W + -1 + 1 by ring]

end Laws

/-! ### Base points moved along their components -/

section BasePoints

variable (hκ : Hopf.IsPivotalElem k (κ : H))
  (hT : ∀ x y : H, σ (x * y) = σ (y * antipode k (antipode k x)))
  (hD : ∀ x : H, σ (antipode k x) = σ (↑(κ ^ (-2 : ℤ)) * x))

include hκ hT in
/-- **The base point of a component may be moved along it.**  If `κ` is a pivotal element and
`σ (x y) = σ (y S² x)`, the sum of the graphical calculus does not change when one of the base
points, `g`, is moved to another lower end `g'` of a row that the walk from `g` upwards passes:
a lower end that the component followed downwards from `g'` reaches before it is back. -/
theorem graphicalValue.sum_move_base_point {w : List (List Elementary)}
    {l₁ l₂ : List (ℕ × Bool × ℕ)} {g g' : ℕ × Bool × ℕ}
    (h : closureBracket.IsBasePoints w (l₁ ++ g :: l₂)) (hg' : g'.2.1 = false)
    (hmem : g' ∈ Sliced.orbit w g) :
    graphicalValue.sum σ κ s t w (l₁ ++ g' :: l₂) =
      graphicalValue.sum σ κ s t w (l₁ ++ g :: l₂) := by
  obtain ⟨hw, -, hlow, -, -⟩ := h
  have hgmem : g ∈ l₁ ++ g :: l₂ := by simp
  have hg : Sliced.IsEnd w g := by
    have := (hlow g hgmem).2
    unfold Sliced.IsEnd
    rwa [(hlow g hgmem).1]
  have hgE' : Sliced.IsEnd w g' := (hg.orbit_closed hw).2.1 g' hmem
  obtain ⟨P, Q, a, h1, h2, h3⟩ :=
    hg.exists_passages_of_mem_orbit hw (hlow g hgmem).1 hg' hmem
  unfold graphicalValue.sum
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  congr 2
  rw [graphicalValue.word_eq κ s t hw hgE', graphicalValue.word_eq κ s t hw hg, h1, h2, h3,
    List.map_append, List.map_append, List.prod_append, List.prod_append,
    graphicalValue.prod_map_letter_add_two_mul, graphicalValue.prod_map_letter_add_two_mul]
  exact (graphicalValue.apply_move κ σ hκ hT _ a _ _).symm

include hκ hT hD in
/-- **A component may be followed in the other direction.**  If `κ` is a pivotal element,
`σ (x y) = σ (y S² x)` and `σ (S x) = σ (κ⁻² x)`, the sum of the graphical calculus does not
change when one of the base points, `g`, is replaced by a lower end `g'` of a row that the walk
from `g` upwards passes downwards: the component is then followed from `g'` in the direction in
which it was not followed from `g`. -/
theorem graphicalValue.sum_reverse_direction {w : List (List Elementary)}
    {l₁ l₂ : List (ℕ × Bool × ℕ)} {g g' : ℕ × Bool × ℕ}
    (h : closureBracket.IsBasePoints w (l₁ ++ g :: l₂)) (hg' : g'.2.1 = false)
    (hmem : Sliced.cross g' ∈ Sliced.orbit w g) :
    graphicalValue.sum σ κ s t w (l₁ ++ g' :: l₂) =
      graphicalValue.sum σ κ s t w (l₁ ++ g :: l₂) := by
  obtain ⟨hw, -, hlow, -, -⟩ := h
  have hgmem : g ∈ l₁ ++ g :: l₂ := by simp
  have hg : Sliced.IsEnd w g := by
    have := (hlow g hgmem).2
    unfold Sliced.IsEnd
    rwa [(hlow g hgmem).1]
  have hy : Sliced.IsEnd w (Sliced.cross g') := (hg.orbit_closed hw).2.1 _ hmem
  have hcc : Sliced.cross (Sliced.cross g') = g' := by
    obtain ⟨j, b, a⟩ := g'
    simp only at hg'
    subst hg'
    simp [Sliced.cross]
  have hgE' : Sliced.IsEnd w g' := hcc ▸ hy.cross hw
  obtain ⟨P, Q, d, h1, h2, h3⟩ :=
    hg.exists_passages_of_cross_mem_orbit hw (hlow g hgmem).1 hg' hmem
  have hP : ((P.map fun q => (q.1, q.2.1, q.2.2 + (2 * d + 1))).reverse) =
      ((P.map fun q => (q.1, q.2.1, q.2.2 + 1)).reverse.map fun q =>
        (q.1, q.2.1, q.2.2 + 2 * d)) := by
    rw [List.map_reverse, List.map_map]
    congr 2
    funext q
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    ring
  have hQ : ((Q.map fun q =>
        (q.1, q.2.1, q.2.2 + (2 * d + 1 - 2 * Sliced.whitneyDegree w g))).reverse) =
      ((Q.map fun q => (q.1, q.2.1, q.2.2 + 1)).reverse.map fun q =>
        (q.1, q.2.1, q.2.2 + 2 * (d - Sliced.whitneyDegree w g))) := by
    rw [List.map_reverse, List.map_map]
    congr 2
    funext q
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    ring
  unfold graphicalValue.sum
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  congr 2
  rw [graphicalValue.word_eq κ s t hw hgE', graphicalValue.word_eq κ s t hw hg, h1, h2, h3, hP,
    hQ, List.map_append, List.map_append, List.prod_append, List.prod_append,
    graphicalValue.prod_map_letter_add_two_mul, graphicalValue.prod_map_letter_add_two_mul,
    ← graphicalValue.antipode_prod_reverse κ s t w hκ f P,
    ← graphicalValue.antipode_prod_reverse κ s t w hκ f Q]
  exact graphicalValue.apply_reverse κ σ hκ hT hD _ d _ _

end BasePoints

/-! ### The laws in a unimodular ribbon Hopf algebra -/

section Ribbon

open TensorProduct

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]

/-- In a unimodular ribbon Hopf algebra of finite dimension over a field, the balancing element
`κ = u v⁻¹` and a left integral `σ` satisfy the three laws under which the sum of the graphical
calculus does not depend on the base points: `κ` is a pivotal element, `σ (x y) = σ (y S² x)`
and `σ (S x) = σ (κ⁻² x)`. -/
theorem graphicalValue.laws_of_isRibbonElement {R : H ⊗[k] H} {v : H} {κ : Hˣ}
    (hv : Hopf.IsRibbonElement k R v) (hG : (κ : H) = Hopf.balancingElement k R v)
    (hU : Hopf.IsUnimodular k H) {σ : H →ₗ[k] k} (hσ : Hopf.IsLeftIntegralOn k σ) :
    Hopf.IsPivotalElem k (κ : H) ∧
      (∀ x y : H, σ (x * y) = σ (y * antipode k (antipode k x))) ∧
      ∀ x : H, σ (antipode k x) = σ (↑(κ ^ (-2 : ℤ)) * x) := by
  have hκ : Hopf.IsPivotalElem k (κ : H) := hG ▸ hv.isPivotalElem_balancingElement
  have hT := hσ.mul_comm hU
  have hσ' : Hopf.IsRightIntegralOn k (σ ∘ₗ antipode k) :=
    Hopf.isRightIntegralOn_comp_antipode_iff.2 hσ
  refine ⟨hκ, hT, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := (Hopf.antipode_bijective k H).2 x
  have h := hv.rightIntegralOn_antipode hU hσ' y
  rw [← hG, LinearMap.comp_apply, LinearMap.comp_apply, antipode_mul_antidistrib,
    antipode_mul_antidistrib, antipode_pivotal κ hκ] at h
  rw [h, hT ((κ ^ (-2 : ℤ) : Hˣ) : H) (antipode k y), antipode_zpow hκ, antipode_zpow hκ,
    neg_neg, ← Units.val_mul, show (-2 : ℤ) = -1 + -1 by norm_num, zpow_add, zpow_neg_one]

end Ribbon

end Hennings

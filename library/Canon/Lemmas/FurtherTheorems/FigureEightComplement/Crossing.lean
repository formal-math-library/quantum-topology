/-
The tessellation of hyperbolic 3-space by regular ideal tetrahedra, in integral coordinates.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic

/-!
# Crossing the sides of a regular ideal tetrahedron

The null vectors at the vertices of a regular ideal tetrahedron, normalised to equal pairings, are
a basis of Minkowski space in which the quadratic form is a multiple of `(∑ x)² - ∑ x²`.  Across
the side opposite to the vertex `i` lies the mirror image of the tetrahedron.  Its vertices are
numbered so that the new one is `i + 2` and the order of the other three is kept.

The linear maps `cross i` that express this change of tetrahedra are integral, and they generate a
group that is simply transitive on the tetrahedra of a tessellation.  This file proves that a
product of them that permutes the four vertices is the identity, by counting modulo `4`.

## Main definitions

* `FurtherTheorems.FigureEight.cross`: the crossing of a side.
* `FurtherTheorems.FigureEight.act`: a product of crossings.
* `FurtherTheorems.FigureEight.form`: the quadratic form.

## Main results

* `FurtherTheorems.FigureEight.act_eq_one_of_sum_eq_one`
* `FurtherTheorems.FigureEight.act_eq_one_of_nonneg`
-/

namespace FurtherTheorems.FigureEight

section Ring

variable (R : Type*) [CommRing R]

/-- The coordinates, with respect to the vertices of a tetrahedron, of the point that has the
coordinates `x` with respect to the vertices of its neighbour across the side `i`. -/
def cross (i : Fin 4) : Module.End R (Fin 4 → R) where
  toFun x := ![![-x 2, x 0 + x 2, x 1 + x 2, x 3 + x 2], ![x 0 + x 3, -x 3, x 1 + x 3, x 2 + x 3],
    ![x 1 + x 0, x 2 + x 0, -x 0, x 3 + x 0], ![x 0 + x 1, x 2 + x 1, x 3 + x 1, -x 1]] i
  map_add' x y := by
    ext j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c x := by
    ext j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The coordinates with respect to the first of a chain of neighbouring tetrahedra from those with
respect to the last. -/
def act (w : List (Fin 4)) : Module.End R (Fin 4 → R) := (w.map (cross R)).prod

/-- The chain that leads back. -/
def back (w : List (Fin 4)) : List (Fin 4) := (w.map (· + 2)).reverse

/-- The quadratic form. -/
def form {R : Type*} [CommRing R] (x : Fin 4 → R) : R := (∑ j, x j) ^ 2 - ∑ j, x j ^ 2

@[simp] theorem act_nil : act R [] = 1 := rfl

theorem act_cons (i : Fin 4) (w : List (Fin 4)) : act R (i :: w) = cross R i * act R w := by
  simp [act]

theorem act_append (w w' : List (Fin 4)) : act R (w ++ w') = act R w * act R w' := by
  simp [act]

/-- Crossing a side twice leads back. -/
theorem cross_mul_cross (i : Fin 4) : cross R i * cross R (i + 2) = 1 := by
  ext x j
  fin_cases i <;> fin_cases j <;> simp [cross]

theorem act_mul_back (w : List (Fin 4)) : act R w * act R (back w) = 1 := by
  induction w with
  | nil => simp [back]
  | cons i w ih =>
    have h : back (i :: w) = back w ++ [i + 2] := by simp [back]
    rw [h, act_append, act_cons, act_cons, act_nil, mul_one, mul_assoc, ← mul_assoc (act R w), ih,
      one_mul, cross_mul_cross]

theorem back_back (w : List (Fin 4)) : back (back w) = w := by simp [back]

theorem act_back_mul (w : List (Fin 4)) : act R (back w) * act R w = 1 := by
  simpa [back_back] using act_mul_back R (back w)

variable {R} {S : Type*} [CommRing S] (f : R →+* S)

theorem comp_single (a : Fin 4) : f ∘ (Pi.single a 1 : Fin 4 → R) = Pi.single a 1 := by
  ext j
  by_cases h : j = a <;> simp [h]

/-- The crossings are integral. -/
theorem map_act (w : List (Fin 4)) (x : Fin 4 → R) : act S w (f ∘ x) = f ∘ act R w x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [act_cons, act_cons, Module.End.mul_apply, Module.End.mul_apply, ih]
    ext j
    fin_cases i <;> fin_cases j <;> simp [cross]

theorem sum_cross (i : Fin 4) (x : Fin 4 → R) : ∑ j, cross R i x j = ∑ j, x j + x (i + 2) := by
  fin_cases i <;> simp [cross, Fin.sum_univ_four] <;> ring

theorem form_cross (i : Fin 4) (x : Fin 4 → R) : form (cross R i x) = form x := by
  fin_cases i <;> simp [cross, form, Fin.sum_univ_four] <;> ring

theorem form_act (w : List (Fin 4)) (x : Fin 4 → R) : form (act R w x) = form x := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [act_cons, Module.End.mul_apply, form_cross, ih]

end Ring

/-! ### Vertices modulo 4 -/

/-- The residues modulo `4` of the vertices of the tetrahedra, as numbers in base `4`. -/
def residue : Fin 40 → ℕ :=
  ![1, 4, 16, 64, 117, 213, 87, 93, 46, 178, 226, 43, 58, 202, 163, 172, 232, 139, 142, 184, 146,
    161, 104, 38, 98, 134, 164, 152, 41, 26, 74, 137, 223, 253, 247, 127, 3, 48, 192, 12]

/-- The effect of the crossings on the residues. -/
def move : Fin 4 → Fin 40 → Fin 40 :=
  ![
    ![1, 2, 6, 3, 0, 11, 14, 17, 20, 4, 24, 25, 5, 16, 23, 29, 30, 15, 19, 7, 32, 8, 13, 9, 10, 27,
      12, 34, 18, 35, 22, 26, 36, 21, 31, 28, 39, 33, 38, 37],
    ![0, 2, 3, 7, 8, 1, 15, 18, 9, 22, 4, 14, 10, 5, 28, 29, 6, 31, 27, 30, 16, 11, 33, 20, 32, 19,
      12, 13, 21, 24, 35, 17, 23, 26, 25, 39, 36, 38, 34, 37],
    ![4, 0, 1, 3, 9, 12, 2, 19, 21, 23, 24, 5, 26, 22, 6, 17, 13, 7, 28, 18, 8, 33, 30, 14, 10, 11,
      31, 25, 35, 15, 16, 34, 20, 37, 27, 29, 32, 39, 38, 36],
    ![0, 5, 1, 2, 10, 13, 16, 3, 4, 8, 12, 21, 26, 27, 11, 6, 20, 31, 7, 25, 23, 28, 9, 32, 29, 34,
      33, 18, 14, 15, 19, 17, 24, 22, 38, 30, 36, 39, 37, 35]]

/-- The residues of the edges, from the smaller to the larger vertex: the binary digits of the
number of a residue tell to which residues there is an edge. -/
def edges : Fin 40 → ℕ :=
  ![134488238, 17180592204, 3254829256, 35165995136, 306712587, 277062156294, 750927880,
    553667264512, 9666299013, 35500853273, 17280549413, 280447942980, 300647721219, 154896826402,
    51548041736, 11023691904, 15032683012, 189050389760, 176244795392, 94791369728, 23200194,
    146046517266, 584249790849, 2952856120, 2290096210, 360782516288, 412457369649, 831084584992,
    550331483296, 4364633120, 69359632464, 834330956304, 1238276, 687463474689, 481111902720,
    69810559232, 4858150976, 653132824592, 768802291968, 108984813056]

/-- The vector of a residue. -/
def vector (k : Fin 40) (j : Fin 4) : ZMod 4 := (residue k / 4 ^ (j : ℕ) : ℕ)

theorem cross_vector : ∀ i k, cross _ i (vector k) = vector (move i k) := by decide +kernel

theorem testBit_edges_move :
    ∀ i k l, (edges (move i k)).testBit (move i l) = (edges k).testBit l := by decide +kernel

theorem vector_castLE : ∀ a : Fin 4, vector (a.castLE (by norm_num)) = Pi.single a 1 := by
  decide +kernel

theorem injective_vector : Function.Injective vector := by decide +kernel

theorem testBit_edges :
    ∀ a b : Fin 4, (edges (a.castLE (by norm_num))).testBit (b : ℕ) = decide (a < b) := by
  decide +kernel

theorem exists_residue (w : List (Fin 4)) (a b : Fin 4) :
    ∃ k l : Fin 40, act _ w (Pi.single a 1) = vector k ∧ act _ w (Pi.single b 1) = vector l ∧
      (edges k).testBit l = decide (a < b) := by
  induction w with
  | nil => exact ⟨_, _, (vector_castLE a).symm, (vector_castLE b).symm, testBit_edges a b⟩
  | cons i w ih =>
    obtain ⟨k, l, hk, hl, h⟩ := ih
    refine ⟨move i k, move i l, ?_, ?_, by rw [testBit_edges_move, h]⟩
    · rw [act_cons, Module.End.mul_apply, hk, cross_vector]
    · rw [act_cons, Module.End.mul_apply, hl, cross_vector]

/-- A chain of crossings that maps two vertices to vertices keeps their order. -/
theorem lt_iff_lt_of_act {w : List (Fin 4)} {a b c d : Fin 4}
    (hc : act ℤ w (Pi.single a 1) = Pi.single c 1) (hd : act ℤ w (Pi.single b 1) = Pi.single d 1) :
    c < d ↔ a < b := by
  have hs := comp_single (Int.castRingHom (ZMod 4))
  obtain ⟨k, l, hk, hl, h⟩ := exists_residue w a b
  rw [← hs, map_act, hc, hs, ← vector_castLE] at hk
  rw [← hs, map_act, hd, hs, ← vector_castLE] at hl
  rw [← injective_vector hk, ← injective_vector hl] at h
  have := (testBit_edges c d).symm.trans h
  simpa using this

/-! ### The future -/

section Order

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The crossings keep the future. -/
theorem sum_act_pos {x : Fin 4 → R} (hs : 0 < ∑ j, x j) (hx : 0 ≤ form x) (w : List (Fin 4)) :
    0 < ∑ j, act R w x j := by
  induction w with
  | nil => exact hs
  | cons i w ih =>
    rw [act_cons, Module.End.mul_apply]
    have hf : 0 ≤ form (act R w x) := by rwa [form_act]
    generalize act R w x = y at ih hf
    have hy : y (i + 2) ^ 2 ≤ (∑ j, y j) ^ 2 :=
      (Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ (i + 2))).trans
        (sub_nonneg.1 hf)
    have hle : 0 ≤ ∑ j, y j + y (i + 2) := by
      have := neg_le_of_abs_le (abs_le_of_sq_le_sq hy ih.le)
      linarith
    refine lt_of_le_of_ne (by rwa [sum_cross]) fun h => ?_
    have h0 : ∀ j, cross R i y j = 0 := fun j => by
      have h1 := form_cross i y
      rw [form, ← h, zero_pow two_ne_zero, zero_sub] at h1
      exact pow_eq_zero_iff two_ne_zero |>.1 <| le_antisymm
        ((Finset.single_le_sum (fun j _ => sq_nonneg (cross R i y j)) (Finset.mem_univ j)).trans
          (by linarith)) (sq_nonneg _)
    have h2 : cross R (i + 2) (cross R i y) = y := by
      have := LinearMap.congr_fun (cross_mul_cross R (i + 2)) y
      rwa [add_assoc, show (2 : Fin 4) + 2 = 0 from rfl, add_zero] at this
    rw [← h2, show cross R i y = 0 from funext h0, map_zero] at ih
    simp at ih

/-- The sum of the coordinates of a vertex is positive. -/
theorem one_le_sum_act (w : List (Fin 4)) (a : Fin 4) : 1 ≤ ∑ j, act ℤ w (Pi.single a 1) j :=
  Int.add_one_le_iff.2 <| sum_act_pos (by simp) (by simp [form, Pi.single_apply]) w

/-- An integral null vector whose coordinates add up to one is a vertex. -/
theorem eq_single_of_sum_eq_one {v : Fin 4 → ℤ} (hv : form v = 0) (h : ∑ j, v j = 1) :
    ∃ a, v = Pi.single a 1 := by
  rw [form, h, one_pow, sub_eq_zero] at hv
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra! h'
    simp [h'] at h
  have h1 : 0 < v a ^ 2 := by positivity
  have h0 : ∀ b ≠ a, v b = 0 := fun b hb => by
    have h2 : v a ^ 2 + v b ^ 2 ≤ ∑ j, v j ^ 2 := by
      rw [← Finset.sum_pair (f := fun j => v j ^ 2) hb.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => sq_nonneg _
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  refine ⟨a, funext fun b => ?_⟩
  by_cases hb : b = a
  · subst hb
    rw [Finset.sum_eq_single b (fun j _ hj => h0 j hj) (by simp)] at h
    simp [h]
  · simp [h0 b hb, hb]

/-- A chain of crossings that leads to a tetrahedron with the same vertices does not change the
tetrahedron. -/
theorem act_eq_one_of_sum_eq_one {w : List (Fin 4)}
    (h : ∀ a, ∑ j, act ℤ w (Pi.single a 1) j = 1) : act ℤ w = 1 := by
  choose σ hσ using fun a => eq_single_of_sum_eq_one
    (by rw [form_act]; simp [form, Pi.single_apply]) (h a)
  have hlt : ∀ a b, σ a < σ b ↔ a < b := fun a b => lt_iff_lt_of_act (hσ a) (hσ b)
  have h01 := (hlt 0 1).2 (by decide)
  have h12 := (hlt 1 2).2 (by decide)
  have h23 := (hlt 2 3).2 (by decide)
  have hid : ∀ a, σ a = a := fun a => by
    fin_cases a <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> simp <;> omega
  refine LinearMap.pi_ext' fun a => LinearMap.ext_ring ?_
  simpa [hid] using hσ a

end Order

/-- A real vector is carried to the combination of the vertices with its coordinates. -/
theorem sum_act (w : List (Fin 4)) (x : Fin 4 → ℝ) :
    ∑ j, act ℝ w x j = ∑ a, x a * (∑ j, act ℤ w (Pi.single a 1) j : ℤ) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  simp only [map_sum, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : (Pi.single a (x a) : Fin 4 → ℝ) = x a • ((Int.castRingHom ℝ) ∘ Pi.single a 1) := by
    rw [comp_single, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h1, map_smul, map_act]
  simp [Finset.mul_sum]

/-- The crossings are determined by their effect on integral vectors. -/
theorem act_real_eq_one {w : List (Fin 4)} (h : act ℤ w = 1) : act ℝ w = 1 := by
  refine LinearMap.pi_ext' fun a => LinearMap.ext_ring ?_
  have h1 := map_act (Int.castRingHom ℝ) w (Pi.single a 1)
  rwa [h, Module.End.one_apply, comp_single] at h1

/-- The sum of the coordinates is smallest in a tetrahedron that contains the point. -/
theorem sum_le_sum_act (w : List (Fin 4)) {y : Fin 4 → ℝ} (hy : ∀ j, 0 ≤ y j) :
    ∑ j, y j ≤ ∑ j, act ℝ w y j := by
  rw [sum_act]
  exact Finset.sum_le_sum fun a _ =>
    le_mul_of_one_le_right (hy a) (by exact_mod_cast one_le_sum_act w a)

/-- **Tetrahedra do not overlap.**  If a point with positive coordinates in one tetrahedron lies
in another, the two are equal. -/
theorem act_eq_one_of_nonneg {w : List (Fin 4)} {x : Fin 4 → ℝ} (hx : ∀ j, 0 < x j)
    (h : ∀ j, 0 ≤ act ℝ w x j) : act ℤ w = 1 := by
  have h1 : ∑ j, act ℝ w x j ≤ ∑ j, x j := by
    have := sum_le_sum_act (back w) h
    rwa [← Module.End.mul_apply, act_back_mul, Module.End.one_apply] at this
  rw [sum_act] at h1
  refine act_eq_one_of_sum_eq_one fun a => le_antisymm ?_ (one_le_sum_act w a)
  by_contra! hlt
  refine absurd h1 (not_le.2 (Finset.sum_lt_sum (fun b _ =>
    le_mul_of_one_le_right (hx b).le (by exact_mod_cast one_le_sum_act w b))
    ⟨a, Finset.mem_univ a, lt_mul_of_one_lt_right (hx a) (by exact_mod_cast hlt)⟩))

end FurtherTheorems.FigureEight

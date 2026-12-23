/-
The tessellation of hyperbolic 3-space that two side pairings of a regular ideal tetrahedron
generate.
-/
import Canon.Lemmas.FurtherTheorems.FigureEightComplement.Crossing
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Data.Pi.Interval
import Mathlib.LinearAlgebra.Determinant

/-!
# The tessellation by regular ideal tetrahedra

Every point of hyperbolic space lies in a tetrahedron that is reached from the first by crossing
sides, and if it has the coordinates `y` in one tetrahedron and `y'` in another, then crossing sides
that contain it leads from the first to the second.  A chain of crossings that leads to the point
with the same coordinates does not change the tetrahedron: the chain goes round a side or an edge.

## Main definitions

* `FurtherTheorems.FigureEight.Step`: the gluing of two tetrahedra along their sides.

## Main results

* `FurtherTheorems.FigureEight.exists_act_eq`: the tetrahedra cover hyperbolic space.
* `FurtherTheorems.FigureEight.eqvGen_and_act_eq`: points in several tetrahedra are glued.
* `FurtherTheorems.FigureEight.act_eq_one_of_act_eq`: the action is free.
-/

namespace FurtherTheorems.FigureEight

/-! ### Parity -/

theorem det_cross (i : Fin 4) : LinearMap.det (cross ℤ i) = -1 := by
  rw [← LinearMap.det_toMatrix']
  revert i
  decide +kernel

/-- The determinant of a chain of crossings tells its parity. -/
theorem det_act (w : List (Fin 4)) : LinearMap.det (act ℤ w) = (-1) ^ w.length := by
  induction w with
  | nil => simp
  | cons i w ih => rw [act_cons, map_mul, det_cross, ih, List.length_cons, pow_succ']

theorem even_length {w : List (Fin 4)} (h : act ℤ w = 1) : Even w.length := by
  have := det_act w
  rw [h, map_one] at this
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 this.symm

/-! ### Crossing a side that contains a point -/

/-- The places of the coordinates of a point of the side `i` in the neighbouring tetrahedron. -/
def slide : Fin 4 → Fin 4 → Fin 4 := ![![1, 2, 0, 3], ![0, 2, 3, 1], ![2, 0, 1, 3], ![0, 3, 1, 2]]

theorem cross_of_eq_zero {R : Type*} [CommRing R] {i : Fin 4} {y : Fin 4 → R} (h : y i = 0) :
    cross R (i + 2) y = y ∘ slide i := by
  ext j
  fin_cases i <;> fin_cases j <;> simp_all [cross, slide]

/-- The gluing of two tetrahedra, one for each truth value, along their sides: a point of the side
`i` of one is glued to the point of the side `i + 2` of the other with the same coordinates in the
same order. -/
def Step (p q : Bool × (Fin 4 → ℝ)) : Prop :=
  ∃ i, p.2 i = 0 ∧ q = (!p.1, p.2 ∘ slide i)

/-- A chain of crossings to the tetrahedron in which a point has the coordinates of a given point
with given vanishing coordinates, from a fixed tetrahedron that contains the point. -/
def turn (z : Fin 4 → Bool) : List (Fin 4) :=
  if z 3 then if z 2 then [1, 0] else if z 1 then [0, 0, 1] else [1]
  else if z 2 then if z 1 then [0, 0] else [0] else []

theorem act_turn_slide (z : Fin 4 → Bool) (h : ∃ a b, a ≠ b ∧ z a = false ∧ z b = false) (i : Fin 4)
    (hi : z i = true) : act ℤ (turn (z ∘ slide i)) = act ℤ (turn z) * cross ℤ i := by
  have key : ∀ (z : Fin 4 → Bool) (i a j : Fin 4), (∃ a b, a ≠ b ∧ z a = false ∧ z b = false) →
      z i = true → act ℤ (turn (z ∘ slide i)) (Pi.single a 1) j =
        (act ℤ (turn z) * cross ℤ i) (Pi.single a 1) j := by decide +kernel
  exact LinearMap.pi_ext' fun a => LinearMap.ext_ring (funext fun j => key z i a j h hi)

/-- A point with coordinates that are not negative lies off the vertices, so two of its coordinates
are positive. -/
theorem exists_pos_pos {y : Fin 4 → ℝ} (hy : ∀ j, 0 ≤ y j) (h : 0 < form y) :
    ∃ a b, a ≠ b ∧ 0 < y a ∧ 0 < y b := by
  by_contra! h'
  obtain ⟨a, ha⟩ : ∃ a, 0 < y a := by
    by_contra! h0
    simp [form, fun j => le_antisymm (h0 j) (hy j)] at h
  have h0 : ∀ b ≠ a, y b = 0 := fun b hb => le_antisymm (h' a b hb.symm ha) (hy b)
  rw [form, Finset.sum_eq_single a (fun b _ hb => h0 b hb) (by simp),
    Finset.sum_eq_single a (fun b _ hb => by simp [h0 b hb]) (by simp), sub_self] at h
  exact lt_irrefl _ h

/-- The centres of the tetrahedra are integral. -/
theorem act_one (w : List (Fin 4)) : act ℝ w 1 = fun j => (act ℤ w 1 j : ℝ) := by
  rw [← show (Int.castRingHom ℝ) ∘ (1 : Fin 4 → ℤ) = 1 from funext fun _ => Int.cast_one, map_act]
  rfl

/-- The sides that contain a point. -/
noncomputable def zeros (y : Fin 4 → ℝ) (j : Fin 4) : Bool := decide (y j = 0)

/-- **Tetrahedra with a common point.**  Crossing sides that contain a point leads from one
tetrahedron that contains it to any other. -/
theorem eqvGen_and_act_eq {w : List (Fin 4)} {y y' : Fin 4 → ℝ} (hy : ∀ j, 0 ≤ y j)
    (hy' : ∀ j, 0 ≤ y' j) (hf : 0 < form y) (h : act ℝ w y' = y) (t : Bool) :
    Relation.EqvGen Step (t, y) (xor t (decide (Odd w.length)), y') ∧
      act ℤ (turn (zeros y)) * act ℤ w = act ℤ (turn (zeros y')) := by
  have hpos : ∀ w, 0 < ∑ j, act ℤ w 1 j := sum_act_pos (by simp) (by simp [form])
  induction hn : (∑ j, act ℤ w 1 j).toNat using Nat.strong_induction_on generalizing w y t with
  | _ n ih =>
  by_cases hc : ∃ i, y i = 0 ∧ act ℤ w 1 i < 0
  · obtain ⟨i, hi, hlt⟩ := hc
    have hyi := cross_of_eq_zero hi
    have hsum : ∑ j, act ℤ ((i + 2) :: w) 1 j = ∑ j, act ℤ w 1 j + act ℤ w 1 i := by
      rw [act_cons, Module.End.mul_apply, sum_cross, add_assoc i, show (2 : Fin 4) + 2 = 0 from rfl,
        add_zero]
    obtain ⟨h1, h2⟩ := ih _ (by rw [← hn, hsum]; have := hpos w; omega)
      (w := (i + 2) :: w) (y := y ∘ slide i) (fun j => hy _) (by rw [← hyi, form_cross]; exact hf)
      (by rw [act_cons, Module.End.mul_apply, h, hyi]) (!t) rfl
    constructor
    · have hx : xor t (decide (Odd w.length)) =
          xor (!t) (decide (Odd ((i + 2) :: w).length)) := by
        cases t <;> simp [Nat.odd_add_one, -Nat.not_odd_iff_even]
      exact .trans _ _ _ (.rel _ _ ⟨i, hi, rfl⟩) (hx ▸ h1)
    · rw [← h2, show zeros (y ∘ slide i) = zeros y ∘ slide i from rfl, act_turn_slide, act_cons,
        mul_assoc, ← mul_assoc (cross ℤ i), cross_mul_cross, one_mul]
      · obtain ⟨a, b, hab, ha, hb⟩ := exists_pos_pos hy hf
        exact ⟨a, b, hab, by simp [zeros, ha.ne'], by simp [zeros, hb.ne']⟩
      · simp [zeros, hi]
  · push Not at hc
    obtain ⟨ε, hε, hεy⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ j, 0 ≤ y j + ε * act ℤ w 1 j := by
      have h1 : ∀ j, ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 ≤ y j + ε * act ℤ w 1 j := fun j => by
        rcases (hy j).eq_or_lt with h0 | h0
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          rw [← h0, zero_add]
          exact mul_nonneg hε.le (by exact_mod_cast hc j h0.symm)
        · have h2 : Filter.Tendsto (fun ε : ℝ => y j + ε * act ℤ w 1 j) (nhds 0) (nhds (y j)) := by
            have : Continuous fun ε : ℝ => y j + ε * act ℤ w 1 j := by fun_prop
            simpa using this.tendsto 0
          exact nhdsWithin_le_nhds ((h2.eventually (lt_mem_nhds h0)).mono fun _ => le_of_lt)
      obtain ⟨ε, h2, h3⟩ := ((Filter.eventually_all.2 h1).and self_mem_nhdsWithin).exists
      exact ⟨ε, h3, h2⟩
    have h1 : act ℤ w = 1 := act_eq_one_of_nonneg (x := y' + ε • 1)
      (fun j => by simpa using add_pos_of_nonneg_of_pos (hy' j) hε) fun j => by
        rw [map_add, map_smul, h, act_one]
        exact hεy j
    have h2 : y' = y := by rw [← h, act_real_eq_one h1, Module.End.one_apply]
    rw [h1, mul_one, h2, decide_eq_false (Nat.not_odd_iff_even.2 (even_length h1)), Bool.xor_false]
    exact ⟨.refl _, rfl⟩

/-! ### The tetrahedra cover hyperbolic space -/

/-- There are finitely many integral vectors of the future with bounded sum. -/
theorem finite_future (C : ℝ) :
    {v : Fin 4 → ℤ | 0 < ∑ j, v j ∧ 0 ≤ form v ∧ (∑ j, v j : ℤ) ≤ C}.Finite := by
  refine (Set.finite_Icc (fun _ : Fin 4 => -⌈C⌉) fun _ => ⌈C⌉).subset fun v ⟨hs, hf, hC⟩ => ?_
  have hC' : ∑ j, v j ≤ ⌈C⌉ := by exact_mod_cast hC.trans (Int.le_ceil C)
  have h : ∀ j, |v j| ≤ ∑ j, v j := fun j => abs_le_of_sq_le_sq
    ((Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ j)).trans
      (sub_nonneg.1 hf)) hs.le
  exact ⟨fun j => (abs_le.1 ((h j).trans hC')).1, fun j => (abs_le.1 ((h j).trans hC')).2⟩

/-- The pairing with the centre of a tetrahedron is the sum of the coordinates there. -/
theorem sum_act_back (w : List (Fin 4)) (x : Fin 4 → ℝ) :
    3 * ∑ j, act ℝ (back w) x j =
      (∑ j, x j) * ∑ j, act ℝ w 1 j - ∑ j, x j * act ℝ w 1 j := by
  have key : ∀ (w : List (Fin 4)) (x y : Fin 4 → ℝ),
      (∑ j, act ℝ w x j) * (∑ j, act ℝ w y j) - ∑ j, act ℝ w x j * act ℝ w y j =
        (∑ j, x j) * (∑ j, y j) - ∑ j, x j * y j := fun w x y => by
    have h1 := form_act w (x + y)
    have h2 := form_act w x
    have h3 := form_act w y
    simp only [map_add, form, Fin.sum_univ_four, Pi.add_apply] at h1 h2 h3 ⊢
    linear_combination (h1 - h2 - h3) / 2
  have h := key w (act ℝ (back w) x) 1
  rw [← Module.End.mul_apply, act_mul_back, Module.End.one_apply] at h
  rw [h]
  simp [Fin.sum_univ_four]
  ring

/-- **The tetrahedra cover hyperbolic space.** -/
theorem exists_act_eq {x : Fin 4 → ℝ} (hs : 0 < ∑ j, x j) (hx : 0 < form x) :
    ∃ (w : List (Fin 4)) (y : Fin 4 → ℝ), (∀ j, 0 ≤ y j) ∧ act ℝ w y = x := by
  set g : (Fin 4 → ℤ) → ℝ := fun v => (∑ j, x j) * ∑ j, (v j : ℝ) - ∑ j, x j * v j with hg
  have hgw : ∀ w, g (act ℤ w 1) = 3 * ∑ j, act ℝ (back w) x j := fun w => by
    rw [sum_act_back, act_one]
  set r := √(∑ j, x j ^ 2) with hr
  have hr0 : ∑ j, x j ^ 2 = r ^ 2 := (Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)).symm
  have hrs : r < ∑ j, x j := by
    rw [hr, Real.sqrt_lt' hs]
    exact sub_pos.1 hx
  let S : Set (Fin 4 → ℤ) := {v | ∃ w, act ℤ w 1 = v ∧ ∑ j, act ℝ (back w) x j ≤ ∑ j, x j}
  have hS : S.Finite := by
    refine (finite_future (3 * (∑ j, x j) / (∑ j, x j - r))).subset ?_
    rintro v ⟨w, rfl, hw⟩
    have h1 : 0 < ∑ j, act ℤ w 1 j := sum_act_pos (by simp) (by simp [form]) w
    have h2 : form (act ℤ w 1) = 12 := by rw [form_act]; simp [form]
    refine ⟨h1, by rw [h2]; norm_num, ?_⟩
    have h3 := hgw w
    generalize act ℤ w 1 = v at h1 h2 h3
    have h1' : (0 : ℝ) < ∑ j, (v j : ℝ) := by exact_mod_cast h1
    have h4 : ∑ j, (v j : ℝ) ^ 2 ≤ (∑ j, (v j : ℝ)) ^ 2 := by
      have : (∑ j, v j) ^ 2 - ∑ j, v j ^ 2 = 12 := h2
      have h5 : ∑ j, v j ^ 2 ≤ (∑ j, v j) ^ 2 := by linarith
      exact_mod_cast h5
    have h5 : ∑ j, x j * v j ≤ r * ∑ j, (v j : ℝ) := by
      refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
      calc (∑ j, x j * v j) ^ 2 ≤ (∑ j, x j ^ 2) * ∑ j, (v j : ℝ) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ r ^ 2 * (∑ j, (v j : ℝ)) ^ 2 := by rw [hr0]; gcongr
        _ = _ := by ring
    rw [le_div_iff₀ (sub_pos.2 hrs)]
    push_cast
    simp only [hg] at h3
    nlinarith
  obtain ⟨_, ⟨w, rfl, hw⟩, hmin⟩ := Set.exists_min_image S g hS ⟨1, [], rfl, le_rfl⟩
  refine ⟨w, act ℝ (back w) x, fun i => ?_, by
    rw [← Module.End.mul_apply, act_mul_back, Module.End.one_apply]⟩
  by_contra! hi
  have hsum : ∑ j, act ℝ (back (w ++ [i])) x j =
      ∑ j, act ℝ (back w) x j + act ℝ (back w) x i := by
    have : back (w ++ [i]) = (i + 2) :: back w := by simp [back]
    rw [this, act_cons, Module.End.mul_apply, sum_cross, add_assoc i,
      show (2 : Fin 4) + 2 = 0 from rfl, add_zero]
  have := hmin _ ⟨w ++ [i], rfl, by linarith⟩
  rw [hgw, hgw, hsum] at this
  linarith

/-- **The action is free**: a chain of crossings that fixes a point leads to the same
tetrahedron. -/
theorem act_eq_one_of_act_eq {w : List (Fin 4)} {x : Fin 4 → ℝ} (hs : 0 < ∑ j, x j)
    (hx : 0 < form x) (h : act ℝ w x = x) : act ℤ w = 1 := by
  obtain ⟨u, y, hy, rfl⟩ := exists_act_eq hs hx
  rw [form_act] at hx
  have h1 : act ℝ (back u ++ (w ++ u)) y = y := by
    rw [act_append, act_append, Module.End.mul_apply, Module.End.mul_apply, h,
      ← Module.End.mul_apply, act_back_mul, Module.End.one_apply]
  have h2 := (eqvGen_and_act_eq hy hy hx h1 true).2
  have h3 : act ℤ (back u ++ (w ++ u)) = 1 := by
    have := congrArg (act ℤ (back (turn (zeros y))) * ·) h2
    simpa [← mul_assoc, act_back_mul] using this
  rw [act_append, act_append] at h3
  have h4 := congrArg (fun z => act ℤ u * z * act ℤ (back u)) h3
  simpa [← mul_assoc, act_mul_back, mul_assoc _ (act ℤ u) (act ℤ (back u))] using h4

end FurtherTheorems.FigureEight

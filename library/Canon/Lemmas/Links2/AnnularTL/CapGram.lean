/-
Inner products of the vectors that one cup around a lowest weight vector gives.
-/
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.NextWeight

/-!
# Gluing a cap with a reflected cap

A cap glued with its own reflection gives the radial diagram and one circle.  Glued with the
reflection of the neighbouring cap it gives a rotation: the radial diagram, except that the last cap
glued with the reflection of the first one gives the rotation by two marked points.

## Main results

* `AnnularTL.Diagram.capAt_comp_adjoint_self`, `AnnularTL.Diagram.circles_capAt_self_eq`.
* `AnnularTL.Diagram.capAt_comp_adjoint_succ`.
-/

namespace AnnularTL.Diagram

variable {n : ℕ}

/-- The inner point numbered `i + 2 + t + a (n + 2)` of a cap is joined to the outer point numbered
`i + t + a n`. -/
theorem capAt_arc_of_pos {i a t : ℤ} {u : Point (n + 2)} {v : Point n} (ht : 0 ≤ t) (htn : t < n)
    (hu : u.pos = i + 2 + t + a * (n + 2)) (hv : v.pos = i + t + a * n) :
    (capAt n i).arc (Sum.inl u) = Sum.inr v := by
  lift t to ℕ using ht
  have hlt : t < n := by exact_mod_cast htn
  have hw : u.shift (n - i) = (a + 1, ⟨t, by omega⟩) := Point.pos_injective (by
    rw [Point.pos_shift, hu]
    simp only [Point.pos]
    push_cast
    ring)
  show (((lastCap n).shiftOuter (n - i)).arc (Sum.inl (u.shift (n - i)))).shiftInner _ = _
  rw [shiftOuter_arc, hw]
  simp [lastCap, Boundary.shiftInner, hlt]
  refine Point.pos_injective ?_
  rw [Point.pos_shift, hv]
  simp only [Point.pos]
  ring

/-- A lifted point with a given number. -/
theorem exists_pos_eq (hn : 0 < n) (c : ℤ) : ∃ u : Point n, u.pos = c :=
  ⟨Point.shift c (0, ⟨0, hn⟩), by rw [Point.pos_shift]; simp [Point.pos]⟩

open Gluing in
/-- The curve through an inner point of a cap glued with a reflected cap, if it meets none of the
two arcs. -/
theorem capAt_comp_adjoint_arc {i j : ℤ} {v w : Point n} {u : Point (n + 2)}
    (hj : (capAt n j).arc (Sum.inl u) = Sum.inr v) (hi : (capAt n i).arc (Sum.inl u) = Sum.inr w) :
    ((capAt n i).comp (capAt n j).adjoint).arc (Sum.inl v) = Sum.inr w := by
  have hj' : (capAt n j).arc (Sum.inr v) = Sum.inl u := by rw [← hj, (capAt n j).arc_arc]
  refine (eq_arc_of_walk (k := 1) ?_).symm
  have hs : start (capAt n i) (capAt n j).adjoint (Sum.inl v) = Sum.inr (u, true) := by
    simp [start, Diagram.adjoint, hj']
  rw [hs, walk_succ', walk_zero]
  simp [step, hi]

/-- A cap glued with its reflection is the radial diagram. -/
theorem capAt_comp_adjoint_self (hn : 0 < n) (i : ℤ) :
    (capAt n i).comp (capAt n i).adjoint = Diagram.id n := by
  have harc : ∀ v : Point n, ((capAt n i).comp (capAt n i).adjoint).arc (Sum.inl v) = Sum.inr v := by
    intro v
    obtain ⟨u, -, hu⟩ := exists_capAt_arc_inr i v
    have hu' : (capAt n i).arc (Sum.inl u) = Sum.inr v := by rw [← hu, (capAt n i).arc_arc]
    exact capAt_comp_adjoint_arc hu' hu'
  obtain ⟨c, hc⟩ := exists_eq_rotation _ hn ((throughCount_eq_iff _).2 fun v => by rw [harc v]; rfl)
  have h0 := harc (0, ⟨0, hn⟩)
  rw [hc] at h0
  have h1 : (Point.shift c (0, ⟨0, hn⟩) : Point n) = (0, ⟨0, hn⟩) := Sum.inr.inj h0
  have h2 := congrArg Point.pos h1
  rw [Point.pos_shift] at h2
  rw [hc, show c = 0 by omega, rotation_zero]

/-- A cap glued with the reflection of the next cap is a rotation: the radial diagram, up to the
turns by which the position of the next cap is written. -/
theorem capAt_comp_adjoint_succ (hn : 2 ≤ n) {i j : ℤ} (m : ℤ) (hj : j = i + 1 + m * (n + 2)) :
    (capAt n i).comp (capAt n j).adjoint = rotation n (-2 * m) := by
  set D := (capAt n i).comp (capAt n j).adjoint with hD
  have hn0 : (0 : ℤ) < n := by omega
  -- all points but the last one of a period
  have harc : ∀ (v w : Point n) (a t : ℤ), 0 ≤ t → t + 1 < n → v.pos = j + t + a * n →
      w.pos = i + (t + 1) + (a + m) * n → D.arc (Sum.inl v) = Sum.inr w := by
    intro v w a t ht htn hv hw
    obtain ⟨u, hu⟩ := exists_pos_eq (n := n + 2) (by omega) (j + 2 + t + a * (n + 2))
    exact capAt_comp_adjoint_arc (capAt_arc_of_pos ht (by omega) hu hv)
      (capAt_arc_of_pos (t := t + 1) (a := a + m) (by omega) htn (by rw [hu, hj]; ring) hw)
  have hsplit : ∀ v : Point n, ∃ a t : ℤ, 0 ≤ t ∧ t < n ∧ v.pos = j + t + a * n := fun v =>
    ⟨(v.pos - j) / n, (v.pos - j) % n, Int.emod_nonneg _ hn0.ne', Int.emod_lt_of_pos _ hn0, by
      linarith [Int.ediv_mul_add_emod (v.pos - j) n]⟩
  have hright : ∀ v : Point n, (D.arc (Sum.inl v)).isRight := by
    intro v
    by_contra hv
    obtain ⟨v', hv'⟩ : ∃ v', D.arc (Sum.inl v) = Sum.inl v' := by
      rcases h : D.arc (Sum.inl v) with x | x
      · exact ⟨x, rfl⟩
      · exact absurd (by rw [h]; rfl) hv
    have hv'' : D.arc (Sum.inl v') = Sum.inl v := by rw [← hv', D.arc_arc]
    -- both ends are last points of a period
    have hlast : ∀ x y : Point n, D.arc (Sum.inl x) = Sum.inl y → ∃ a, x.pos = j + (n - 1) + a * n := by
      intro x y hxy
      obtain ⟨a, t, ht, htn, hx⟩ := hsplit x
      rcases lt_or_ge (t + 1) n with h | h
      · obtain ⟨w, hw⟩ := exists_pos_eq (n := n) (by omega) (i + (t + 1) + (a + m) * n)
        rw [harc x w a t ht h hx hw] at hxy
        exact absurd hxy nofun
      · exact ⟨a, by rw [hx, show t = n - 1 by omega]⟩
    obtain ⟨a, ha⟩ := hlast v v' hv'
    obtain ⟨a', ha'⟩ := hlast v' v hv''
    have htr : v' = v.translate (a' - a) := Point.pos_injective (by
      rw [Point.pos_translate, ha, ha']; ring)
    have h1 := D.arc_translate (a' - a) (Sum.inl v)
    rw [hv', show Boundary.translate (a' - a) (Sum.inl v : Boundary n n) = Sum.inl v' by rw [htr]; rfl, hv''] at h1
    have h2 : v = v'.translate (a' - a) := Sum.inl.inj h1
    have h3 := congrArg Point.pos h2
    rw [Point.pos_translate, htr, Point.pos_translate] at h3
    have h4 : (a' - a) * n = 0 := by linarith
    have h5 : a' - a = 0 := (mul_eq_zero.1 h4).resolve_right hn0.ne'
    refine D.arc_ne (Sum.inl v) ?_
    rw [hv', htr, h5]
    simp [Point.translate]
  obtain ⟨c, hc⟩ := exists_eq_rotation D (by omega) ((throughCount_eq_iff _).2 hright)
  obtain ⟨v, hv⟩ := exists_pos_eq (n := n) (by omega) j
  obtain ⟨w, hw⟩ := exists_pos_eq (n := n) (by omega) (i + 1 + m * n)
  have h0 := harc v w 0 0 le_rfl (by omega) (by rw [hv]; ring) (by rw [hw]; ring)
  rw [hc] at h0
  have h1 : v.shift c = w := Sum.inr.inj h0
  have h2 := congrArg Point.pos h1
  rw [Point.pos_shift, hv, hw, hj] at h2
  rw [hc, show c = -2 * m by linarith]

/-- The place of a lifted point determines the point of the circle. -/
theorem eq_of_capPlace_eq {i : ℤ} {x y : Point (n + 2)} (h : capPlace i x = capPlace i y) :
    x.2 = y.2 := by
  have h1 := Int.emod_emod_of_dvd (x.pos - i) (dvd_refl ((n + 2 : ℕ) : ℤ))
  have h2 : (x.pos - y.pos) % ((n + 2 : ℕ) : ℤ) = 0 := by
    rw [show x.pos - y.pos = x.pos - i - (y.pos - i) by ring]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h
  simp only [Point.pos] at h2
  have h3 : ((x.2 : ℕ) : ℤ) % ((n + 2 : ℕ) : ℤ) = ((y.2 : ℕ) : ℤ) % ((n + 2 : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← h2,
      show x.1 * ((n + 2 : ℕ) : ℤ) + (x.2 : ℕ) - (y.1 * ((n + 2 : ℕ) : ℤ) + (y.2 : ℕ)) =
        ((x.2 : ℕ) : ℤ) - (y.2 : ℕ) + (x.1 - y.1) * ((n + 2 : ℕ) : ℤ) by ring,
      Int.add_mul_emod_self_right]
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h3
  exact Fin.ext (by exact_mod_cast h3)

open Gluing in
/-- A cap glued with its reflection creates one circle. -/
theorem circles_capAt_self_eq (i : ℤ) : (capAt n i).circles (capAt n i).adjoint = 1 := by
  refine le_antisymm ?_ (circles_capAt_self i)
  show contractibleCircles _ _ ≤ 1
  refine Finset.card_le_one.2 fun l hl l' hl' => ?_
  rw [Finset.mem_filter] at hl hl'
  -- only the two points of the arc lie on a circle
  have hplace : ∀ l : Fin (n + 2), IsClosedAt (capAt n i) (capAt n i).adjoint l →
      capPlace i ((0 : ℤ), l) = 0 ∨ capPlace i ((0 : ℤ), l) = 1 := by
    intro l hl
    rcases capPlace_cases i ((0 : ℤ), l) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨y, hy⟩ := Sum.isLeft_iff.1 (step_true_of_two_le i i h)
      rw [IsClosedAt, show 2 * (n + 2) = 2 * n + 3 + 1 by ring, walk_succ', hy, walk_inl] at hl
      exact absurd hl nofun
  -- the first of them is the one with the smaller number
  have hshift : ∀ (l l' : Fin (n + 2)) (e : ℤ), IsFirstAt (capAt n i) (capAt n i).adjoint l →
      step (capAt n i) (capAt n i).adjoint (((0 : ℤ), l), true) =
        Sum.inr (Point.shift e ((0 : ℤ), l), false) →
      capPlace i (Point.shift e ((0 : ℤ), l)) = capPlace i ((0 : ℤ), l') → l ≤ l' := by
    intro l l' e h1 h2 h3
    have h4 := h1 ⟨1, by omega⟩
    rw [show ((⟨1, by omega⟩ : Fin (2 * (n + 2))) : ℕ) = 0 + 1 from rfl, walk_succ', h2, walk_zero] at h4
    have h5 : l ≤ (Point.shift e ((0 : ℤ), l)).2 := h4
    exact h5.trans_eq (eq_of_capPlace_eq h3)
  have hval : ∀ (l : Fin (n + 2)), (capPlace i ((0 : ℤ), l) = 0 →
        capPlace i (Point.shift 1 ((0 : ℤ), l)) = 1) ∧ (capPlace i ((0 : ℤ), l) = 1 →
        capPlace i (Point.shift (-1) ((0 : ℤ), l)) = 0) := by
    intro l
    constructor <;> intro h <;> simp only [capPlace, Point.pos_shift] at h ⊢
    · rw [show ∀ a : ℤ, a + 1 - i = a - i + 1 from fun a => by ring, Int.add_emod, h, zero_add,
        Int.emod_emod, Int.emod_eq_of_lt (by omega) (by omega)]
    · rw [show ∀ a : ℤ, a + -1 - i = a - i - 1 from fun a => by ring, Int.sub_emod, h,
        Int.emod_eq_of_lt (a := 1) (by omega) (by omega), sub_self, Int.zero_emod]
  rcases hplace l hl.2.1 with h | h <;> rcases hplace l' hl'.2.1 with h' | h'
  · exact eq_of_capPlace_eq (x := ((0 : ℤ), l)) (y := ((0 : ℤ), l')) (h.trans h'.symm)
  · exact le_antisymm
      (hshift l l' 1 hl.2.2.2 ((step_true_curve i i).1 h) (((hval l).1 h).trans h'.symm))
      (hshift l' l (-1) hl'.2.2.2 ((step_true_curve i i).2 h') (((hval l').2 h').trans h.symm))
  · exact le_antisymm
      (hshift l l' (-1) hl.2.2.2 ((step_true_curve i i).2 h) (((hval l).2 h).trans h'.symm))
      (hshift l' l 1 hl'.2.2.2 ((step_true_curve i i).1 h') (((hval l').1 h').trans h.symm))
  · exact eq_of_capPlace_eq (x := ((0 : ℤ), l)) (y := ((0 : ℤ), l')) (h.trans h'.symm)

end AnnularTL.Diagram

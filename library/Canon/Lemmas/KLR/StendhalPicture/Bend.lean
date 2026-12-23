import Canon.Lemmas.KLR.StendhalPicture.Glue

/-!
# Curves with one bend

Straight segments from the bottom of the strip to its middle and from there to the top. When
neighbouring strands meet in the middle and the others keep their order, the curves make a diagram
in which all crossings are at the middle height.
-/

universe u

open scoped Topology

namespace KLR.StendhalPicture

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The middle height. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The curve from `x` at the bottom over `m` in the middle to `x'` at the top. -/
noncomputable def bend (x m x' : ℝ) : C(unitInterval, ℝ) where
  toFun y := (1 - min (2 * (y : ℝ)) 1) * x + (min (2 * (y : ℝ)) 1 - max (2 * (y : ℝ) - 1) 0) * m +
    max (2 * (y : ℝ) - 1) 0 * x'
  continuous_toFun := by fun_prop

variable {x m x' z n z' : ℝ}

theorem bend_of_le {y : unitInterval} (h : y ≤ half) :
    bend x m x' y = (1 - 2 * y) * x + 2 * y * m := by
  have h' : (y : ℝ) ≤ 1 / 2 := h
  simp only [bend, ContinuousMap.coe_mk]
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  ring

theorem bend_of_ge {y : unitInterval} (h : half ≤ y) :
    bend x m x' y = (2 - 2 * y) * m + (2 * y - 1) * x' := by
  have h' : 1 / 2 ≤ (y : ℝ) := h
  simp only [bend, ContinuousMap.coe_mk]
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  ring

theorem bend_zero : bend x m x' 0 = x := by
  rw [bend_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  norm_num

theorem bend_one : bend x m x' 1 = x' := by
  rw [bend_of_ge (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
  norm_num

theorem bend_half : bend x m x' half = m := by
  rw [bend_of_le le_rfl]
  norm_num [half]

/-- Curves in the same order at the bottom, in the middle and at the top are in this order. -/
theorem bend_lt_bend (h0 : x < z) (hm : m < n) (h1 : x' < z') (y : unitInterval) :
    bend x m x' y < bend z n z' y := by
  have hy0 := y.2.1
  have hy1 := y.2.2
  rcases le_total y half with h | h
  · rw [bend_of_le h, bend_of_le h]
    have h' : (y : ℝ) ≤ 1 / 2 := h
    rcases hy0.eq_or_lt with e | e
    · rw [← e]; linarith
    · have := mul_lt_mul_of_pos_left hm (show 0 < 2 * (y : ℝ) by linarith)
      have := mul_le_mul_of_nonneg_left h0.le (show 0 ≤ 1 - 2 * (y : ℝ) by linarith)
      linarith
  · rw [bend_of_ge h, bend_of_ge h]
    have h' : 1 / 2 ≤ (y : ℝ) := h
    rcases hy1.eq_or_lt with e | e
    · rw [e]; linarith
    · have := mul_lt_mul_of_pos_left hm (show 0 < 2 - 2 * (y : ℝ) by linarith)
      have := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ 2 * (y : ℝ) - 1 by linarith)
      linarith

/-- Below the middle, curves that meet in the middle are in the order of the bottom. -/
theorem bend_lt_bend_of_lt {y : unitInterval} (h : y < half) (h0 : x < z) :
    bend x m x' y < bend z m z' y := by
  rw [bend_of_le h.le, bend_of_le h.le]
  have h' : (y : ℝ) < 1 / 2 := h
  have := mul_lt_mul_of_pos_left h0 (show 0 < 1 - 2 * (y : ℝ) by linarith)
  linarith

/-- Above the middle, curves that meet in the middle are in the order of the top. -/
theorem bend_lt_bend_of_gt {y : unitInterval} (h : half < y) (h1 : x' < z') :
    bend x m x' y < bend z m z' y := by
  rw [bend_of_ge h.le, bend_of_ge h.le]
  have h' : 1 / 2 < (y : ℝ) := h
  have := mul_lt_mul_of_pos_left h1 (show 0 < 2 * (y : ℝ) - 1 by linarith)
  linarith

/-- Curves that meet in the middle and change their order cross there. -/
theorem crosses_bend (h0 : x < z) (h1 : z' < x') : Crosses (bend x m x') (bend z m z') half :=
  ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num,
    Or.inl ⟨by filter_upwards [self_mem_nhdsWithin] with y hy using bend_lt_bend_of_lt hy h0,
      by filter_upwards [self_mem_nhdsWithin] with y hy using bend_lt_bend_of_gt hy h1⟩⟩

theorem Crosses.symm {f g : C(unitInterval, ℝ)} {y : unitInterval} (h : Crosses f g y) :
    Crosses g f y := ⟨h.1, h.2.1, h.2.2.symm⟩

/-- The strands `s` and `q s` change places on the way from the positions `x` to the positions
`x'`, and no other strands do. -/
structure Pairing (q : Equiv.Perm (Strand l ν)) (x x' : Strand l ν → ℝ) : Prop where
  /-- Partners are partners of each other. -/
  involutive : Function.Involutive q
  /-- Two red strands are never partners. -/
  not_red : ∀ m m' : Fin l, q (Sum.inl m) = Sum.inl m' → m' = m
  /-- Different strands have different positions. -/
  injective : Function.Injective x
  /-- Partners change their order. -/
  lt_iff_of_eq : ∀ s, q s ≠ s → (x s < x (q s) ↔ x' (q s) < x' s)
  /-- The other strands keep their order. -/
  lt_iff_of_ne : ∀ s t, t ≠ q s → (x s < x t ↔ x' s < x' t)
  /-- No strand stands between partners. -/
  lt_iff_lt : ∀ s t, t ≠ s → t ≠ q s → (x s < x t ↔ x (q s) < x t)

namespace Pairing

variable {q : Equiv.Perm (Strand l ν)} {x x' : Strand l ν → ℝ} (h : Pairing q x x')

/-- The position in the middle: partners meet. -/
noncomputable def mid (q : Equiv.Perm (Strand l ν)) (x x' : Strand l ν → ℝ) (s : Strand l ν) : ℝ :=
  (x s + x' s + x (q s) + x' (q s)) / 4

/-- The curves with one bend on which partners cross in the middle. -/
noncomputable def curve (q : Equiv.Perm (Strand l ν)) (x x' : Strand l ν → ℝ) (s : Strand l ν) :
    C(unitInterval, ℝ) := bend (x s) (mid q x x' s) (x' s)

include h

theorem mid_apply (s : Strand l ν) : mid q x x' (q s) = mid q x x' s := by
  rw [mid, mid, h.involutive s]; ring

theorem mid_lt_mid {s t : Strand l ν} (hst : t ≠ q s) (hx : x s < x t) :
    mid q x x' s < mid q x x' t := by
  have hts : t ≠ s := fun e => hx.ne' (by rw [e])
  have hqt : s ≠ q t := fun e => hst (by rw [e, h.involutive])
  have h1 : x (q s) < x t := (h.lt_iff_lt s t hts hst).1 hx
  have key : ∀ {u v}, v ≠ q u → v ≠ u → x u < x v → x u < x (q v) := fun {u v} hv hvu huv => by
    have hu : u ≠ q v := fun e => hv (by rw [e, h.involutive])
    exact (lt_or_gt_of_ne (h.injective.ne hu)).resolve_right fun h3 =>
      lt_asymm huv ((h.lt_iff_lt v u hvu.symm hu).2 h3)
  have h2 : x s < x (q t) := key hst hts hx
  have h3 : x (q s) < x (q t) := key (by rwa [h.involutive]) hst h1
  have e1 := (h.lt_iff_of_ne s t hst).1 hx
  have e2 := (h.lt_iff_of_ne (q s) (q t) (by rw [h.involutive]; exact hqt.symm)).1 h3
  rw [mid, mid]
  linarith

/-- Strands that are not partners do not meet. -/
theorem curve_lt_curve {s t : Strand l ν} (hst : t ≠ q s) (hx : x s < x t) (y : unitInterval) :
    curve q x x' s y < curve q x x' t y :=
  bend_lt_bend hx (h.mid_lt_mid hst hx) ((h.lt_iff_of_ne s t hst).1 hx) y

/-- Different strands meet exactly when they are partners, in the middle. -/
theorem curve_eq_curve_iff {s t : Strand l ν} (hst : s ≠ t) (y : unitInterval) :
    curve q x x' s y = curve q x x' t y ↔ t = q s ∧ y = half := by
  constructor
  · intro e
    by_cases ht : t = q s
    · refine ⟨ht, ?_⟩
      subst ht
      have hm := h.mid_apply s
      rcases (h.injective.ne hst).lt_or_gt with hx | hx
      · have hx' := (h.lt_iff_of_eq s hst.symm).1 hx
        rcases lt_trichotomy y half with hy | hy | hy
        · refine absurd e (ne_of_lt ?_)
          rw [curve, curve, hm]; exact bend_lt_bend_of_lt hy hx
        · exact hy
        · refine absurd e (ne_of_gt ?_)
          rw [curve, curve, hm]; exact bend_lt_bend_of_gt hy hx'
      · have hx' : x' s < x' (q s) := by
          have := (h.lt_iff_of_eq (q s) (by rw [h.involutive]; exact hst)).1 (by
            rwa [h.involutive])
          rwa [h.involutive] at this
        rcases lt_trichotomy y half with hy | hy | hy
        · refine absurd e (ne_of_gt ?_)
          rw [curve, curve, hm]; exact bend_lt_bend_of_lt hy hx
        · exact hy
        · refine absurd e (ne_of_lt ?_)
          rw [curve, curve, hm]; exact bend_lt_bend_of_gt hy hx'
    · exfalso
      rcases (h.injective.ne hst).lt_or_gt with hx | hx
      · exact (h.curve_lt_curve ht hx y).ne e
      · exact (h.curve_lt_curve (fun e => ht (by rw [e, h.involutive])) hx y).ne' e
  · rintro ⟨rfl, rfl⟩
    rw [curve, curve, bend_half, bend_half, h.mid_apply]

variable {D : Finset (Fin (Multiset.card ν))}

/-- The dots in the middle of the black strands in `D`. -/
noncomputable def _root_.KLR.StendhalPicture.midDots (D : Finset (Fin (Multiset.card ν)))
    (a : Fin (Multiset.card ν)) : Finset unitInterval := if a ∈ D then {half} else ∅

omit h in
theorem _root_.KLR.StendhalPicture.mem_midDots {a : Fin (Multiset.card ν)} {y : unitInterval} :
    y ∈ midDots D a ↔ a ∈ D ∧ y = half := by
  rw [midDots]
  split_ifs with h <;> simp [h]

/-- The curves on which partners cross in the middle, with dots on strands without a partner. -/
theorem isDiagram (hx : ∀ m m' : Fin l, m < m' → x (Sum.inl m) < x (Sum.inl m'))
    (hD : ∀ a ∈ D, q (Sum.inr a) = Sum.inr a) : IsDiagram (curve q x x') (midDots D) where
  red_lt {m m'} hm y := h.curve_lt_curve (fun e => hm.ne' (h.not_red m m' e.symm)) (hx m m' hm) y
  crosses {s t} hst y e := by
    obtain ⟨rfl, rfl⟩ := (h.curve_eq_curve_iff hst y).1 e
    have key : ∀ {s}, s ≠ q s → x s < x (q s) →
        Crosses (curve q x x' s) (curve q x x' (q s)) half :=
      fun {s} hs hlt => by
        rw [curve, curve, h.mid_apply]
        exact crosses_bend hlt ((h.lt_iff_of_eq s hs.symm).1 hlt)
    rcases (h.injective.ne hst).lt_or_gt with hlt | hlt
    · exact key hst hlt
    · have := key (s := q s) (by rw [h.involutive]; exact hst.symm) (by rwa [h.involutive])
      rw [h.involutive] at this
      exact this.symm
  eq_or_eq {s t r y} hst e e' := by
    by_cases hr : r = s
    · exact Or.inl hr
    · refine Or.inr ?_
      rw [((h.curve_eq_curve_iff hst y).1 e).1, ((h.curve_eq_curve_iff hr y).1 e').1, h.involutive]
  dot_free {a y} hy := by
    obtain ⟨ha, rfl⟩ := mem_midDots.1 hy
    refine ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num, fun s hs e => hs ?_⟩
    rw [← hD a ha, ((h.curve_eq_curve_iff hs half).1 e).1, h.involutive]

/-- The crossings and dots of the curves with one bend. -/
theorem event_iff {y : unitInterval} {e : Sym2 (Strand l ν)} :
    Event (curve q x x') (midDots D) y e ↔
      y = half ∧ ((∃ s, q s ≠ s ∧ e = s(s, q s)) ∨ ∃ a ∈ D, e = s(Sum.inr a, Sum.inr a)) := by
  constructor
  · rintro (⟨s, t, hst, e, rfl⟩ | ⟨a, ha, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := (h.curve_eq_curve_iff hst y).1 e
      exact ⟨rfl, Or.inl ⟨s, hst.symm, rfl⟩⟩
    · exact ⟨(mem_midDots.1 ha).2, Or.inr ⟨a, (mem_midDots.1 ha).1, rfl⟩⟩
  · rintro ⟨rfl, ⟨s, hs, rfl⟩ | ⟨a, ha, rfl⟩⟩
    · exact Or.inl ⟨s, q s, hs.symm, (h.curve_eq_curve_iff hs.symm half).2 ⟨rfl, rfl⟩, rfl⟩
    · exact Or.inr ⟨a, mem_midDots.2 ⟨ha, rfl⟩, rfl⟩

end Pairing

end KLR.StendhalPicture

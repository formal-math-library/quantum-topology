/-
The legs of the standard form as strips in the front boundary.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardBase
import Canon.Lemmas.Skein.RibbonSurgery.Defs
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StripEnds

/-!
# Strands through the 1-handles

In the standard form of a relative 2-handlebody the two legs of a strand that runs through a
1-handle are one strip in the front boundary.  This file describes these strips.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Strand`: the indices of the strands through all 1-handles.
* `FurtherNotions.RelativeHandlebody.strandStrip`: the strip of a strand.
* `FurtherNotions.RelativeHandlebody.strandEnd`: the two ends of a strand, at the faces of the box of
  the tangle.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s m t : ℕ} {k : ℕ → ℕ} {h ε : ℝ}

/-! ### The places of the strands on a foot -/

/-- The offsets of the strands on a foot are less than `3/16` in absolute value. -/
theorem abs_offset_lt {n j : ℕ} (hj : j < n) : |offset n j| < 3 / 16 := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : ((j : ℝ) + 1) / (n + 1) < 1 := by
    rw [div_lt_one h1]
    exact_mod_cast Nat.succ_lt_succ hj
  have h3 : 0 < ((j : ℝ) + 1) / (n + 1) := by positivity
  rw [offset, abs_lt]
  constructor <;> linarith

/-- Different strands on a foot have different offsets. -/
theorem offset_injective {n i j : ℕ} (hij : offset n i = offset n j) : i = j := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [offset, offset] at hij
  have h2 : ((i : ℝ) + 1) / (n + 1) = ((j : ℝ) + 1) / (n + 1) := by linarith
  rw [div_left_inj' h1.ne'] at h2
  exact_mod_cast add_right_cancel h2

/-- Reversing the order of the strands on a foot negates their offsets. -/
theorem offset_rev {n j : ℕ} (hj : j < n) : offset n (n - 1 - j) = -offset n j := by
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : ((n - 1 - j : ℕ) : ℝ) = n - 1 - j := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [offset, offset, h2]
  field_simp
  ring

/-! ### Strands -/

namespace Stand

/-- The number of strands through a 1-handle. -/
def count (k : ℕ → ℕ) : Stand s m t → ℕ
  | .inl _ => 1
  | .inr (.inl i) => k i
  | .inr (.inr _) => 1

/-- The distance from a foot to the ends of its legs. -/
def reach : Stand s m t → ℝ
  | .inl _ => 1
  | .inr (.inl _) => 1 / 2
  | .inr (.inr _) => 1

/-- The face of the box of the tangle at which the legs of a 1-handle end, in a front face of height
`h`. -/
def face (h : ℝ) : Stand s m t → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr _) => h - 2

/-- The distance from a foot to the ends of its legs is between `1/2` and `1`. -/
theorem reach_mem (e : Stand s m t) : e.reach ∈ Icc (1 / 2 : ℝ) 1 := by
  obtain i | i | i := e <;> norm_num [reach]

/-- The legs of a 1-handle reach from its feet to the face of the box at which they end. -/
theorem level_add (e : Stand s m t) : e.level h + e.side * e.reach = e.face h + 1 := by
  obtain i | i | i := e
  · norm_num [level, side, reach, face]
  · norm_num [level, side, reach, face]
  · simp only [level, side, reach, face]
    ring

end Stand

variable (s m t k) in
/-- The indices of the strands through all 1-handles. -/
abbrev Strand : Type :=
  Σ e : Stand s m t, Fin (e.count k)

/-- The place of a strand on the foot `false` of its 1-handle. -/
def Strand.shift (σ : Strand s m t k) : ℝ :=
  offset (σ.1.count k) σ.2

/-- The place of a strand on its foot is less than `3/16` in absolute value. -/
theorem Strand.abs_shift_lt (σ : Strand s m t k) : |σ.shift| < 3 / 16 :=
  abs_offset_lt σ.2.2

/-- The first coordinate of an end of a strand. -/
def Strand.place (σ : Strand s m t k) : Bool → ℝ
  | false => 2 * σ.1.number + 1 / 2 + σ.shift
  | true => 2 * σ.1.number + 3 / 2 - σ.shift

/-- The end of a strand in the box of the tangle. -/
def strandEnd (h : ℝ) (e : Strand s m t k × Bool) : ℝ × ℝ × ℝ :=
  (e.1.place e.2, 0, e.1.1.face h)

/-- One formula for the first coordinates of both ends of a strand. -/
theorem Strand.place_eq (σ : Strand s m t k) (b : Bool) : σ.place b =
    ((2 * σ.1.number + b.toNat : ℕ) : ℝ) + 1 / 2 + (if b then -1 else 1) * σ.shift := by
  cases b
  · simp [place]
  · simp only [place, Bool.toNat_true, if_true]
    push_cast
    ring

/-- The places of two legs are close only if the legs stand on the same foot. -/
theorem eq_of_abs_sub_lt {n n' : ℕ} {b b' : Bool}
    (h : |((2 * n + b.toNat : ℕ) : ℝ) - ((2 * n' + b'.toNat : ℕ) : ℝ)| < 1) : n = n' ∧ b = b' := by
  rw [abs_lt] at h
  have h1 : 2 * n + b.toNat < 2 * n' + b'.toNat + 1 := by
    have : ((2 * n + b.toNat : ℕ) : ℝ) < ((2 * n' + b'.toNat : ℕ) : ℝ) + 1 := by linarith
    exact_mod_cast this
  have h2 : 2 * n' + b'.toNat < 2 * n + b.toNat + 1 := by
    have : ((2 * n' + b'.toNat : ℕ) : ℝ) < ((2 * n + b.toNat : ℕ) : ℝ) + 1 := by linarith
    exact_mod_cast this
  cases b <;> cases b' <;> simp at h1 h2 ⊢ <;> omega

/-- Different ends of strands are different points of the box. -/
theorem strandEnd_injective (hh : 2 < h) :
    Injective (strandEnd (s := s) (m := m) (t := t) (k := k) h) := by
  rintro ⟨σ, b⟩ ⟨σ', b'⟩ he
  have h1 : σ.place b = σ'.place b' := congrArg Prod.fst he
  have h2 : σ.1.face h = σ'.1.face h := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) he
  rw [Strand.place_eq, Strand.place_eq] at h1
  have h3 : ∀ (σ : Strand s m t k) (b : Bool), |(if b then -1 else 1) * σ.shift| < 3 / 16 :=
    fun σ b => by
      rw [abs_mul]
      cases b <;> simpa using σ.abs_shift_lt
  have h4 := abs_lt.1 (h3 σ b)
  have h5 := abs_lt.1 (h3 σ' b')
  obtain ⟨h6, rfl⟩ := eq_of_abs_sub_lt (n := σ.1.number) (n' := σ'.1.number) (b := b) (b' := b')
    (abs_lt.2 ⟨by linarith, by linarith⟩)
  have h7 : σ.1 = σ'.1 := Stand.eq_of_number_eq hh h6 <| by
    obtain ⟨i | i | i, j⟩ := σ <;> obtain ⟨i' | i' | i', j'⟩ := σ' <;>
      simp only [Stand.face, Stand.level] at h2 ⊢ <;> first | linarith | norm_num
  obtain ⟨e, j⟩ := σ
  obtain ⟨e', j'⟩ := σ'
  obtain rfl : e = e' := h7
  have h8 : offset (e.count k) j = offset (e.count k) j' := by
    have : (if b then -1 else 1) * offset (e.count k) j =
        (if b then -1 else 1) * offset (e.count k) j' := add_left_cancel h1
    cases b <;> simpa using this
  rw [Fin.ext (offset_injective h8)]

/-! ### The strips of the strands -/

/-- The point of the front face that belongs to a point of the box of the tangle. -/
def boxPoint (p : ℝ × ℝ × ℝ) : Space :=
  !₂[p.1, p.2.1, p.2.2 + 1]

/-- The cable through a 1-handle, in a front face of height `h`. -/
def standCable (h : ℝ) (e : Stand s m t) (b : Bool) (q : (ℝ × ℝ) × ℝ) : Space :=
  standardFoot e.number (e.level h) b (cableRay e.side q)

/-- The length of half a strand in the coordinate of the cable. -/
def Stand.depth (e : Stand s m t) : ℝ :=
  e.reach + 3 / 4

/-- The strip of half width `ε` of a strand through a 1-handle. -/
def strandStrip (hh : 2 < h) (x₀ : (standingBase s m t hh).region.Front) (ε : ℝ)
    (σ : Strand s m t k) (q : ℝ × ℝ) : (standingBase s m t hh).region.Front :=
  (standingBase s m t hh).region.cableChart x₀ (standCable h σ.1)
    ((σ.shift, -(ε * q.2)), σ.1.depth - q.1)

/-- At an end of a strand the direction into the box is the side of its 1-handle. -/
theorem inward_strandEnd (hh : 2 < h) (e : Strand s m t k × Bool) :
    inward (strandEnd h e) = e.1.1.side := by
  obtain ⟨⟨i | i | i, j⟩, b⟩ := e
  · exact if_pos rfl
  · exact if_pos rfl
  · exact if_neg (by
      show h - 2 ≠ 0
      linarith)

/-- The upper part of a leg. -/
theorem standCable_of_ge (σ : Strand s m t k) (b : Bool) {y x : ℝ} (hx : x ≤ 1 / 20) :
    standCable h σ.1 b ((σ.shift, y), σ.1.depth - x) =
      boxPoint (σ.place b, y, σ.1.face h - σ.1.side * x) := by
  have h1 := σ.1.reach_mem.1
  have h2 : cableHeight ((σ.shift, y), σ.1.depth - x) = σ.1.reach - x := by
    rw [cableHeight_of_ge (by simp only [Stand.depth]; linarith), Stand.depth]
    ring
  have h3 : spread (σ.1.reach - x) = 1 := spread_of_ge (by linarith)
  have h4 := σ.1.level_add (h := h)
  rw [standCable, cableRay, h2, h3]
  ext j
  cases b <;> fin_cases j <;> simp [standardFoot, boxPoint, Strand.place] <;> linarith

open Skein.RibbonSurgery in
/-- **The ends of a strand** are vertical strips at the faces of the box of the tangle. -/
theorem endChart_strandStrip (hh : 2 < h) (x₀ : (standingBase s m t hh).region.Front)
    (e : Strand s m t k × Bool) {x : ℝ} (hx : |x| ≤ 1 / 20) (y : ℝ) :
    endChart (strandStrip hh x₀ ε) (fun σ : Strand s m t k => 2 * σ.1.depth) e (x, y) =
      (standingBase s m t hh).region.point x₀ (boxPoint (strandEnd h e +
        (0, 0, inward (strandEnd h e) * -x) + (ε * y) • (0, -1, 0))) := by
  have h1 := e.1.1.reach_mem.1
  have h2 : 0 < e.1.1.depth - x := by
    have := (abs_le.1 hx).2
    rw [Stand.depth]
    linarith
  have h3 : strandEnd h e + (0, 0, inward (strandEnd h e) * -x) + (ε * y) • (0, -1, 0) =
      (e.1.place e.2, -(ε * y), e.1.1.face h - e.1.1.side * x) := by
    rw [inward_strandEnd hh]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [strandEnd]
    · simp [strandEnd]
    · simp only [strandEnd, Prod.snd_add, Prod.smul_snd, smul_zero, add_zero]
      ring
  obtain ⟨σ, b⟩ := e
  rw [h3, ← standCable_of_ge σ b (abs_le.1 hx).2]
  cases b
  · exact if_pos h2.le
  · have h4 : σ.1.depth - (2 * σ.1.depth - x) = -(σ.1.depth - x) := by ring
    show (standingBase s m t hh).region.cableChart x₀ (standCable h σ.1)
      ((σ.shift, -(ε * y)), σ.1.depth - (2 * σ.1.depth - x)) = _
    rw [h4]
    refine (if_neg (by simpa using h2)).trans ?_
    rw [neg_neg]

/-! ### Different strands are disjoint -/

/-- The domain of a standard cable. -/
def cableDomain : Set ((ℝ × ℝ) × ℝ) :=
  {x : ℝ × ℝ | |x.1| < 1 / 4} ×ˢ Ioo (-1 : ℝ) 2

/-- The first coordinate of a point of a cable differs from that of the centre of the foot by less
than `1/4`. -/
theorem abs_standCable_sub_lt {e : Stand s m t} {b : Bool} {q : (ℝ × ℝ) × ℝ}
    (hq : q ∈ cableDomain) :
    |standCable h e b q 0 - standardFoot e.number (e.level h) b 0 0| < 1 / 4 := by
  have h1 := cableHeight_pos hq.2.1
  rw [standCable, standardFoot_cableRay_apply_zero, abs_mul, abs_of_pos (spread_pos h1)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (spread_le_one _)).trans_lt hq.1

/-- A cable meets the balls about the feet only in that of its own foot. -/
theorem standCable_mem (hh : 2 < h) {e : Stand s m t} {b : Bool} {q : (ℝ × ℝ) × ℝ}
    (hq : q ∈ cableDomain) : ∀ ψ ∈ (standingBase s m t hh).region.feet, ∀ (c : Bool),
      ∀ v ∈ closedBall (0 : Space) 2, ψ c v = standCable h e b q →
        ψ = standardFoot e.number (e.level h) ∧ c = b := by
  have h1 := cableHeight_pos hq.2.1
  have h2 := standardFoot_cableRay_apply_two (q := q) e.sq_side e.number (e.level h) b
  refine (column_free hh e b (p := standCable h e b q) (abs_standCable_sub_lt hq) ?_ ?_).2
  · rw [standCable, h2]
    exact h1
  · rw [standCable, h2]
    refine (strictMono_cableHeight q.1 hq.2.2).trans_eq ?_
    show cableHeight (q.1, 2) = 5 / 4
    rw [cableHeight_of_ge (by norm_num)]
    norm_num

/-- Points of the legs of two 1-handles that are identified lie on the same 1-handle. -/
theorem eq_of_rel_standCable (hh : 2 < h) {e e' : Stand s m t} {b b' : Bool} {q q' : (ℝ × ℝ) × ℝ}
    (hq : q ∈ cableDomain) (hq' : q' ∈ cableDomain) (hd : q.2 ≤ e.depth) (hd' : q'.2 ≤ e'.depth)
    (hrel : (standingBase s m t hh).region.Rel (standCable h e b q) (standCable h e' b' q')) :
    e = e' := by
  obtain he | ⟨φ, hφ, c, v, hv, h1, h2⟩ := hrel
  · have h1 := abs_lt.1 (abs_standCable_sub_lt (h := h) (e := e) (b := b) hq)
    have h2 := abs_lt.1 (abs_standCable_sub_lt (h := h) (e := e') (b := b') hq')
    rw [he] at h1
    have h3 : ∀ (e : Stand s m t) (b : Bool), standardFoot e.number (e.level h) b 0 0 =
        ((2 * e.number + b.toNat : ℕ) : ℝ) + 1 / 2 := fun e b => by
      rw [standardFoot_apply_zero]
      simp
    rw [h3] at h1 h2
    obtain ⟨h4, -⟩ := eq_of_abs_sub_lt (n := e.number) (n' := e'.number) (b := b) (b' := b')
      (abs_lt.2 ⟨by linarith, by linarith⟩)
    have h5 : ∀ (e : Stand s m t) (b : Bool) (q : (ℝ × ℝ) × ℝ), q ∈ cableDomain → q.2 ≤ e.depth →
        0 < e.side * (standCable h e b q 2 - e.level h) ∧
          e.side * (standCable h e b q 2 - e.level h) ≤ e.reach := fun e b q hq hd => by
      rw [standCable, standardFoot_cableRay_apply_two e.sq_side]
      refine ⟨cableHeight_pos hq.2.1, ((strictMono_cableHeight q.1).monotone hd).trans_eq ?_⟩
      show cableHeight (q.1, e.depth) = e.reach
      have := e.reach_mem.1
      rw [cableHeight_of_ge (by simp only [Stand.depth]; linarith), Stand.depth]
      ring
    have h6 := h5 e b q hq hd
    have h7 := h5 e' b' q' hq' hd'
    rw [he] at h6
    refine Stand.eq_of_number_eq hh h4 ?_
    rw [abs_le]
    obtain i | i | i := e <;> obtain i' | i' | i' := e' <;>
      simp only [Stand.side, Stand.level, Stand.reach] at h6 h7 ⊢ <;> constructor <;> linarith
  · obtain ⟨h3, rfl⟩ := standCable_mem hh hq φ hφ c v (mem_closedBall_of_mem_shell hv) h1.symm
    obtain ⟨h4, -⟩ := standCable_mem hh hq' φ hφ _ _
      (mem_closedBall_of_mem_shell (invert_mem_shell hv)) h2.symm
    have h5 := congrArg (fun φ : AttachingMap => φ false 0) (h3.symm.trans h4)
    have h6 := congrArg (fun p : Space => p 0) h5
    have h7 := congrArg (fun p : Space => p 2) h5
    simp only [standardFoot, Matrix.cons_val_zero, Matrix.cons_val, PiLp.zero_apply, zero_div,
      add_zero] at h6 h7
    refine Stand.eq_of_number_eq hh ?_ (by rw [h7]; norm_num)
    have h8 : (e.number : ℝ) = e'.number := by linarith
    exact_mod_cast h8

end FurtherNotions.RelativeHandlebody

end

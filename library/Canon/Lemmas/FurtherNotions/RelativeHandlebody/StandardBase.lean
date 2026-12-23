/-
The 1-handles of a relative 2-handlebody in standard form, and the cables that run through them.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardCable

/-!
# The 1-handles of the standard form

In the standard form of a relative 2-handlebody the 1-handles stand in a row at the height `1 / 2`,
to the right of the handles on the floor.  The columns over the feet of all handles, and below those
of the handles on the ceiling, are disjoint, so each handle carries a standard cable.

## Main definitions

* `FurtherNotions.RelativeHandlebody.standingBase`: the front face with standing 1-handles.
* `FurtherNotions.RelativeHandlebody.Stand`: the indices of all 1-handles, those on the floor, the
  standing ones and those on the ceiling, with their place `Stand.number`, their height
  `Stand.level` and the direction `Stand.side` of their legs.

## Main results

* `FurtherNotions.RelativeHandlebody.isCable_stand`: the standard cable through each handle.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The attaching maps of the `m` standing 1-handles to the right of `s` handles on the floor. -/
def standingFeet (s m : ℕ) : Set AttachingMap :=
  {φ | ∃ i < m, φ = standardFoot (s + i) (1 / 2)}

/-- The indices of the 1-handles of the standard form: `s` on the floor, `m` standing ones and `t`
on the ceiling. -/
abbrev Stand (s m t : ℕ) : Type :=
  Fin s ⊕ Fin m ⊕ Fin t

namespace Stand

variable {s m t : ℕ}

/-- The number of the standard place of a 1-handle. -/
def number : Stand s m t → ℕ
  | .inl i => i
  | .inr (.inl i) => s + i
  | .inr (.inr i) => i

/-- The height of a 1-handle, in a front face of height `h`. -/
def level (h : ℝ) : Stand s m t → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 1 / 2
  | .inr (.inr _) => h

/-- The direction of the legs of a 1-handle, `1` upwards and `-1` downwards. -/
def side : Stand s m t → ℝ
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr _) => -1

/-- The direction of the legs of a 1-handle is a sign. -/
theorem sq_side (e : Stand s m t) : e.side ^ 2 = 1 := by
  obtain i | i | i := e <;> simp [side]

/-- The direction of the legs of a 1-handle has absolute value `1`. -/
theorem abs_side (e : Stand s m t) : |e.side| = 1 := by
  obtain i | i | i := e <;> simp [side]

end Stand

variable {s m t : ℕ} {h : ℝ}

/-- The attaching maps of all 1-handles of the standard form. -/
theorem mem_feet_iff {φ : AttachingMap} :
    φ ∈ standardFeet s 0 ∪ standingFeet s m ∪ standardFeet t h ↔
      ∃ e : Stand s m t, φ = standardFoot e.number (e.level h) := by
  constructor
  · rintro ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · exact ⟨.inl ⟨i, hi⟩, rfl⟩
    · exact ⟨.inr (.inl ⟨i, hi⟩), rfl⟩
    · exact ⟨.inr (.inr ⟨i, hi⟩), rfl⟩
  · rintro ⟨i | i | i, rfl⟩
    · exact Or.inl (Or.inl ⟨i, i.2, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, i.2, rfl⟩)
    · exact Or.inr ⟨i, i.2, rfl⟩

/-- Two 1-handles with a common place and close heights are equal. -/
theorem Stand.eq_of_number_eq (hh : 2 < h) {e e' : Stand s m t} (hn : e.number = e'.number)
    (hl : |e.level h - e'.level h| ≤ 3 / 2) : e = e' := by
  rw [abs_le] at hl
  obtain i | i | i := e <;> obtain j | j | j := e' <;>
    simp only [Stand.number, Stand.level] at hn hl
  · exact congrArg _ (Fin.ext hn)
  · omega
  · linarith
  · omega
  · exact congrArg _ (congrArg _ (Fin.ext (by omega)))
  · linarith
  · linarith
  · linarith
  · exact congrArg _ (congrArg _ (Fin.ext hn))

/-- When the front face is higher than `2`, all 1-handles of the standard form together have
disjoint feet, one with and one against the orientation of space for each handle. -/
theorem isFeet_stand (hh : 2 < h) :
    IsFeet (standardFeet s 0 ∪ standingFeet s m ∪ standardFeet t h) where
  finite := (finite_range fun e : Stand s m t => standardFoot e.number (e.level h)).subset <| by
    intro φ hφ
    obtain ⟨e, rfl⟩ := mem_feet_iff.1 hφ
    exact ⟨e, rfl⟩
  contDiff φ hφ b := by
    obtain ⟨e, rfl⟩ := mem_feet_iff.1 hφ
    exact contDiff_standardFoot _ _ b
  injective φ hφ ψ hψ b c v hv w hw e := by
    obtain ⟨i, rfl⟩ := mem_feet_iff.1 hφ
    obtain ⟨j, rfl⟩ := mem_feet_iff.1 hψ
    obtain ⟨h1, rfl⟩ := eq_of_standardFoot_apply_zero ((abs_apply_le hv 0).trans (by norm_num))
      ((abs_apply_le hw 0).trans_lt (by norm_num)) (congrArg (fun p : Space => p 0) e)
    have h2 := congrArg (fun p : Space => p 2) e
    simp only [standardFoot_apply_two] at h2
    have h3 := abs_le.1 (abs_apply_le hv 2)
    have h4 := abs_le.1 (abs_apply_le hw 2)
    obtain rfl := Stand.eq_of_number_eq hh h1 (abs_le.2 ⟨by linarith, by linarith⟩)
    exact ⟨rfl, rfl, standardFoot_injective _ _ b e⟩
  det_false_pos φ hφ v _ := by
    obtain ⟨i, rfl⟩ := mem_feet_iff.1 hφ
    rw [fderiv_standardFoot, LinearMap.det_toContinuousLinearMap, det_footLinear]
    norm_num
  det_true_neg φ hφ v _ := by
    obtain ⟨i, rfl⟩ := mem_feet_iff.1 hφ
    rw [fderiv_standardFoot, LinearMap.det_toContinuousLinearMap, det_footLinear]
    norm_num

variable (s m t) in
/-- The front face of height `h` with `m` standing 1-handles. -/
def standingBase (hh : 2 < h) : OneHandlebody s t where
  height := h
  one_le_height := by linarith
  handles := standingFeet s m
  isFeet := isFeet_stand hh
  mem_slab := by
    rintro _ ⟨i, -, rfl⟩ b v hv
    have h1 := abs_le.1 (abs_apply_le hv 2)
    have h2 := standardFoot_apply_two (s + i) (1 / 2) b v
    exact ⟨by
      show 0 < standardFoot (s + i) (1 / 2) b v 2
      linarith, by
      show standardFoot (s + i) (1 / 2) b v 2 < h
      linarith⟩

/-- The column over a foot of a 1-handle, or below it for a handle on the ceiling, lies in the slab
and meets no other foot. -/
theorem column_free (hh : 2 < h) (e : Stand s m t) (b : Bool) {p : Space}
    (h0 : |p 0 - standardFoot e.number (e.level h) b 0 0| < 1 / 4)
    (h1 : 0 < e.side * (p 2 - e.level h)) (h2 : e.side * (p 2 - e.level h) < 5 / 4) :
    p ∈ (standingBase s m t hh).region.carrier ∧ ∀ ψ ∈ (standingBase s m t hh).region.feet,
      ∀ (c : Bool), ∀ v ∈ closedBall (0 : Space) 2, ψ c v = p →
        ψ = standardFoot e.number (e.level h) ∧ c = b := by
  constructor
  · show 0 < p 2 ∧ p 2 < h
    obtain i | i | i := e <;> simp only [Stand.side, Stand.level] at h1 h2 <;>
      constructor <;> linarith
  · intro ψ hψ c v hv hp
    obtain ⟨e', rfl⟩ := mem_feet_iff.1 hψ
    change standardFoot e'.number (e'.level h) c v = p at hp
    let r : ℝ := (if b then -1 else 1) * (8 * (p 0 - standardFoot e.number (e.level h) b 0 0))
    have hr : |r| < 4 := by
      have : |r| = 8 * |p 0 - standardFoot e.number (e.level h) b 0 0| := by
        rw [abs_mul, abs_mul]
        cases b <;> norm_num
      linarith
    obtain ⟨h3, rfl⟩ := eq_of_standardFoot_apply_zero (i := e'.number) (j := e.number)
      (z := e'.level h) (z' := e.level h) (b := c) (c := b) (w := EuclideanSpace.single 0 r)
      ((abs_apply_le hv 0).trans (by norm_num)) (by simpa using hr) <| by
        rw [hp]
        cases b
        · simp [standardFoot, r]
        · simp only [standardFoot, r, if_true, PiLp.single_apply, Matrix.cons_val_zero,
            PiLp.zero_apply]
          ring
    have h4 := abs_le.1 (abs_apply_le hv 2)
    have h5 := standardFoot_apply_two e'.number (e'.level h) c v
    rw [hp] at h5
    have h6 : |p 2 - e.level h| < 5 / 4 := by
      have := abs_mul e.side (p 2 - e.level h)
      rw [abs_of_pos h1, e.abs_side, one_mul] at this
      linarith
    obtain rfl := Stand.eq_of_number_eq hh h3 <| by
      rw [abs_lt] at h6
      exact abs_le.2 ⟨by linarith, by linarith⟩
    exact ⟨rfl, rfl⟩

/-- **The standard cable through each 1-handle.** -/
theorem isCable_stand (hh : 2 < h) (e : Stand s m t) :
    (standingBase s m t hh).region.IsCable {x | |x.1| < 1 / 4} 1 2
      fun b q => standardFoot e.number (e.level h) b (cableRay e.side q) :=
  isCable_standardFoot e.sq_side (by norm_num) (mem_feet_iff.2 ⟨e, rfl⟩) fun b _ h0 h1 h2 =>
    column_free hh e b h0 h1 (h2.trans_eq (by norm_num))

end FurtherNotions.RelativeHandlebody

end

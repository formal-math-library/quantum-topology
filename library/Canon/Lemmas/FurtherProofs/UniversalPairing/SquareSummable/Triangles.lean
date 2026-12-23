/-
Sums over the oriented triangles of an infinite closed surface.
-/
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sums over oriented triangles

An oriented surface without boundary is given by its positively ordered triangles: they can be
rotated, and across each side lies exactly one other triangle.  Two functions on the vertices have
an area on each triangle.  If the differences along the sides are square summable, the total area
does not change when one of the functions is changed by a square summable function.

## Main definitions

* `UniversalPairing.IsOrientedSurface P`, `UniversalPairing.Triangle P`.
* `UniversalPairing.area f g t`: twice the area of a triangle, with coordinates `f` and `g`.

## Main results

* `UniversalPairing.hasSum_area_of_summable`: a square summable function has total area zero with
  any other.
* `UniversalPairing.summable_area`, `UniversalPairing.tsum_area_congr`: the total area and its
  invariance.
* `UniversalPairing.hasSum_pairing`: the total area by differences along the sides.
-/

noncomputable section

namespace UniversalPairing

variable {F : Type*}

/-- The positively ordered triangles of an oriented surface without boundary. -/
structure IsOrientedSurface (P : F → F → F → Prop) : Prop where
  /-- A triangle can be read from each vertex. -/
  rotate : ∀ {a b c}, P a b c → P b c a
  /-- Across each side lies exactly one triangle. -/
  existsUnique : ∀ {a b c}, P a b c → ∃! d, P b a d

variable {P : F → F → F → Prop}

variable (P) in
/-- The positively ordered triangles. -/
abbrev Triangle : Type _ := {t : F × F × F // P t.1 t.2.1 t.2.2}

/-- Twice the signed area of a triangle in the plane with coordinates `f` and `g`. -/
def area (f g : F → ℝ) (t : F × F × F) : ℝ :=
  (f t.2.1 - f t.1) * (g t.2.2 - g t.1) - (f t.2.2 - f t.1) * (g t.2.1 - g t.1)

namespace IsOrientedSurface

variable (hP : IsOrientedSurface P)

include hP in
/-- The triangles of a union of components make a surface. -/
theorem restrict {V : Set F} (hV : ∀ {a b c}, P a b c → a ∈ V → b ∈ V) :
    IsOrientedSurface fun a b c => P a b c ∧ a ∈ V where
  rotate h := ⟨hP.rotate h.1, hV h.1 h.2⟩
  existsUnique h := (hP.existsUnique h.1).imp fun _ hd =>
    ⟨⟨hd.1, hV h.1 h.2⟩, fun _ he => hd.2 _ he.1⟩

/-- The triangle read from its second vertex. -/
def rotation : Triangle P ≃ Triangle P where
  toFun t := ⟨(t.1.2.1, t.1.2.2, t.1.1), hP.rotate t.2⟩
  invFun t := ⟨(t.1.2.2, t.1.1, t.1.2.1), hP.rotate (hP.rotate t.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The vertices of the rotated triangle. -/
theorem coe_rotation (t : Triangle P) : (hP.rotation t).1 = (t.1.2.1, t.1.2.2, t.1.1) := rfl

/-- The triangle across the first side. -/
def across (t : Triangle P) : Triangle P :=
  ⟨(t.1.2.1, t.1.1, (hP.existsUnique t.2).choose), (hP.existsUnique t.2).choose_spec.1⟩

/-- The triangle across the first side twice is the triangle. -/
theorem involutive_across : Function.Involutive hP.across := fun t => by
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
  exact ((hP.existsUnique (hP.across t).2).choose_spec.2 _ t.2).symm

/-- The next triangle at the first vertex. -/
def turn : Triangle P ≃ Triangle P :=
  hP.rotation.trans (hP.rotation.trans hP.involutive_across.toPerm)

/-- The next triangle at the first vertex starts with the last side of the triangle. -/
theorem turn_fst (t : Triangle P) : (hP.turn t).1.1 = t.1.1 := rfl

/-- The second vertex of the next triangle is the last one of the triangle. -/
theorem turn_snd (t : Triangle P) : (hP.turn t).1.2.1 = t.1.2.2 := rfl

end IsOrientedSurface

/-- A product of square summable functions is summable. -/
theorem summable_mul_of_sq {ι : Type*} {f g : ι → ℝ} (hf : Summable fun i => f i ^ 2)
    (hg : Summable fun i => g i ^ 2) : Summable fun i => f i * g i :=
  Summable.of_norm_bounded (hf.add hg) fun i => by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (f i + g i), sq_nonneg (f i - g i), sq_nonneg (f i),
      sq_nonneg (g i)]

variable (hP : IsOrientedSurface P) {f g : F → ℝ}
include hP

/-- Differences along the last side are square summable if those along the first one are. -/
theorem summable_last (hg : Summable fun t : Triangle P => (g t.1.2.1 - g t.1.1) ^ 2) :
    Summable fun t : Triangle P => (g t.1.2.2 - g t.1.1) ^ 2 :=
  (hP.turn.summable_iff (f := fun t : Triangle P => (g t.1.2.1 - g t.1.1) ^ 2)).2 hg

/-- The areas are summable. -/
theorem summable_area (hf : Summable fun t : Triangle P => (f t.1.2.1 - f t.1.1) ^ 2)
    (hg : Summable fun t : Triangle P => (g t.1.2.1 - g t.1.1) ^ 2) :
    Summable fun t : Triangle P => area f g t.1 :=
  (summable_mul_of_sq hf (summable_last hP hg)).sub (summable_mul_of_sq (summable_last hP hf) hg)

/-- **A square summable function has no area**: with any function whose differences are square
summable the total area is zero. -/
theorem hasSum_area_of_summable (hf : Summable fun t : Triangle P => f t.1.1 ^ 2)
    (hg : Summable fun t : Triangle P => (g t.1.2.1 - g t.1.1) ^ 2) :
    HasSum (fun t : Triangle P => area f g t.1) 0 := by
  have hA : Summable fun t : Triangle P => f t.1.1 * (g t.1.2.1 - g t.1.1) :=
    summable_mul_of_sq hf hg
  have hB := (hP.turn.hasSum_iff (f := fun t : Triangle P => f t.1.1 * (g t.1.2.1 - g t.1.1))).2
    hA.hasSum
  have hD : HasSum (fun t : Triangle P => f t.1.1 * (g t.1.2.1 - g t.1.2.2)) 0 := by
    have h := hA.hasSum.sub hB
    rw [sub_self] at h
    refine h.congr_fun fun t => ?_
    simp only [Function.comp_apply, hP.turn_fst, hP.turn_snd]
    ring
  have hD' := hP.rotation.hasSum_iff.2 hD
  have hD'' := hP.rotation.hasSum_iff.2 hD'
  have h3 := (hD.add hD').add hD''
  rw [add_zero, add_zero] at h3
  refine h3.congr_fun fun t => ?_
  simp only [Function.comp_apply, hP.coe_rotation, area]
  ring

/-- **The total area is stable**: it does not change when the functions are changed by square
summable ones. -/
theorem tsum_area_congr {f' g' : F → ℝ}
    (hf : Summable fun t : Triangle P => (f t.1.1 - f' t.1.1) ^ 2)
    (hg : Summable fun t : Triangle P => (g t.1.1 - g' t.1.1) ^ 2)
    (hf' : Summable fun t : Triangle P => (f' t.1.2.1 - f' t.1.1) ^ 2)
    (hg' : Summable fun t : Triangle P => (g' t.1.2.1 - g' t.1.1) ^ 2)
    (hg'' : Summable fun t : Triangle P => (g t.1.2.1 - g t.1.1) ^ 2) :
    ∑' t : Triangle P, area f g t.1 = ∑' t : Triangle P, area f' g' t.1 := by
  have h := ((summable_area hP hf' hg').hasSum.add
    (hasSum_area_of_summable hP (f := fun u => f u - f' u) hf hg'')).sub
      (hasSum_area_of_summable hP (f := fun u => g u - g' u) hg hf')
  rw [add_zero, sub_zero] at h
  refine (h.congr_fun fun t => ?_).tsum_eq
  simp only [area]
  ring

/-- The total area by differences along the sides: the form in which it comes from a cycle. -/
theorem hasSum_pairing (hf : Summable fun t : Triangle P => (f t.1.2.1 - f t.1.1) ^ 2)
    (hg : Summable fun t : Triangle P => (g t.1.2.1 - g t.1.1) ^ 2) :
    HasSum (fun t : Triangle P => (f t.1.2.1 - f t.1.1) * (g t.1.2.2 - g t.1.2.1) -
      (f t.1.2.2 - f t.1.1) * (g t.1.2.1 - g t.1.2.2)) (∑' t : Triangle P, area f g t.1) := by
  have hg2 : Summable fun t : Triangle P => (g t.1.2.2 - g t.1.2.1) ^ 2 :=
    (hP.rotation.summable_iff (f := fun t : Triangle P => (g t.1.2.1 - g t.1.1) ^ 2)).2 hg
  have h := ((summable_mul_of_sq hf hg2).add
    (summable_mul_of_sq (summable_last hP hf) hg2)).hasSum
  set A := ∑' t : Triangle P, ((f t.1.2.1 - f t.1.1) * (g t.1.2.2 - g t.1.2.1) +
    (f t.1.2.2 - f t.1.1) * (g t.1.2.2 - g t.1.2.1))
  have h' := hP.rotation.hasSum_iff.2 h
  have h'' := hP.rotation.hasSum_iff.2 h'
  have h3 := ((h.add h').add h'').div_const 3
  rw [show (A + A + A) / 3 = A by ring] at h3
  have hA : ∑' t : Triangle P, area f g t.1 = A := by
    refine (h3.congr_fun fun t => ?_).tsum_eq
    simp only [Function.comp_apply, hP.coe_rotation, area]
    ring
  rw [hA]
  exact h.congr_fun fun t => by ring

end UniversalPairing

/-
Two disks with one common point.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Basic

/-!
# The wedge of two disks

Two closed disks that are glued together at one point of each are a retract of their product. So any
two maps into them are homotopic, by a homotopy that is constant where they agree.

## Main definitions

* `Published2.Links.PolygonSplice.Wedge`: the two disks, as a subset of their product.
* `Published2.Links.PolygonSplice.glue`: the map of the two disks given by a map of each of them.

## Main result

* `Published2.Links.PolygonSplice.exists_homotopy`: the homotopy of two maps into the wedge.
-/

open Complex Metric Set

open scoped Topology

noncomputable section

namespace Published2.Links.PolygonSplice

/-- The *wedge* of two closed disks: the point `c` of the first is the point `d` of the second. -/
abbrev Wedge (c d : closedBall (0 : ℂ) 1) : Type :=
  {p : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 // p.1 = c ∨ p.2 = d}

/-- The first disk of the wedge. -/
def inl (c d : closedBall (0 : ℂ) 1) : C(closedBall (0 : ℂ) 1, Wedge c d) :=
  ⟨fun a => ⟨(a, d), Or.inr rfl⟩, by fun_prop⟩

/-- The second disk of the wedge. -/
def inr (c d : closedBall (0 : ℂ) 1) : C(closedBall (0 : ℂ) 1, Wedge c d) :=
  ⟨fun b => ⟨(c, b), Or.inl rfl⟩, by fun_prop⟩

/-!
### Maps of the wedge
-/

section Glue

variable {X : Type*} [TopologicalSpace X] {c d : closedBall (0 : ℂ) 1}
  {u v : C(closedBall (0 : ℂ) 1, X)}

/-- The map of the wedge that is `u` on the first disk and `v` on the second. -/
def glue (u v : C(closedBall (0 : ℂ) 1, X)) (h : u c = v d) : C(Wedge c d, X) where
  toFun p := open Classical in if p.1.2 = d then u p.1.1 else v p.1.2
  continuous_toFun := by
    have h1 : IsClosed {p : Wedge c d | p.1.2 = d} := isClosed_eq (by fun_prop) continuous_const
    have h2 : IsClosed {p : Wedge c d | p.1.1 = c} := isClosed_eq (by fun_prop) continuous_const
    rw [← continuousOn_univ,
      ← eq_univ_of_forall (s := {p : Wedge c d | p.1.2 = d} ∪ {p | p.1.1 = c}) fun p => p.2.symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ h1 h2
    · exact (u.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousOn.congr
        fun p hp => if_pos hp
    · refine (v.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr
        fun p (hp : p.1.1 = c) => ?_
      change ite _ _ _ = v p.1.2
      split_ifs with h'
      · rw [hp, h', h]
      · rfl

theorem glue_inl (h : u c = v d) (a : closedBall (0 : ℂ) 1) : glue u v h (inl c d a) = u a :=
  if_pos rfl

theorem glue_inr (h : u c = v d) (b : closedBall (0 : ℂ) 1) : glue u v h (inr c d b) = v b := by
  change ite _ _ _ = _
  split_ifs with h'
  · exact h.trans (congrArg v h'.symm)
  · rfl

end Glue

/-!
### Maps to the wedge
-/

/-- The vector `v`, shortened by the length of `w`. -/
def shorten (v w : ℂ) : ℂ :=
  (max 0 (1 - ‖w‖ / ‖v‖) : ℝ) * v

theorem zero_shorten (w : ℂ) : shorten 0 w = 0 := mul_zero _

theorem continuous_shorten : Continuous fun p : ℂ × ℂ => shorten p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨v, w⟩
  by_cases hv : v = 0
  · subst hv
    have h : Filter.Tendsto (fun p : ℂ × ℂ => ‖p.1‖) (𝓝 (0, w)) (𝓝 0) :=
      continuous_fst.norm.tendsto' _ _ norm_zero
    change Filter.Tendsto _ _ (𝓝 (shorten 0 w))
    rw [zero_shorten]
    refine squeeze_zero_norm (fun p => ?_) h
    rw [shorten, norm_mul, norm_real, Real.norm_of_nonneg (le_max_left _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (max_le zero_le_one (sub_le_self _ (by positivity)))
  · have h : ContinuousAt (fun p : ℂ × ℂ => 1 - ‖p.2‖ / ‖p.1‖) (v, w) :=
      continuousAt_const.sub
        (continuousAt_snd.norm.div continuousAt_fst.norm (norm_ne_zero_iff.2 hv))
    exact (continuous_ofReal.continuousAt.comp (continuousAt_const.max h)).mul continuousAt_fst

theorem shorten_eq_zero {v w : ℂ} (h : ‖v‖ ≤ ‖w‖) : shorten v w = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact zero_shorten w
  · rw [shorten, max_eq_left, ofReal_zero, zero_mul]
    exact sub_nonpos.2 ((one_le_div (norm_pos_iff.2 hv)).2 h)

/-- A point of the disk stays in it when its distance from another one is shortened. -/
theorem add_shorten_mem (c a : closedBall (0 : ℂ) 1) (w : ℂ) :
    c + shorten (a - c) w ∈ closedBall (0 : ℂ) 1 := by
  set t := max 0 (1 - ‖w‖ / ‖(a - c : ℂ)‖)
  have ht : t ≤ 1 := max_le zero_le_one (sub_le_self _ (by positivity))
  have h := (convex_closedBall (0 : ℂ) 1) c.2 a.2 (sub_nonneg.2 ht) (le_max_left _ _)
    (sub_add_cancel 1 t)
  rw [real_smul, real_smul, ofReal_sub, ofReal_one] at h
  rwa [show (c + shorten (a - c) w : ℂ) = (1 - t) * c + t * a by rw [shorten]; ring]

/-- The retraction of the product of the disks onto their wedge: each of the two points moves to the
common point by the distance of the other one from it. -/
def collapse (c d : closedBall (0 : ℂ) 1) :
    C(closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1, Wedge c d) where
  toFun p := ⟨(⟨_, add_shorten_mem c p.1 (p.2 - d)⟩, ⟨_, add_shorten_mem d p.2 (p.1 - c)⟩), by
    simp only [Subtype.ext_iff, add_eq_left]
    exact (le_total ‖(p.1 - c : ℂ)‖ ‖(p.2 - d : ℂ)‖).imp shorten_eq_zero shorten_eq_zero⟩
  continuous_toFun := by
    have h1 : Continuous fun p : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 => (p.1 - c : ℂ) := by
      fun_prop
    have h2 : Continuous fun p : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 => (p.2 - d : ℂ) := by
      fun_prop
    exact (((continuous_const.add (continuous_shorten.comp (h1.prodMk h2))).subtype_mk _).prodMk
      ((continuous_const.add (continuous_shorten.comp (h2.prodMk h1))).subtype_mk _)).subtype_mk _

variable {c d : closedBall (0 : ℂ) 1}

theorem collapse_coe (p : Wedge c d) : collapse c d p = p := by
  obtain ⟨⟨a, b⟩, h⟩ := p
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · change (c : ℂ) + shorten (a - c) (b - d) = a
    rcases h with rfl | rfl <;> simp [shorten]
  · change (d : ℂ) + shorten (b - d) (a - c) = b
    rcases h with rfl | rfl <;> simp [shorten]

/-- The point of the segment from `a` to `b` at the time `s`. -/
def segment (a b : closedBall (0 : ℂ) 1) (s : unitInterval) : closedBall (0 : ℂ) 1 :=
  ⟨_, convex_closedBall (0 : ℂ) 1 a.2 b.2 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel 1 (s : ℝ))⟩

/-- Two maps to the wedge are joined by a homotopy that is constant where they agree. -/
theorem exists_homotopy {Y : Type*} [TopologicalSpace Y] (F G : C(Y, Wedge c d)) :
    ∃ H : F.Homotopy G, ∀ s y, F y = G y → H (s, y) = F y := by
  have h (a : closedBall (0 : ℂ) 1) (s : unitInterval) : segment a a s = a :=
    Subtype.ext (by simp [segment, ← add_mul])
  refine ⟨{
    toFun p := collapse c d
      (segment (F p.2).1.1 (G p.2).1.1 p.1, segment (F p.2).1.2 (G p.2).1.2 p.1)
    continuous_toFun := ?_
    map_zero_left := fun y => ?_
    map_one_left := fun y => ?_ }, fun s y e => ?_⟩
  · refine (collapse c d).continuous.comp (Continuous.prodMk ?_ ?_) <;>
      exact Continuous.subtype_mk (by fun_prop) _
  · simp [segment, collapse_coe]
  · simp [segment, collapse_coe]
  · change collapse c d (segment (F y).1.1 (G y).1.1 s, segment (F y).1.2 (G y).1.2 s) = F y
    rw [← e, h, h]
    exact collapse_coe _

end Published2.Links.PolygonSplice

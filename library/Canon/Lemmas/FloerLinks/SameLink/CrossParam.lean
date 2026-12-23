/-
The parameters of the crossings of a drawn diagram.
-/
import Canon.Lemmas.FloerLinks.SameLink.Interface
import Mathlib.Analysis.Convex.Join

/-!
# The parameters of crossings

The two segments of a crossing of a drawn diagram meet in one point, inside both; this gives a
parameter on each.  Away from these parameters two segments meet at most in common ends.

## Main definitions

* `FloerLinks.SameLink.overParam`, `FloerLinks.SameLink.underParam`: the parameters.

## Main results

* `FloerLinks.SameLink.eq_params_of_crossesAt`: they are unique.
* `FloerLinks.SameLink.point_eq_cases`: a common point of two segments.
* `FloerLinks.SameLink.mem_branch_of_mem_hull`: the over segment in a smaller quadrilateral.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.SameLink

/-- The point at the parameter `s` of the segment `e`. -/
def point (D : DrawnDiagram) (e : Fin D.numEdges) (s : ℝ) : ℝ × ℝ :=
  lineMap (D.tail e) (D.head e) s

variable {D : DrawnDiagram}

/-- The point at zero is the tail. -/
@[simp]
theorem point_zero (e : Fin D.numEdges) : point D e 0 = D.tail e := lineMap_apply_zero _ _

/-- The point at one is the head. -/
@[simp]
theorem point_one (e : Fin D.numEdges) : point D e 1 = D.head e := lineMap_apply_one _ _

/-- A segment runs through its points once. -/
theorem point_injective (e : Fin D.numEdges) : Function.Injective (point D e) :=
  lineMap_injective ℝ (D.tail_ne_head e)

/-- The points at parameters of the unit interval make the segment. -/
theorem mem_segment_iff {e : Fin D.numEdges} {z : ℝ × ℝ} :
    z ∈ segment ℝ (D.tail e) (D.head e) ↔ ∃ s ∈ Icc (0 : ℝ) 1, point D e s = z := by
  rw [segment_eq_image_lineMap]
  rfl

/-- A point of the segment as a multiple of its direction. -/
theorem point_eq (e : Fin D.numEdges) (s : ℝ) :
    point D e s = D.tail e + s • (D.head e - D.tail e) := by
  rw [point, lineMap_apply_module', add_comm]

/-- Each crossing has its two parameters. -/
theorem exists_params (D : DrawnDiagram) (c : Fin D.numCrossings) :
    ∃ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 ∧ CrossesAt D c q.1 q.2 := by
  obtain ⟨x, hx, hx'⟩ := (D.crosses c).2
  rw [openSegment_eq_image_lineMap] at hx hx'
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, e⟩ := hx'
  exact ⟨(s, t), hs, ht, e.symm⟩

/-- The parameter of the crossing on its over segment. -/
def overParam (D : DrawnDiagram) (c : Fin D.numCrossings) : ℝ :=
  (exists_params D c).choose.1

/-- The parameter of the crossing on its under segment. -/
def underParam (D : DrawnDiagram) (c : Fin D.numCrossings) : ℝ :=
  (exists_params D c).choose.2

/-- The parameter lies inside. -/
theorem overParam_mem (c : Fin D.numCrossings) : overParam D c ∈ Ioo (0 : ℝ) 1 :=
  (exists_params D c).choose_spec.1

/-- The parameter lies inside. -/
theorem underParam_mem (c : Fin D.numCrossings) : underParam D c ∈ Ioo (0 : ℝ) 1 :=
  (exists_params D c).choose_spec.2.1

/-- The two parameters give one point. -/
theorem point_overParam (c : Fin D.numCrossings) :
    point D (D.overEdge c) (overParam D c) = point D (D.underEdge c) (underParam D c) :=
  (exists_params D c).choose_spec.2.2

/-- The determinant is linear in the scalars. -/
theorem det2_smul_smul (a b : ℝ) (u v : ℝ × ℝ) : det2 (a • u) (b • v) = a * b * det2 u v := by
  simp [det2]
  ring

/-- The lines of a crossing meet once. -/
theorem eq_params_of_crossesAt {c : Fin D.numCrossings} {s s' : ℝ} (h : CrossesAt D c s s') :
    s = overParam D c ∧ s' = underParam D c := by
  have h₀ := point_overParam (D := D) c
  change point D (D.overEdge c) s = point D (D.underEdge c) s' at h
  rw [point_eq, point_eq] at h h₀
  have hd := (D.crosses c).1
  generalize D.head (D.overEdge c) - D.tail (D.overEdge c) = u at *
  generalize D.head (D.underEdge c) - D.tail (D.underEdge c) = v at *
  have e : (s - overParam D c) • u = (s' - underParam D c) • v := by
    have := congr_arg₂ (· - ·) h h₀
    simp only [add_sub_add_left_eq_sub, ← sub_smul] at this
    exact this
  have e₁ := congrArg (fun w => det2 w v) e
  have e₂ := congrArg (fun w => det2 u w) e
  simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e₁ e₂ hd
  have k₁ : (s - overParam D c) * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination e₁
  have k₂ : (s' - underParam D c) * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination -e₂
  exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 k₁).resolve_right hd),
    sub_eq_zero.1 ((mul_eq_zero.1 k₂).resolve_right hd)⟩

/-- A common point of two different segments is a common end or the point of their crossing. -/
theorem point_eq_cases {e e' : Fin D.numEdges} (hne : e ≠ e') {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (h : point D e s = point D e' s') :
    ((s = 0 ∨ s = 1) ∧ (s' = 0 ∨ s' = 1)) ∨
      ∃ c, (e = D.overEdge c ∧ e' = D.underEdge c ∧ s = overParam D c ∧ s' = underParam D c) ∨
        (e = D.underEdge c ∧ e' = D.overEdge c ∧ s = underParam D c ∧ s' = overParam D c) := by
  by_cases hc : ∀ c, ¬(D.overEdge c = e ∧ D.underEdge c = e') ∧
      ¬(D.overEdge c = e' ∧ D.underEdge c = e)
  · obtain ⟨h₁, h₂⟩ := D.meet e e' hne hc
      ⟨mem_segment_iff.2 ⟨s, hs, rfl⟩, mem_segment_iff.2 ⟨s', hs', h.symm⟩⟩
    have key : ∀ (f : Fin D.numEdges) (r : ℝ),
        point D f r ∈ ({D.tail f, D.head f} : Set (ℝ × ℝ)) → r = 0 ∨ r = 1 := by
      rintro f r (hr | hr)
      · exact Or.inl (point_injective f (hr.trans (point_zero f).symm))
      · exact Or.inr (point_injective f (hr.trans (point_one f).symm))
    exact Or.inl ⟨key e s h₁, key e' s' (h ▸ h₂)⟩
  · rw [not_forall] at hc
    obtain ⟨c, hc⟩ := hc
    rcases not_and_or.1 hc with hc | hc <;> obtain ⟨rfl, rfl⟩ := not_not.1 hc
    · obtain ⟨h₁, h₂⟩ := eq_params_of_crossesAt (c := c) h
      exact Or.inr ⟨c, Or.inl ⟨rfl, rfl, h₁, h₂⟩⟩
    · obtain ⟨h₁, h₂⟩ := eq_params_of_crossesAt (c := c) h.symm
      exact Or.inr ⟨c, Or.inr ⟨rfl, rfl, h₂, h₁⟩⟩

/-- If two segments cross at the parameters `s`, `s'` and `[a, b]` and `[a', b']` contain these,
the line of the first meets the quadrilateral of the points at `a`, `b`, `a'`, `b'` between `a`
and `b` only. -/
theorem mem_branch_of_mem_hull {e f : Fin D.numEdges} {s s' a b a' b' r : ℝ}
    (hd : det2 (D.head e - D.tail e) (D.head f - D.tail f) ≠ 0)
    (hX : point D e s = point D f s') (hs : s ∈ Icc a b)
    (hr : point D e r ∈ convexHull ℝ
      ({point D e a, point D e b, point D f a', point D f b'} : Set (ℝ × ℝ))) :
    r ∈ Icc a b := by
  rw [← convexJoin_segments, mem_convexJoin] at hr
  obtain ⟨x, hx, y, hy, hz⟩ := hr
  rw [segment_eq_image] at hx hy hz
  obtain ⟨i, hi, rfl⟩ := hx
  obtain ⟨j, hj, rfl⟩ := hy
  obtain ⟨l, hl, hz⟩ := hz
  simp only [point_eq] at hX hz
  set u := D.head e - D.tail e
  set v := D.head f - D.tail f
  set p := (1 - i) * a + i * b with hp
  set q := (1 - j) * a' + j * b' with hq
  have e₀ : ((1 - l) * (p - s) - (r - s)) • u + (l * (q - s')) • v = 0 := by
    linear_combination (norm := module) hz + l • hX
  have e₂ := congrArg (fun w => det2 w v) e₀
  simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at e₂ hd
  have k₂ : ((1 - l) * (p - s) - (r - s)) * (u.1 * v.2 - u.2 * v.1) = 0 := by linarith
  have hr' := (mul_eq_zero.1 k₂).resolve_right hd
  have hps : p ∈ Icc a b := by
    have hab : a ≤ b := hs.1.trans hs.2
    constructor <;> nlinarith [hi.1, hi.2]
  have : r = (1 - l) * p + l * s := by linarith
  constructor <;> rw [this] <;> nlinarith [hl.1, hl.2, hps.1, hps.2, hs.1, hs.2]

end FloerLinks.SameLink

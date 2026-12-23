import Canon.Lemmas.Tangle.Curves
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Curves in the unit ball and their projections

Families of curves in the closed unit ball of `ℝ³` with end points on the unit circle of the
plane `y = 0`, and the double points of their projections to this plane.

The conditions on a family of curves are stated for the bare maps: `BallCurves.IsTangle` says that
`k` maps `ℝ → ℝ³` and `l` periodic maps embed `k` intervals and `l` circles in the ball, with the
end points on the great circle, `BallCurves.IsGeneric` that the projection along the `y`-axis is
generic, and `BallCurves.IsMarking` that a set of points of the plane marks the projection, every
segment between two double points containing a mark.

The examples are parabolic arcs `BallCurves.quadArc` and the round circle of radius `1 / 2`:

* `chordArcs`: one straight arc;
* `crossArcs`: two arcs whose projections cross once;
* `claspArcs`: two arcs whose projections cross twice;
* `touchArcs`: two arcs whose projections touch;
* `meetArcs`: two arcs that meet in the ball;
* `tangentArcs`, `axisArcs`: arcs that touch the sphere or end off the great circle;
* `ringCircles`: a round circle;
* `bowArcs`, `ringCircles`: an arc and a round circle whose projections cross twice.
-/

open Set
open scoped ContDiff

namespace BallCurves

variable {k l : ℕ}

/-! ### Families of curves in the ball -/

/-- The open unit ball of `ℝ³`. -/
def openBall : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1}

/-- The great circle in which the plane `y = 0` meets the unit sphere of `ℝ³`. -/
def greatCircle : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 = 0 ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1}

/-- The maps `arc i`, restricted to `[0, 1]`, and the maps `circle j` embed `k` intervals and `l`
circles in the closed unit ball: they are smooth with nowhere vanishing velocity, the maps
`circle j` have period `1`, no point is reached twice, the end points of the intervals lie on the
great circle and all other points in the open ball. -/
structure IsTangle (arc : Fin k → ℝ → ℝ × ℝ × ℝ) (circle : Fin l → ℝ → ℝ × ℝ × ℝ) : Prop where
  arc_contDiff : ∀ i, ContDiff ℝ ∞ (arc i)
  circle_contDiff : ∀ j, ContDiff ℝ ∞ (circle j)
  circle_periodic : ∀ j, Function.Periodic (circle j) 1
  arc_deriv_ne_zero : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (arc i) t ≠ 0
  circle_deriv_ne_zero : ∀ j t, deriv (circle j) t ≠ 0
  arc_injective : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    arc i t = arc i' t' → i = i' ∧ t = t'
  circle_injective : ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
    circle j t = circle j' t' → j = j' ∧ t = t'
  arc_ne_circle : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t', arc i t ≠ circle j t'
  arc_mem_openBall : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, arc i t ∈ openBall
  circle_mem_openBall : ∀ j t, circle j t ∈ openBall
  arc_zero_mem : ∀ i, arc i 0 ∈ greatCircle
  arc_one_mem : ∀ i, arc i 1 ∈ greatCircle

variable (arc : Fin k → ℝ → ℝ × ℝ × ℝ) (circle : Fin l → ℝ → ℝ × ℝ × ℝ)

/-- The union of the images of the curves. -/
def carrier : Set (ℝ × ℝ × ℝ) :=
  (⋃ i, arc i '' Icc (0 : ℝ) 1) ∪ ⋃ j, range (circle j)

/-- The curve with a given index: `arc i` for `Sum.inl i` and `circle j` for `Sum.inr j`. -/
def curve (x : Fin k ⊕ Fin l) : ℝ → ℝ × ℝ × ℝ :=
  Sum.elim arc circle x

/-- The parameters of the curve with a given index: `[0, 1]` for an arc, all real numbers for a
circle. -/
def parameters (x : Fin k ⊕ Fin l) : Set ℝ :=
  Sum.elim (fun _ => Icc (0 : ℝ) 1) (fun _ => univ) x

/-- The points of the curves together with the velocity vectors at them. -/
def jets : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {j | ∃ x, ∃ t ∈ parameters x, j = (curve arc circle x t, deriv (curve arc circle x) t)}

/-- The projection of `ℝ³` along the `y`-axis onto the `(x, z)`-plane. -/
def proj (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.2.2)

/-- The projection of the curves is generic: no projected velocity vanishes, two distinct points
over one point of the plane have independent projected velocities, and at most two points lie
over any point of the plane. -/
def IsGeneric : Prop :=
  (∀ j ∈ jets arc circle, proj j.2 ≠ 0) ∧
  (∀ j ∈ jets arc circle, ∀ j' ∈ jets arc circle, j.1 ≠ j'.1 → proj j.1 = proj j'.1 →
    (proj j.2).1 * (proj j'.2).2 - (proj j.2).2 * (proj j'.2).1 ≠ 0) ∧
  ∀ p ∈ carrier arc circle, ∀ q ∈ carrier arc circle, ∀ r ∈ carrier arc circle,
    proj p = proj q → proj q = proj r → p = q ∨ q = r ∨ p = r

/-- The points of the plane over which lie two distinct points of the curves. -/
def crossings : Set (ℝ × ℝ) :=
  {c | ∃ p ∈ carrier arc circle, ∃ q ∈ carrier arc circle, p ≠ q ∧ proj p = c ∧ proj q = c}

/-- The set `marks` marks the projection of the curves: the projection is generic, the marks are
finitely many points of it, among them the end points of the arcs, and every segment between two
double points contains a mark. -/
structure IsMarking (marks : Set (ℝ × ℝ)) : Prop where
  generic : IsGeneric arc circle
  finite_marks : marks.Finite
  marks_subset : marks ⊆ proj '' carrier arc circle
  boundary_mem : ∀ i, proj (arc i 0) ∈ marks ∧ proj (arc i 1) ∈ marks
  exists_mark : ∀ (x : Fin k ⊕ Fin l), ∀ s ∈ parameters x, ∀ t ∈ parameters x, s < t →
    proj (curve arc circle x s) ∈ crossings arc circle →
    proj (curve arc circle x t) ∈ crossings arc circle →
    (∀ u ∈ Ioo s t, proj (curve arc circle x u) ∉ crossings arc circle) →
    ∃ u ∈ Ioo s t, proj (curve arc circle x u) ∈ marks

variable {arc circle}

/-- A point lies on the curves exactly when it is the point of a curve at one of its
parameters. -/
theorem mem_carrier_iff {p : ℝ × ℝ × ℝ} :
    p ∈ carrier arc circle ↔ ∃ x, ∃ t ∈ parameters x, curve arc circle x t = p := by
  constructor
  · rintro (hp | hp)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact ⟨Sum.inl i, t, ht, rfl⟩
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      exact ⟨Sum.inr j, t, mem_univ t, rfl⟩
  · rintro ⟨x | x, t, ht, rfl⟩
    · exact Or.inl (mem_iUnion.2 ⟨x, t, ht, rfl⟩)
    · exact Or.inr (mem_iUnion.2 ⟨x, t, rfl⟩)

/-- The projected velocities do not vanish when they do not vanish along each curve. -/
theorem proj_velocity_ne_zero_of
    (hv : ∀ x, ∀ t ∈ parameters x, proj (deriv (curve arc circle x) t) ≠ 0) :
    ∀ j ∈ jets arc circle, proj j.2 ≠ 0 := by
  rintro _ ⟨x, t, ht, rfl⟩
  exact hv x t ht

/-- At most two points lie over a point of the plane when each curve has an injective projection
and there are at most two curves. -/
theorem no_triple_of
    (hinj : ∀ x, ∀ s ∈ parameters x, ∀ t ∈ parameters x,
      proj (curve arc circle x s) = proj (curve arc circle x t) →
        curve arc circle x s = curve arc circle x t)
    (htri : ∀ x y z : Fin k ⊕ Fin l, x = y ∨ y = z ∨ x = z) :
    ∀ p ∈ carrier arc circle, ∀ q ∈ carrier arc circle, ∀ r ∈ carrier arc circle,
      proj p = proj q → proj q = proj r → p = q ∨ q = r ∨ p = r := by
  intro p hp q hq r hr hpq hqr
  obtain ⟨x, s, hs, rfl⟩ := mem_carrier_iff.1 hp
  obtain ⟨y, t, ht, rfl⟩ := mem_carrier_iff.1 hq
  obtain ⟨z, u, hu, rfl⟩ := mem_carrier_iff.1 hr
  rcases htri x y z with h | h | h
  · subst h
    exact Or.inl (hinj x s hs t ht hpq)
  · subst h
    exact Or.inr (Or.inl (hinj y t ht u hu hqr))
  · subst h
    exact Or.inr (Or.inr (hinj x s hs u hu (hpq.trans hqr)))

/-- A criterion for a generic projection: the projected velocities do not vanish, each curve has
an injective projection, projections of different curves cross transversally, and there are at
most two curves. -/
theorem isGeneric_of
    (hv : ∀ x, ∀ t ∈ parameters x, proj (deriv (curve arc circle x) t) ≠ 0)
    (hinj : ∀ x, ∀ s ∈ parameters x, ∀ t ∈ parameters x,
      proj (curve arc circle x s) = proj (curve arc circle x t) →
        curve arc circle x s = curve arc circle x t)
    (hdet : ∀ x y, x ≠ y → ∀ s ∈ parameters x, ∀ t ∈ parameters y,
      proj (curve arc circle x s) = proj (curve arc circle y t) →
        (proj (deriv (curve arc circle x) s)).1 * (proj (deriv (curve arc circle y) t)).2 -
          (proj (deriv (curve arc circle x) s)).2 * (proj (deriv (curve arc circle y) t)).1 ≠ 0)
    (htri : ∀ x y z : Fin k ⊕ Fin l, x = y ∨ y = z ∨ x = z) : IsGeneric arc circle := by
  refine ⟨proj_velocity_ne_zero_of hv, ?_, no_triple_of hinj htri⟩
  rintro _ ⟨x, s, hs, rfl⟩ _ ⟨y, t, ht, rfl⟩ hne hproj
  by_cases hxy : x = y
  · subst hxy
    exact absurd (hinj x s hs t ht hproj) hne
  · exact hdet x y hxy s hs t ht hproj

/-- When each curve has an injective projection, a double point of the projection lies under two
different curves. -/
theorem mem_crossings_iff
    (hinj : ∀ x, ∀ s ∈ parameters x, ∀ t ∈ parameters x,
      proj (curve arc circle x s) = proj (curve arc circle x t) →
        curve arc circle x s = curve arc circle x t) {c : ℝ × ℝ} :
    c ∈ crossings arc circle ↔ ∃ x y, x ≠ y ∧ ∃ s ∈ parameters x, ∃ t ∈ parameters y,
      curve arc circle x s ≠ curve arc circle y t ∧
        proj (curve arc circle x s) = c ∧ proj (curve arc circle y t) = c := by
  constructor
  · rintro ⟨p, hp, q, hq, hne, rfl, hq'⟩
    obtain ⟨x, s, hs, rfl⟩ := mem_carrier_iff.1 hp
    obtain ⟨y, t, ht, rfl⟩ := mem_carrier_iff.1 hq
    refine ⟨x, y, ?_, s, hs, t, ht, hne, rfl, hq'⟩
    rintro rfl
    exact hne (hinj x s hs t ht hq'.symm)
  · rintro ⟨x, y, -, s, hs, t, ht, hne, h1, h2⟩
    exact ⟨_, mem_carrier_iff.2 ⟨x, s, hs, rfl⟩, _, mem_carrier_iff.2 ⟨y, t, ht, rfl⟩, hne, h1, h2⟩

/-! ### Parabolic arcs -/

/-- The parabolic arc `t ↦ (a u, b (1 - u²), c + e u + d u²)` with `u = 2 t - 1`, which runs from
`(-a, 0, c - e + d)` at `t = 0` to `(a, 0, c + e + d)` at `t = 1`. -/
def quadArc (a b c e d : ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (a * (2 * t - 1), b * (1 - (2 * t - 1) ^ 2), c + e * (2 * t - 1) + d * (2 * t - 1) ^ 2)

/-- A parabolic arc is a smooth curve. -/
theorem contDiff_quadArc (a b c e d : ℝ) : ContDiff ℝ ∞ (quadArc a b c e d) := by
  unfold quadArc
  fun_prop

/-- The velocity of a parabolic arc. -/
theorem hasDerivAt_quadArc (a b c e d t : ℝ) :
    HasDerivAt (quadArc a b c e d)
      (2 * a, -(4 * b * (2 * t - 1)), 2 * e + 4 * d * (2 * t - 1)) t := by
  have hu : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
  have hu2 : HasDerivAt (fun t : ℝ => (2 * t - 1) ^ 2) (4 * (2 * t - 1)) t :=
    (hu.pow 2).congr_deriv (by ring)
  have h1 : HasDerivAt (fun t : ℝ => a * (2 * t - 1)) (2 * a) t :=
    (hu.const_mul a).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => b * (1 - (2 * t - 1) ^ 2)) (-(4 * b * (2 * t - 1))) t :=
    ((hu2.const_sub 1).const_mul b).congr_deriv (by ring)
  have h3 : HasDerivAt (fun t : ℝ => c + e * (2 * t - 1) + d * (2 * t - 1) ^ 2)
      (2 * e + 4 * d * (2 * t - 1)) t :=
    (((hu.const_mul e).const_add c).add (hu2.const_mul d)).congr_deriv (by ring)
  exact h1.prodMk (h2.prodMk h3)

/-- The velocity of a parabolic arc. -/
theorem deriv_quadArc (a b c e d t : ℝ) :
    deriv (quadArc a b c e d) t = (2 * a, -(4 * b * (2 * t - 1)), 2 * e + 4 * d * (2 * t - 1)) :=
  (hasDerivAt_quadArc a b c e d t).deriv

/-- The velocity of a parabolic arc with `a ≠ 0` never vanishes. -/
theorem deriv_quadArc_ne_zero {a : ℝ} (ha : a ≠ 0) (b c e d t : ℝ) :
    deriv (quadArc a b c e d) t ≠ 0 := by
  rw [deriv_quadArc]
  intro h0
  have h1 : 2 * a = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h0
  exact ha (by linarith)

/-- The first coordinate separates the points of a parabolic arc with `a ≠ 0`. -/
theorem quadArc_fst_injective {a : ℝ} (ha : a ≠ 0) (b c e d : ℝ) {s t : ℝ}
    (h : (quadArc a b c e d s).1 = (quadArc a b c e d t).1) : s = t := by
  have h1 : a * (2 * s - 1) = a * (2 * t - 1) := h
  have h2 : 2 * s - 1 = 2 * t - 1 := mul_left_cancel₀ ha h1
  linarith

/-- For a parameter strictly between `0` and `1` the number `u = 2 t - 1` has `u² < 1`. -/
theorem sq_lt_one_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : (2 * t - 1) ^ 2 < 1 := by
  obtain ⟨h0, h1⟩ := ht
  nlinarith

/-- For a parameter between `0` and `1` the number `u = 2 t - 1` has `u² ≤ 1`. -/
theorem sq_le_one_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (2 * t - 1) ^ 2 ≤ 1 := by
  obtain ⟨h0, h1⟩ := ht
  nlinarith

/-- The straight chord from `(-1, 0, 0)` to `(1, 0, 0)`, as a parabolic arc. -/
theorem quadArc_chord (t : ℝ) : quadArc 1 0 0 0 0 t = (2 * t - 1, 0, 0) := by
  simp [quadArc]

/-- The interior of the chord lies in the open ball. -/
theorem quadArc_chord_mem_openBall {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    quadArc 1 0 0 0 0 t ∈ openBall := by
  have h := sq_lt_one_of_mem_Ioo ht
  simp only [quadArc_chord, openBall, mem_ofPred_eq]
  nlinarith

/-- The chord starts on the great circle. -/
theorem quadArc_chord_zero_mem : quadArc 1 0 0 0 0 0 ∈ greatCircle := by
  norm_num [quadArc, greatCircle]

/-- The chord ends on the great circle. -/
theorem quadArc_chord_one_mem : quadArc 1 0 0 0 0 1 ∈ greatCircle := by
  norm_num [quadArc, greatCircle]

/-! ### The chord and a second parabolic arc -/

/-- Every three indices of a family of two curves contain a repetition. -/
theorem two_arcs_tri (x y z : Fin 2 ⊕ Fin 0) : x = y ∨ y = z ∨ x = z := by
  revert x y z
  decide

section ChordPair

variable {a b c e d : ℝ} {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ}

/-- The chord and a parabolic arc with `a ≠ 0` that lies in the ball, ends on the great circle
and does not meet the chord form a tangle. -/
theorem isTangle_chordPair (ha : a ≠ 0)
    (hball : ∀ t ∈ Ioo (0 : ℝ) 1, quadArc a b c e d t ∈ openBall)
    (h0 : quadArc a b c e d 0 ∈ greatCircle) (h1 : quadArc a b c e d 1 ∈ greatCircle)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, quadArc 1 0 0 0 0 s ≠ quadArc a b c e d t) :
    IsTangle ![quadArc 1 0 0 0 0, quadArc a b c e d] circle where
  arc_contDiff i := by
    fin_cases i
    · exact contDiff_quadArc 1 0 0 0 0
    · exact contDiff_quadArc a b c e d
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i t _ := by
    fin_cases i
    · exact deriv_quadArc_ne_zero one_ne_zero 0 0 0 0 t
    · exact deriv_quadArc_ne_zero ha b c e d t
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' t ht t' ht' h := by
    fin_cases i <;> fin_cases i'
    · exact ⟨rfl, quadArc_fst_injective one_ne_zero 0 0 0 0 (congrArg Prod.fst h)⟩
    · exact absurd h (hne t ht t' ht')
    · exact absurd h.symm (hne t' ht' t ht)
    · exact ⟨rfl, quadArc_fst_injective ha b c e d (congrArg Prod.fst h)⟩
  circle_injective j := j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_openBall i t ht := by
    fin_cases i
    · exact quadArc_chord_mem_openBall ht
    · exact hball t ht
  circle_mem_openBall j := j.elim0
  arc_zero_mem i := by
    fin_cases i
    · exact quadArc_chord_zero_mem
    · exact h0
  arc_one_mem i := by
    fin_cases i
    · exact quadArc_chord_one_mem
    · exact h1

/-- Each of the two arcs of such a pair has an injective projection. -/
theorem chordPair_proj_injective (ha : a ≠ 0) (x : Fin 2 ⊕ Fin 0) (s t : ℝ)
    (h : proj (curve ![quadArc 1 0 0 0 0, quadArc a b c e d] circle x s) =
      proj (curve ![quadArc 1 0 0 0 0, quadArc a b c e d] circle x t)) :
    curve ![quadArc 1 0 0 0 0, quadArc a b c e d] circle x s =
      curve ![quadArc 1 0 0 0 0, quadArc a b c e d] circle x t := by
  rcases x with i | j
  · fin_cases i
    · have h' : proj (quadArc 1 0 0 0 0 s) = proj (quadArc 1 0 0 0 0 t) := h
      have h2 := congrArg Prod.fst h'
      exact congrArg _ (quadArc_fst_injective one_ne_zero 0 0 0 0 h2)
    · have h' : proj (quadArc a b c e d s) = proj (quadArc a b c e d t) := h
      have h2 := congrArg Prod.fst h'
      exact congrArg _ (quadArc_fst_injective ha b c e d h2)
  · exact j.elim0

/-- Two parameters of one of the two arcs of such a pair over the same point of the plane are
equal. -/
theorem chordPair_param_injective (ha : a ≠ 0) (x : Fin 2 ⊕ Fin 0) (s t : ℝ)
    (h : proj (curve ![quadArc 1 0 0 0 0, quadArc a b c e d] circle x s) =
      proj (curve ![quadArc 1 0 0 0 0, quadArc a b c e d] circle x t)) : s = t := by
  rcases x with i | j
  · fin_cases i
    · have h' : proj (quadArc 1 0 0 0 0 s) = proj (quadArc 1 0 0 0 0 t) := h
      have h2 := congrArg Prod.fst h'
      exact quadArc_fst_injective one_ne_zero 0 0 0 0 h2
    · have h' : proj (quadArc a b c e d s) = proj (quadArc a b c e d t) := h
      have h2 := congrArg Prod.fst h'
      exact quadArc_fst_injective ha b c e d h2
  · exact j.elim0

/-- If the projections of the two arcs of such a pair have one double point only, no arc passes
twice over a double point. -/
theorem chordPair_unique (ha : a ≠ 0) {p₀ : ℝ × ℝ}
    (hc : crossings ![quadArc 1 0 0 0 0, quadArc a b c e d] circle = {p₀}) (x : Fin 2 ⊕ Fin 0)
    {s t : ℝ} (hst : s < t)
    (hs : proj (curve ![quadArc 1 0 0 0 0, quadArc a b c e d] circle x s) ∈
      crossings ![quadArc 1 0 0 0 0, quadArc a b c e d] circle)
    (ht : proj (curve ![quadArc 1 0 0 0 0, quadArc a b c e d] circle x t) ∈
      crossings ![quadArc 1 0 0 0 0, quadArc a b c e d] circle) : False := by
  rw [hc, mem_singleton_iff] at hs ht
  exact hst.ne (chordPair_param_injective ha x s t (hs.trans ht.symm))

/-- The projected velocities of the two arcs of such a pair do not vanish. -/
theorem chordPair_proj_deriv_ne_zero (ha : a ≠ 0) (x : Fin 2 ⊕ Fin 0) (t : ℝ) :
    proj (deriv (curve ![quadArc 1 0 0 0 0, quadArc a b c e d] circle x) t) ≠ 0 := by
  rcases x with i | j
  · fin_cases i
    · change proj (deriv (quadArc 1 0 0 0 0) t) ≠ 0
      rw [deriv_quadArc]
      intro h
      have := congrArg Prod.fst h
      norm_num [proj] at this
    · change proj (deriv (quadArc a b c e d) t) ≠ 0
      rw [deriv_quadArc]
      intro h
      have : 2 * a = 0 := congrArg Prod.fst h
      exact ha (by linarith)
  · exact j.elim0

/-- The projection of the chord and a second parabolic arc is generic when the second arc is not
horizontal where its projection meets the chord. -/
theorem isGeneric_chordPair (ha : a ≠ 0)
    (hdet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      proj (quadArc 1 0 0 0 0 s) = proj (quadArc a b c e d t) → 2 * e + 4 * d * (2 * t - 1) ≠ 0) :
    IsGeneric ![quadArc 1 0 0 0 0, quadArc a b c e d] circle := by
  refine isGeneric_of (fun x t _ => chordPair_proj_deriv_ne_zero ha x t)
    (fun x s _ t _ h => chordPair_proj_injective ha x s t h) ?_ two_arcs_tri
  rintro (i | j) (i' | j') hxy s hs t ht h
  · fin_cases i <;> fin_cases i'
    · exact absurd rfl hxy
    · change (proj (deriv (quadArc 1 0 0 0 0) s)).1 * (proj (deriv (quadArc a b c e d) t)).2 -
        (proj (deriv (quadArc 1 0 0 0 0) s)).2 * (proj (deriv (quadArc a b c e d) t)).1 ≠ 0
      have hd := hdet s hs t ht h
      rw [deriv_quadArc, deriv_quadArc]
      simp only [proj]
      intro h0
      apply hd
      linarith
    · change (proj (deriv (quadArc a b c e d) s)).1 * (proj (deriv (quadArc 1 0 0 0 0) t)).2 -
        (proj (deriv (quadArc a b c e d) s)).2 * (proj (deriv (quadArc 1 0 0 0 0) t)).1 ≠ 0
      have hd := hdet t ht s hs h.symm
      rw [deriv_quadArc, deriv_quadArc]
      simp only [proj]
      intro h0
      apply hd
      linarith
    · exact absurd rfl hxy
  · exact j'.elim0
  · exact j.elim0
  · exact j.elim0

/-- The double points of the projection of the chord and a second parabolic arc that does not
meet it are the points under both arcs. -/
theorem mem_crossings_chordPair (ha : a ≠ 0)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, quadArc 1 0 0 0 0 s ≠ quadArc a b c e d t)
    {p : ℝ × ℝ} :
    p ∈ crossings ![quadArc 1 0 0 0 0, quadArc a b c e d] circle ↔
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
        proj (quadArc 1 0 0 0 0 s) = p ∧ proj (quadArc a b c e d t) = p := by
  rw [mem_crossings_iff (fun x s _ t _ h => chordPair_proj_injective ha x s t h)]
  constructor
  · rintro ⟨i | j, i' | j', hxy, s, hs, t, ht, -, h1, h2⟩
    · fin_cases i <;> fin_cases i'
      · exact absurd rfl hxy
      · exact ⟨s, hs, t, ht, h1, h2⟩
      · exact ⟨t, ht, s, hs, h2, h1⟩
      · exact absurd rfl hxy
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  · rintro ⟨s, hs, t, ht, h1, h2⟩
    exact ⟨Sum.inl 0, Sum.inl 1, by decide, s, hs, t, ht, hne s hs t ht, h1, h2⟩

end ChordPair

/-! ### Two arcs whose projections cross once -/

/-- The chord and the arc `u ↦ (3 u / 5, (1 - u²) / 4, 4 u / 5)`, which passes behind it. -/
noncomputable def crossArcs : Fin 2 → ℝ → ℝ × ℝ × ℝ :=
  ![quadArc 1 0 0 0 0, quadArc (3 / 5) (1 / 4) 0 (4 / 5) 0]

/-- The arc `u ↦ (3 u / 5, (1 - u²) / 4, 4 u / 5)` lies in the open ball between its end points. -/
theorem cross_mem_openBall {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    quadArc (3 / 5) (1 / 4) 0 (4 / 5) 0 t ∈ openBall := by
  have h := sq_lt_one_of_mem_Ioo ht
  simp only [quadArc, openBall, mem_ofPred_eq]
  nlinarith [mul_pos (sub_pos.2 h) (by positivity : (0 : ℝ) < 15 + (2 * t - 1) ^ 2)]

/-- The chord and the arc `u ↦ (3 u / 5, (1 - u²) / 4, 4 u / 5)` have no common point. -/
theorem cross_ne (s t : ℝ) : quadArc 1 0 0 0 0 s ≠ quadArc (3 / 5) (1 / 4) 0 (4 / 5) 0 t := by
  intro h
  have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  simp only [quadArc] at hy hz
  have hu : 2 * t - 1 = 0 := by linarith
  rw [hu] at hy
  norm_num at hy

/-- The projections of the chord and of the arc `u ↦ (3 u / 5, (1 - u²) / 4, 4 u / 5)` agree exactly
at the middle parameters `s = t = 1 / 2`. -/
theorem cross_proj_eq_iff {s t : ℝ} :
    proj (quadArc 1 0 0 0 0 s) = proj (quadArc (3 / 5) (1 / 4) 0 (4 / 5) 0 t) ↔
      s = 1 / 2 ∧ t = 1 / 2 := by
  simp only [proj, quadArc, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- The two arcs form a tangle. -/
theorem isTangle_cross {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} : IsTangle crossArcs circle :=
  isTangle_chordPair (by norm_num) (fun _ ht => cross_mem_openBall ht)
    (by norm_num [quadArc, greatCircle]) (by norm_num [quadArc, greatCircle])
    (fun s _ t _ => cross_ne s t)

/-- The projection of the two arcs is generic. -/
theorem isGeneric_cross {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} : IsGeneric crossArcs circle :=
  isGeneric_chordPair (by norm_num) (fun s _ t _ _ => by norm_num)

/-- The projections of the two arcs cross at the centre only. -/
theorem crossings_cross {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} :
    crossings crossArcs circle = {((0 : ℝ), (0 : ℝ))} := by
  ext p
  rw [crossArcs, mem_crossings_chordPair (by norm_num) (fun s _ t _ => cross_ne s t),
    mem_singleton_iff]
  constructor
  · rintro ⟨s, -, t, -, h1, h2⟩
    obtain ⟨rfl, rfl⟩ := cross_proj_eq_iff.1 (h1.trans h2.symm)
    rw [← h1]
    norm_num [proj, quadArc]
  · rintro rfl
    exact ⟨1 / 2, by norm_num, 1 / 2, by norm_num, by norm_num [proj, quadArc],
      by norm_num [proj, quadArc]⟩

/-- The four end points of the two arcs mark their projection. -/
theorem isMarking_cross {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} :
    IsMarking crossArcs circle
      {((-1 : ℝ), (0 : ℝ)), (1, 0), (-3 / 5, -4 / 5), (3 / 5, 4 / 5)} where
  generic := isGeneric_cross
  finite_marks := by simp
  marks_subset := by
    rintro p (rfl | rfl | rfl | rfl)
    · exact ⟨_, mem_carrier_iff.2 ⟨Sum.inl 0, 0, by norm_num [parameters], rfl⟩,
        by norm_num [curve, crossArcs, proj, quadArc]⟩
    · exact ⟨_, mem_carrier_iff.2 ⟨Sum.inl 0, 1, by norm_num [parameters], rfl⟩,
        by norm_num [curve, crossArcs, proj, quadArc]⟩
    · exact ⟨_, mem_carrier_iff.2 ⟨Sum.inl 1, 0, by norm_num [parameters], rfl⟩,
        by norm_num [curve, crossArcs, proj, quadArc]⟩
    · exact ⟨_, mem_carrier_iff.2 ⟨Sum.inl 1, 1, by norm_num [parameters], rfl⟩,
        by norm_num [curve, crossArcs, proj, quadArc]⟩
  boundary_mem i := by
    fin_cases i <;> norm_num [crossArcs, proj, quadArc]
  exists_mark x s _ t _ hst hs ht _ :=
    (chordPair_unique (by norm_num) crossings_cross x hst hs ht).elim

/-! ### Two arcs whose projections cross twice -/

/-- The chord and the arc `u ↦ (4 u / 5, (1 - u²) / 5, (1 - 4 u²) / 5)`, which passes behind it
twice. -/
noncomputable def claspArcs : Fin 2 → ℝ → ℝ × ℝ × ℝ :=
  ![quadArc 1 0 0 0 0, quadArc (4 / 5) (1 / 5) (1 / 5) 0 (-4 / 5)]

/-- The arc `u ↦ (4 u / 5, (1 - u²) / 5, (1 - 4 u²) / 5)` lies in the open ball between its end
points. -/
theorem clasp_mem_openBall {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    quadArc (4 / 5) (1 / 5) (1 / 5) 0 (-4 / 5) t ∈ openBall := by
  have h := sq_lt_one_of_mem_Ioo ht
  simp only [quadArc, openBall, mem_ofPred_eq]
  nlinarith [mul_pos (sub_pos.2 h) (by positivity : (0 : ℝ) < 23 + 17 * (2 * t - 1) ^ 2)]

/-- The chord and the arc `u ↦ (4 u / 5, (1 - u²) / 5, (1 - 4 u²) / 5)` have no common point. -/
theorem clasp_ne (s t : ℝ) :
    quadArc 1 0 0 0 0 s ≠ quadArc (4 / 5) (1 / 5) (1 / 5) 0 (-4 / 5) t := by
  intro h
  have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  simp only [quadArc] at hy hz
  linarith

/-- The projections of the chord and of the arc `u ↦ (4 u / 5, (1 - u²) / 5, (1 - 4 u²) / 5)` agree
exactly at the two pairs of parameters `(3 / 10, 1 / 4)` and `(7 / 10, 3 / 4)`. -/
theorem clasp_proj_eq_iff {s t : ℝ} :
    proj (quadArc 1 0 0 0 0 s) = proj (quadArc (4 / 5) (1 / 5) (1 / 5) 0 (-4 / 5) t) ↔
      (s = 3 / 10 ∧ t = 1 / 4) ∨ (s = 7 / 10 ∧ t = 3 / 4) := by
  simp only [proj, quadArc, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (t - 1 / 4) * (t - 3 / 4) = 0 := by nlinarith
    rcases mul_eq_zero.1 h3 with h | h
    · left
      constructor <;> linarith
    · right
      constructor <;> linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- The two arcs form a tangle. -/
theorem isTangle_clasp {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} : IsTangle claspArcs circle :=
  isTangle_chordPair (by norm_num) (fun _ ht => clasp_mem_openBall ht)
    (by norm_num [quadArc, greatCircle]) (by norm_num [quadArc, greatCircle])
    (fun s _ t _ => clasp_ne s t)

/-- The projection of the two arcs is generic. -/
theorem isGeneric_clasp {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} : IsGeneric claspArcs circle :=
  isGeneric_chordPair (by norm_num) (fun s _ t _ h => by
    rcases clasp_proj_eq_iff.1 h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num)

/-- The projections of the two arcs cross at the points `(-2 / 5, 0)` and `(2 / 5, 0)`. -/
theorem crossings_clasp {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} :
    crossings claspArcs circle = {((-2 / 5 : ℝ), (0 : ℝ)), (2 / 5, 0)} := by
  ext p
  rw [claspArcs, mem_crossings_chordPair (by norm_num) (fun s _ t _ => clasp_ne s t),
    mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨s, -, t, -, h1, h2⟩
    rcases clasp_proj_eq_iff.1 (h1.trans h2.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      rw [← h1]
      norm_num [proj, quadArc]
    · right
      rw [← h1]
      norm_num [proj, quadArc]
  · rintro (rfl | rfl)
    · exact ⟨3 / 10, by norm_num, 1 / 4, by norm_num, by norm_num [proj, quadArc],
        by norm_num [proj, quadArc]⟩
    · exact ⟨7 / 10, by norm_num, 3 / 4, by norm_num, by norm_num [proj, quadArc],
        by norm_num [proj, quadArc]⟩

/-- The parameters of the chord over the double points are `3 / 10` and `7 / 10`. -/
theorem clasp_chord_mem_crossings_iff {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} {s : ℝ} :
    proj (quadArc 1 0 0 0 0 s) ∈ crossings claspArcs circle ↔ s = 3 / 10 ∨ s = 7 / 10 := by
  rw [crossings_clasp, mem_insert_iff, mem_singleton_iff, quadArc_chord]
  simp only [proj, Prod.mk.injEq, and_true]
  constructor
  · rintro (h | h)
    · left
      linarith
    · right
      linarith
  · rintro (rfl | rfl) <;> norm_num

/-- The parameters of the second arc over the double points are `1 / 4` and `3 / 4`. -/
theorem clasp_arc_mem_crossings_iff {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} {t : ℝ} :
    proj (quadArc (4 / 5) (1 / 5) (1 / 5) 0 (-4 / 5) t) ∈ crossings claspArcs circle ↔
      t = 1 / 4 ∨ t = 3 / 4 := by
  rw [crossings_clasp, mem_insert_iff, mem_singleton_iff]
  simp only [proj, quadArc, Prod.mk.injEq]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · left
      linarith
    · right
      linarith
  · rintro (rfl | rfl) <;> norm_num

/-- The six points `(±1, 0)`, `(±4 / 5, -3 / 5)`, `(0, 0)` and `(0, 1 / 5)`: the end points of
the two arcs and one point on each segment between the two double points. -/
def claspMarks : Set (ℝ × ℝ) :=
  {((-1 : ℝ), (0 : ℝ)), (1, 0), (-4 / 5, -3 / 5), (4 / 5, -3 / 5), (0, 0), (0, 1 / 5)}

/-- The end points and a point on each segment between the double points mark the projection of
the two arcs. -/
theorem isMarking_clasp {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} :
    IsMarking claspArcs circle claspMarks where
  generic := isGeneric_clasp
  finite_marks := by simp [claspMarks]
  marks_subset := by
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_, mem_carrier_iff.2 ⟨Sum.inl 0, 0, by norm_num [parameters], rfl⟩,
        by norm_num [curve, claspArcs, proj, quadArc]⟩
    · exact ⟨_, mem_carrier_iff.2 ⟨Sum.inl 0, 1, by norm_num [parameters], rfl⟩,
        by norm_num [curve, claspArcs, proj, quadArc]⟩
    · exact ⟨_, mem_carrier_iff.2 ⟨Sum.inl 1, 0, by norm_num [parameters], rfl⟩,
        by norm_num [curve, claspArcs, proj, quadArc]⟩
    · exact ⟨_, mem_carrier_iff.2 ⟨Sum.inl 1, 1, by norm_num [parameters], rfl⟩,
        by norm_num [curve, claspArcs, proj, quadArc]⟩
    · exact ⟨_, mem_carrier_iff.2 ⟨Sum.inl 0, 1 / 2, by norm_num [parameters], rfl⟩,
        by norm_num [curve, claspArcs, proj, quadArc]⟩
    · exact ⟨_, mem_carrier_iff.2 ⟨Sum.inl 1, 1 / 2, by norm_num [parameters], rfl⟩,
        by norm_num [curve, claspArcs, proj, quadArc]⟩
  boundary_mem i := by
    fin_cases i <;> norm_num [claspArcs, claspMarks, proj, quadArc]
  exists_mark x s _ t _ hst hs ht _ := by
    rcases x with i | j
    · fin_cases i
      · have hs' := clasp_chord_mem_crossings_iff.1 hs
        have ht' := clasp_chord_mem_crossings_iff.1 ht
        refine ⟨1 / 2, ?_, ?_⟩
        · rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl
          · exact absurd hst (lt_irrefl _)
          · norm_num
          · exact absurd hst (by norm_num)
          · exact absurd hst (lt_irrefl _)
        · norm_num [curve, claspArcs, claspMarks, proj, quadArc]
      · have hs' := clasp_arc_mem_crossings_iff.1 hs
        have ht' := clasp_arc_mem_crossings_iff.1 ht
        refine ⟨1 / 2, ?_, ?_⟩
        · rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl
          · exact absurd hst (lt_irrefl _)
          · norm_num
          · exact absurd hst (by norm_num)
          · exact absurd hst (lt_irrefl _)
        · norm_num [curve, claspArcs, claspMarks, proj, quadArc]
    · exact j.elim0

/-- Marks of the projection of the two arcs include a point of the chord strictly between the
double points and a point above the chord, on the second arc. -/
theorem exists_mark_clasp {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} {m : Set (ℝ × ℝ)}
    (h : ∀ (x : Fin 2 ⊕ Fin 0), ∀ s ∈ parameters x, ∀ t ∈ parameters x, s < t →
      proj (curve claspArcs circle x s) ∈ crossings claspArcs circle →
      proj (curve claspArcs circle x t) ∈ crossings claspArcs circle →
      (∀ u ∈ Ioo s t, proj (curve claspArcs circle x u) ∉ crossings claspArcs circle) →
      ∃ u ∈ Ioo s t, proj (curve claspArcs circle x u) ∈ m) :
    (∃ p ∈ m, p.2 = 0 ∧ |p.1| < 2 / 5) ∧ ∃ p ∈ m, 0 < p.2 := by
  constructor
  · obtain ⟨u, hu, hm⟩ := h (Sum.inl 0) (3 / 10) (by norm_num [parameters]) (7 / 10)
      (by norm_num [parameters]) (by norm_num)
      (clasp_chord_mem_crossings_iff.2 (Or.inl rfl)) (clasp_chord_mem_crossings_iff.2 (Or.inr rfl))
      (fun u hu hc => by
        rcases clasp_chord_mem_crossings_iff.1 hc with rfl | rfl
        · exact lt_irrefl _ hu.1
        · exact lt_irrefl _ hu.2)
    refine ⟨_, hm, ?_, ?_⟩
    · norm_num [curve, claspArcs, proj, quadArc]
    · have h1 : (proj (curve claspArcs circle (Sum.inl 0) u)).1 = 2 * u - 1 := by
        norm_num [curve, claspArcs, proj, quadArc]
      rw [h1, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
  · obtain ⟨u, hu, hm⟩ := h (Sum.inl 1) (1 / 4) (by norm_num [parameters]) (3 / 4)
      (by norm_num [parameters]) (by norm_num)
      (clasp_arc_mem_crossings_iff.2 (Or.inl rfl)) (clasp_arc_mem_crossings_iff.2 (Or.inr rfl))
      (fun u hu hc => by
        rcases clasp_arc_mem_crossings_iff.1 hc with rfl | rfl
        · exact lt_irrefl _ hu.1
        · exact lt_irrefl _ hu.2)
    refine ⟨_, hm, ?_⟩
    have h1 : (proj (curve claspArcs circle (Sum.inl 1) u)).2 =
        1 / 5 + 0 * (2 * u - 1) + -4 / 5 * (2 * u - 1) ^ 2 := rfl
    rw [h1]
    nlinarith [hu.1, hu.2]

/-! ### Two arcs whose projections touch -/

/-- The chord and the arc `u ↦ (4 u / 5, (1 - u²) / 5, -3 u² / 5)`, whose projection touches that
of the chord at the centre. -/
noncomputable def touchArcs : Fin 2 → ℝ → ℝ × ℝ × ℝ :=
  ![quadArc 1 0 0 0 0, quadArc (4 / 5) (1 / 5) 0 0 (-3 / 5)]

/-- The arc `u ↦ (4 u / 5, (1 - u²) / 5, -3 u² / 5)` lies in the open ball between its end points.
-/
theorem touch_mem_openBall {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    quadArc (4 / 5) (1 / 5) 0 0 (-3 / 5) t ∈ openBall := by
  have h := sq_lt_one_of_mem_Ioo ht
  simp only [quadArc, openBall, mem_ofPred_eq]
  nlinarith [mul_pos (sub_pos.2 h) (by positivity : (0 : ℝ) < 24 + 10 * (2 * t - 1) ^ 2)]

/-- The chord and the arc `u ↦ (4 u / 5, (1 - u²) / 5, -3 u² / 5)` have no common point. -/
theorem touch_ne (s t : ℝ) : quadArc 1 0 0 0 0 s ≠ quadArc (4 / 5) (1 / 5) 0 0 (-3 / 5) t := by
  intro h
  have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  simp only [quadArc] at hy hz
  linarith

/-- The projections of the chord and of the arc `u ↦ (4 u / 5, (1 - u²) / 5, -3 u² / 5)` agree
exactly at the middle parameters `s = t = 1 / 2`. -/
theorem touch_proj_eq_iff {s t : ℝ} :
    proj (quadArc 1 0 0 0 0 s) = proj (quadArc (4 / 5) (1 / 5) 0 0 (-3 / 5) t) ↔
      s = 1 / 2 ∧ t = 1 / 2 := by
  simp only [proj, quadArc, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (2 * t - 1) ^ 2 = 0 := by linarith
    have h4 : 2 * t - 1 = 0 := by simpa using h3
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- The two arcs form a tangle. -/
theorem isTangle_touch {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} : IsTangle touchArcs circle :=
  isTangle_chordPair (by norm_num) (fun _ ht => touch_mem_openBall ht)
    (by norm_num [quadArc, greatCircle]) (by norm_num [quadArc, greatCircle])
    (fun s _ t _ => touch_ne s t)

/-- The projection of the two arcs is not generic: the two projected velocities at the centre are
parallel. -/
theorem not_isGeneric_touch {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} : ¬ IsGeneric touchArcs circle := by
  rintro ⟨-, h, -⟩
  refine h (quadArc 1 0 0 0 0 (1 / 2), deriv (quadArc 1 0 0 0 0) (1 / 2))
    ⟨Sum.inl 0, 1 / 2, by norm_num [parameters], rfl⟩
    (quadArc (4 / 5) (1 / 5) 0 0 (-3 / 5) (1 / 2), deriv (quadArc (4 / 5) (1 / 5) 0 0 (-3 / 5)) (1 / 2))
    ⟨Sum.inl 1, 1 / 2, by norm_num [parameters], rfl⟩ (touch_ne _ _)
    (touch_proj_eq_iff.2 ⟨rfl, rfl⟩) ?_
  simp only [deriv_quadArc, proj]
  norm_num

/-- The projections of the two arcs meet at the centre only. -/
theorem crossings_touch {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} :
    crossings touchArcs circle = {((0 : ℝ), (0 : ℝ))} := by
  ext p
  rw [touchArcs, mem_crossings_chordPair (by norm_num) (fun s _ t _ => touch_ne s t),
    mem_singleton_iff]
  constructor
  · rintro ⟨s, -, t, -, h1, h2⟩
    obtain ⟨rfl, rfl⟩ := touch_proj_eq_iff.1 (h1.trans h2.symm)
    rw [← h1]
    norm_num [proj, quadArc]
  · rintro rfl
    exact ⟨1 / 2, by norm_num, 1 / 2, by norm_num, by norm_num [proj, quadArc],
      by norm_num [proj, quadArc]⟩

/-! ### Two arcs that meet -/

/-- The chord and the straight arc `u ↦ (3 u / 5, 0, 4 u / 5)`, which meet at the centre of the
ball. -/
noncomputable def meetArcs : Fin 2 → ℝ → ℝ × ℝ × ℝ :=
  ![quadArc 1 0 0 0 0, quadArc (3 / 5) 0 0 (4 / 5) 0]

/-- The straight arc `u ↦ (3 u / 5, 0, 4 u / 5)` lies in the open ball between its end points. -/
theorem meet_mem_openBall {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    quadArc (3 / 5) 0 0 (4 / 5) 0 t ∈ openBall := by
  have h := sq_lt_one_of_mem_Ioo ht
  simp only [quadArc, openBall, mem_ofPred_eq]
  nlinarith

/-! ### A single parabolic arc -/

/-- A family of one arc and no circle has a single index. -/
theorem one_arc_eq (x y : Fin 1 ⊕ Fin 0) : x = y := by
  revert x y
  decide

section Single

variable {a b c e d : ℝ} {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ}

/-- A parabolic arc with `a ≠ 0` that lies in the ball and ends on the great circle is a
tangle. -/
theorem isTangle_single (ha : a ≠ 0)
    (hball : ∀ t ∈ Ioo (0 : ℝ) 1, quadArc a b c e d t ∈ openBall)
    (h0 : quadArc a b c e d 0 ∈ greatCircle) (h1 : quadArc a b c e d 1 ∈ greatCircle) :
    IsTangle (fun _ : Fin 1 => quadArc a b c e d) circle where
  arc_contDiff _ := contDiff_quadArc a b c e d
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero _ t _ := deriv_quadArc_ne_zero ha b c e d t
  circle_deriv_ne_zero j := j.elim0
  arc_injective _ _ _ _ _ _ h :=
    ⟨Subsingleton.elim _ _, quadArc_fst_injective ha b c e d (congrArg Prod.fst h)⟩
  circle_injective j := j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_openBall _ t ht := hball t ht
  circle_mem_openBall j := j.elim0
  arc_zero_mem _ := h0
  arc_one_mem _ := h1

/-- A parabolic arc with `a ≠ 0` has an injective projection. -/
theorem single_proj_injective (ha : a ≠ 0) (x : Fin 1 ⊕ Fin 0) (s t : ℝ)
    (h : proj (curve (fun _ : Fin 1 => quadArc a b c e d) circle x s) =
      proj (curve (fun _ : Fin 1 => quadArc a b c e d) circle x t)) :
    curve (fun _ : Fin 1 => quadArc a b c e d) circle x s =
      curve (fun _ : Fin 1 => quadArc a b c e d) circle x t := by
  rcases x with i | j
  · have h' : proj (quadArc a b c e d s) = proj (quadArc a b c e d t) := h
    have h2 := congrArg Prod.fst h'
    exact congrArg _ (quadArc_fst_injective ha b c e d h2)
  · exact j.elim0

/-- The projection of a single parabolic arc with `a ≠ 0` is generic. -/
theorem isGeneric_single (ha : a ≠ 0) : IsGeneric (fun _ : Fin 1 => quadArc a b c e d) circle := by
  refine isGeneric_of ?_ (fun x s _ t _ h => single_proj_injective ha x s t h)
    (fun x y hxy => absurd (one_arc_eq x y) hxy) (fun x y _ => Or.inl (one_arc_eq x y))
  rintro (i | j) t -
  · change proj (deriv (quadArc a b c e d) t) ≠ 0
    rw [deriv_quadArc]
    intro h
    have : 2 * a = 0 := congrArg Prod.fst h
    exact ha (by linarith)
  · exact j.elim0

/-- The projection of a single parabolic arc with `a ≠ 0` has no double point. -/
theorem crossings_single (ha : a ≠ 0) :
    crossings (fun _ : Fin 1 => quadArc a b c e d) circle = ∅ := by
  ext p
  rw [mem_crossings_iff (fun x s _ t _ h => single_proj_injective ha x s t h)]
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨x, y, hxy, -⟩
  exact hxy (one_arc_eq x y)

/-- No point of the plane is a double point of the projection of a single parabolic arc with
`a ≠ 0`. -/
theorem notMem_crossings_single (ha : a ≠ 0) {p : ℝ × ℝ} :
    p ∉ crossings (fun _ : Fin 1 => quadArc a b c e d) circle := by
  rw [crossings_single ha]
  exact notMem_empty p

/-- Finitely many points of the projection of a single parabolic arc with `a ≠ 0`, among them
its two end points, mark the projection. -/
theorem isMarking_single (ha : a ≠ 0) {m : Set (ℝ × ℝ)} (hfin : m.Finite)
    (hsub : m ⊆ proj '' carrier (fun _ : Fin 1 => quadArc a b c e d) circle)
    (h0 : proj (quadArc a b c e d 0) ∈ m) (h1 : proj (quadArc a b c e d 1) ∈ m) :
    IsMarking (fun _ : Fin 1 => quadArc a b c e d) circle m where
  generic := isGeneric_single ha
  finite_marks := hfin
  marks_subset := hsub
  boundary_mem _ := ⟨h0, h1⟩
  exists_mark _ _ _ _ _ _ hs _ _ := (notMem_crossings_single ha hs).elim

end Single

/-- The chord alone. -/
def chordArcs : Fin 1 → ℝ → ℝ × ℝ × ℝ :=
  fun _ => quadArc 1 0 0 0 0

/-- The chord is a tangle. -/
theorem isTangle_chord {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} : IsTangle chordArcs circle :=
  isTangle_single one_ne_zero (fun _ ht => quadArc_chord_mem_openBall ht) quadArc_chord_zero_mem
    quadArc_chord_one_mem

/-- The projection of the chord: the segment from `(-1, 0)` to `(1, 0)`. -/
theorem proj_image_carrier_chord {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} :
    proj '' carrier chordArcs circle = {p | p.2 = 0 ∧ p.1 ∈ Icc (-1 : ℝ) 1} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, t, ht, rfl⟩ := mem_carrier_iff.1 hq
    rcases x with i | j
    · have ht' : t ∈ Icc (0 : ℝ) 1 := ht
      change (proj (quadArc 1 0 0 0 0 t)).2 = 0 ∧ (proj (quadArc 1 0 0 0 0 t)).1 ∈ Icc (-1 : ℝ) 1
      rw [quadArc_chord]
      exact ⟨rfl, by simp only [proj, mem_Icc]; constructor <;> linarith [ht'.1, ht'.2]⟩
    · exact j.elim0
  · rintro ⟨h2, h1⟩
    refine ⟨quadArc 1 0 0 0 0 ((p.1 + 1) / 2), mem_carrier_iff.2 ⟨Sum.inl 0, (p.1 + 1) / 2, ?_, rfl⟩,
      ?_⟩
    · change (p.1 + 1) / 2 ∈ Icc (0 : ℝ) 1
      constructor <;> linarith [h1.1, h1.2]
    · rw [quadArc_chord]
      ext
      · simp only [proj]
        ring
      · exact h2.symm

/-- The projection of the chord is an infinite set. -/
theorem infinite_proj_image_carrier_chord {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} :
    (proj '' carrier chordArcs circle).Infinite := by
  rw [proj_image_carrier_chord]
  have hinj : InjOn (fun x : ℝ => ((x, 0) : ℝ × ℝ)) (Icc (-1 : ℝ) 1) :=
    fun x _ y _ h => congrArg Prod.fst h
  refine ((Icc_infinite (by norm_num : (-1 : ℝ) < 1)).image hinj).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨rfl, hx⟩

/-! ### Arcs that are not tangles -/

/-- The arc `u ↦ (4 u / 5, 0, 4 / 5 + 3 u / 5 - 4 u² / 5)` from `(-4 / 5, 0, -3 / 5)` to
`(4 / 5, 0, 3 / 5)`, which touches the unit sphere at the point `(3 / 5, 0, 4 / 5)`. -/
noncomputable def tangentArcs : Fin 1 → ℝ → ℝ × ℝ × ℝ :=
  fun _ => quadArc (4 / 5) 0 (4 / 5) (3 / 5) (-4 / 5)

/-- The arc stays in the closed unit ball. -/
theorem tangent_sq_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (quadArc (4 / 5) 0 (4 / 5) (3 / 5) (-4 / 5) t).1 ^ 2 +
      (quadArc (4 / 5) 0 (4 / 5) (3 / 5) (-4 / 5) t).2.1 ^ 2 +
        (quadArc (4 / 5) 0 (4 / 5) (3 / 5) (-4 / 5) t).2.2 ^ 2 ≤ 1 := by
  have h := sq_le_one_of_mem_Icc ht
  simp only [quadArc]
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (2 * t - 1 - 3 / 4))]

/-- With the cube of the first coordinate in place of its square, the sum stays below `1` along
the arc. -/
theorem tangent_cube_lt {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (quadArc (4 / 5) 0 (4 / 5) (3 / 5) (-4 / 5) t).1 ^ 3 +
      (quadArc (4 / 5) 0 (4 / 5) (3 / 5) (-4 / 5) t).2.1 ^ 2 +
        (quadArc (4 / 5) 0 (4 / 5) (3 / 5) (-4 / 5) t).2.2 ^ 2 < 1 := by
  have h := sq_lt_one_of_mem_Ioo ht
  have h1 : 0 ≤ (1 - (2 * t - 1) ^ 2) * (2 * t - 1 - 3 / 4) ^ 2 :=
    mul_nonneg (sub_nonneg.2 h.le) (sq_nonneg _)
  have h2 : 0 ≤ (2 * t - 1) ^ 2 * (1 - 4 / 5 * (2 * t - 1)) :=
    mul_nonneg (sq_nonneg _) (by linarith [ht.2])
  have key : 0 < (1 - (2 * t - 1) ^ 2) * (2 * t - 1 - 3 / 4) ^ 2 +
      (2 * t - 1) ^ 2 * (1 - 4 / 5 * (2 * t - 1)) := by
    rcases le_or_gt (2 * t - 1) (1 / 2) with hu | hu
    · have h3 : 0 < (1 - (2 * t - 1) ^ 2) * (2 * t - 1 - 3 / 4) ^ 2 :=
        mul_pos (sub_pos.2 h) (by nlinarith)
      linarith
    · have h3 : 0 < (2 * t - 1) ^ 2 * (1 - 4 / 5 * (2 * t - 1)) :=
        mul_pos (by nlinarith) (by linarith [ht.2])
      linarith
  simp only [quadArc]
  nlinarith

/-- The straight arc from `(0, -1, 0)` to `(0, 1, 0)`, whose end points lie on the unit sphere
but not in the plane `y = 0`. -/
def axisArcs : Fin 1 → ℝ → ℝ × ℝ × ℝ :=
  fun _ t => (0, 2 * t - 1, 0)

/-- The straight arc from `(0, -1, 0)` to `(0, 1, 0)` is smooth. -/
theorem contDiff_axis : ContDiff ℝ ∞ (fun t : ℝ => ((0 : ℝ), 2 * t - 1, (0 : ℝ))) := by
  fun_prop

/-- The straight arc from `(0, -1, 0)` to `(0, 1, 0)` has the velocity `(0, 2, 0)` at every
parameter. -/
theorem hasDerivAt_axis (t : ℝ) :
    HasDerivAt (fun t : ℝ => ((0 : ℝ), 2 * t - 1, (0 : ℝ))) (0, 2, 0) t := by
  have hu : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
  exact (hasDerivAt_const t (0 : ℝ)).prodMk (hu.prodMk (hasDerivAt_const t (0 : ℝ)))

/-- The velocity of the straight arc from `(0, -1, 0)` to `(0, 1, 0)` does not vanish. -/
theorem deriv_axis_ne_zero (t : ℝ) :
    deriv (fun t : ℝ => ((0 : ℝ), 2 * t - 1, (0 : ℝ))) t ≠ 0 := by
  rw [(hasDerivAt_axis t).deriv]
  intro h
  have : (2 : ℝ) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  norm_num at this

/-- The straight arc from `(0, -1, 0)` to `(0, 1, 0)` lies in the open ball between its end points.
-/
theorem axis_mem_openBall {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((0 : ℝ), 2 * t - 1, (0 : ℝ)) ∈ openBall := by
  have h := sq_lt_one_of_mem_Ioo ht
  simp only [openBall, mem_ofPred_eq]
  nlinarith

/-! ### Marks on two arcs whose projections touch -/

/-- The end points of the two arcs whose projections touch. -/
def touchEnds : Set (ℝ × ℝ) :=
  {((-1 : ℝ), (0 : ℝ)), (1, 0), (-4 / 5, -3 / 5), (4 / 5, -3 / 5)}

/-- The set `touchEnds` is finite. -/
theorem touchEnds_finite : touchEnds.Finite := by
  simp [touchEnds]

/-- The points of `touchEnds` lie on the projection of the two arcs `touchArcs`. -/
theorem touchEnds_subset {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} :
    touchEnds ⊆ proj '' carrier touchArcs circle := by
  rintro p (rfl | rfl | rfl | rfl)
  · exact ⟨_, mem_carrier_iff.2 ⟨Sum.inl 0, 0, by norm_num [parameters], rfl⟩,
      by norm_num [curve, touchArcs, proj, quadArc]⟩
  · exact ⟨_, mem_carrier_iff.2 ⟨Sum.inl 0, 1, by norm_num [parameters], rfl⟩,
      by norm_num [curve, touchArcs, proj, quadArc]⟩
  · exact ⟨_, mem_carrier_iff.2 ⟨Sum.inl 1, 0, by norm_num [parameters], rfl⟩,
      by norm_num [curve, touchArcs, proj, quadArc]⟩
  · exact ⟨_, mem_carrier_iff.2 ⟨Sum.inl 1, 1, by norm_num [parameters], rfl⟩,
      by norm_num [curve, touchArcs, proj, quadArc]⟩

/-- The projections of the two end points of each of the arcs `touchArcs` lie in `touchEnds`. -/
theorem touch_boundary_mem (i : Fin 2) :
    proj (touchArcs i 0) ∈ touchEnds ∧ proj (touchArcs i 1) ∈ touchEnds := by
  fin_cases i <;> norm_num [touchArcs, touchEnds, proj, quadArc]

/-- No arc passes twice over a double point of the projection of the two arcs. -/
theorem touch_unique {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} (x : Fin 2 ⊕ Fin 0) {s t : ℝ} (hst : s < t)
    (hs : proj (curve touchArcs circle x s) ∈ crossings touchArcs circle)
    (ht : proj (curve touchArcs circle x t) ∈ crossings touchArcs circle) : False :=
  chordPair_unique (by norm_num) crossings_touch x hst hs ht

/-- The projected velocities of the two arcs whose projections touch do not vanish. -/
theorem touch_velocity {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} :
    ∀ j ∈ jets touchArcs circle, proj j.2 ≠ 0 :=
  proj_velocity_ne_zero_of fun x t _ => chordPair_proj_deriv_ne_zero (by norm_num) x t

/-- At most two points of the two arcs whose projections touch lie over a point of the plane. -/
theorem touch_no_triple {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} :
    ∀ p ∈ carrier touchArcs circle, ∀ q ∈ carrier touchArcs circle,
      ∀ r ∈ carrier touchArcs circle, proj p = proj q → proj q = proj r →
        p = q ∨ q = r ∨ p = r :=
  no_triple_of (fun x s _ t _ h => chordPair_proj_injective (by norm_num) x s t h) two_arcs_tri

/-! ### A round circle -/

/-- The round circle of radius `1 / 2` around the centre of the ball in the plane `y = 0`, run
once as `t` runs over an interval of length `1`. -/
noncomputable def ring (t : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos (2 * Real.pi * t) / 2, 0, Real.sin (2 * Real.pi * t) / 2)

/-- The curve `ring` is the curve `TangleB.Curve.circle 0 0 (1 / 2)`. -/
theorem ring_eq_circle : ring = TangleB.Curve.circle 0 0 (1 / 2) := by
  funext t
  simp only [ring, TangleB.Curve.circle, zero_add]
  ext <;> simp <;> ring

/-- The curve `ring` is smooth. -/
theorem contDiff_ring : ContDiff ℝ ∞ ring :=
  ring_eq_circle ▸ TangleB.Curve.contDiff_circle 0 0 (1 / 2)

/-- The curve `ring` has period `1`. -/
theorem ring_periodic : Function.Periodic ring 1 :=
  ring_eq_circle ▸ TangleB.Curve.circle_periodic 0 0 (1 / 2)

/-- The velocity of the round circle. -/
theorem deriv_ring (t : ℝ) :
    deriv ring t = (-(Real.pi * Real.sin (2 * Real.pi * t)), 0,
      Real.pi * Real.cos (2 * Real.pi * t)) := by
  have h : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  rw [ring_eq_circle, TangleB.Curve.deriv_circle, h]

/-- The velocity of the curve `ring` does not vanish. -/
theorem deriv_ring_ne_zero (t : ℝ) : deriv ring t ≠ 0 :=
  ring_eq_circle ▸ TangleB.Curve.deriv_circle_ne_zero 0 0 (by norm_num) t

/-- The curve `ring` is injective on the interval `[0, 1)`. -/
theorem ring_injOn : InjOn ring (Ico (0 : ℝ) 1) :=
  ring_eq_circle ▸ TangleB.Curve.circle_injOn 0 0 (by norm_num)

/-- Every point of the curve `ring` lies in the open ball. -/
theorem ring_mem_openBall (t : ℝ) : ring t ∈ openBall := by
  simp only [ring, openBall, mem_ofPred_eq]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]

/-- The projection separates the points of the round circle. -/
theorem ring_proj_injective {s t : ℝ} (h : proj (ring s) = proj (ring t)) : ring s = ring t := by
  simp only [proj, ring, Prod.mk.injEq] at h
  simp only [ring, Prod.mk.injEq, true_and]
  exact h

/-- The projected velocity of the round circle never vanishes. -/
theorem proj_deriv_ring_ne_zero (t : ℝ) : proj (deriv ring t) ≠ 0 := by
  rw [deriv_ring]
  intro h
  have h1 : -(Real.pi * Real.sin (2 * Real.pi * t)) = 0 := congrArg Prod.fst h
  have h2 : Real.pi * Real.cos (2 * Real.pi * t) = 0 := congrArg Prod.snd h
  have hs : Real.sin (2 * Real.pi * t) = 0 := by
    rcases mul_eq_zero.1 (neg_eq_zero.1 h1) with h | h
    · exact absurd h Real.pi_ne_zero
    · exact h
  have hc : Real.cos (2 * Real.pi * t) = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h Real.pi_ne_zero
    · exact h
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [hs, hc] at this
  norm_num at this

/-- The round circle alone. -/
noncomputable def ringCircles : Fin 1 → ℝ → ℝ × ℝ × ℝ :=
  fun _ => ring

/-- A family of no arc and one circle has a single index. -/
theorem one_circle_eq (x y : Fin 0 ⊕ Fin 1) : x = y := by
  revert x y
  decide

section Ring

variable {arc : Fin 0 → ℝ → ℝ × ℝ × ℝ}

/-- The round circle is a tangle without arcs. -/
theorem isTangle_ring : IsTangle arc ringCircles where
  arc_contDiff i := i.elim0
  circle_contDiff _ := contDiff_ring
  circle_periodic _ := ring_periodic
  arc_deriv_ne_zero i := i.elim0
  circle_deriv_ne_zero _ t := deriv_ring_ne_zero t
  arc_injective i := i.elim0
  circle_injective _ _ _ ht _ ht' h := ⟨Subsingleton.elim _ _, ring_injOn ht ht' h⟩
  arc_ne_circle i := i.elim0
  arc_mem_openBall i := i.elim0
  circle_mem_openBall _ t := ring_mem_openBall t
  arc_zero_mem i := i.elim0
  arc_one_mem i := i.elim0

/-- On a curve of the family that consists of the round circle alone, two points with the same
projection are equal. -/
theorem ring_curve_proj_injective (x : Fin 0 ⊕ Fin 1) (s t : ℝ)
    (h : proj (curve arc ringCircles x s) = proj (curve arc ringCircles x t)) :
    curve arc ringCircles x s = curve arc ringCircles x t := by
  rcases x with i | j
  · exact i.elim0
  · exact ring_proj_injective h

/-- The projection of the round circle is generic. -/
theorem isGeneric_ring : IsGeneric arc ringCircles := by
  refine isGeneric_of ?_ (fun x s _ t _ h => ring_curve_proj_injective x s t h)
    (fun x y hxy => absurd (one_circle_eq x y) hxy) (fun x y _ => Or.inl (one_circle_eq x y))
  rintro (i | j) t -
  · exact i.elim0
  · exact proj_deriv_ring_ne_zero t

/-- The projection of the round circle has no double point. -/
theorem crossings_ring : crossings arc ringCircles = ∅ := by
  ext p
  rw [mem_crossings_iff (fun x s _ t _ h => ring_curve_proj_injective x s t h)]
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨x, y, hxy, -⟩
  exact hxy (one_circle_eq x y)

/-- The projection of the round circle is marked by no mark at all. -/
theorem isMarking_ring : IsMarking arc ringCircles ∅ where
  generic := isGeneric_ring
  finite_marks := finite_empty
  marks_subset := empty_subset _
  boundary_mem i := i.elim0
  exists_mark x s _ t _ _ hs _ _ := by
    rw [crossings_ring] at hs
    exact absurd hs (notMem_empty _)

end Ring

/-! ### An arc through a round circle -/

/-- Where the sine vanishes, the cosine is `1` or `-1`. -/
theorem cos_eq_of_sin_eq_zero {x : ℝ} (h : Real.sin x = 0) : Real.cos x = 1 ∨ Real.cos x = -1 := by
  have h1 := Real.sin_sq_add_cos_sq x
  rw [h] at h1
  have h2 : (Real.cos x - 1) * (Real.cos x + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · left
    linarith
  · right
    linarith

/-- The arc `u ↦ (u, (1 - u²) / 4, 0)`, which passes behind the round circle at both double points
of the projection. -/
noncomputable def bowArcs : Fin 1 → ℝ → ℝ × ℝ × ℝ :=
  fun _ => quadArc 1 (1 / 4) 0 0 0

/-- The arc `u ↦ (u, (1 - u²) / 4, 0)` lies in the open ball between its end points. -/
theorem bow_mem_openBall {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    quadArc 1 (1 / 4) 0 0 0 t ∈ openBall := by
  have h := sq_lt_one_of_mem_Ioo ht
  simp only [quadArc, openBall, mem_ofPred_eq]
  nlinarith [mul_pos (sub_pos.2 h) (by positivity : (0 : ℝ) < 15 + (2 * t - 1) ^ 2)]

/-- The arc `u ↦ (u, (1 - u²) / 4, 0)` and the round circle `ring` have no common point. -/
theorem bow_ne_ring (s t : ℝ) : quadArc 1 (1 / 4) 0 0 0 s ≠ ring t := by
  intro h
  have hx : 1 * (2 * s - 1) = Real.cos (2 * Real.pi * t) / 2 :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.1) h
  have hy : 1 / 4 * (1 - (2 * s - 1) ^ 2) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hc := Real.cos_sq_le_one (2 * Real.pi * t)
  have hu : 2 * s - 1 = Real.cos (2 * Real.pi * t) / 2 := by linarith
  rw [hu] at hy
  nlinarith

/-- Every three indices of a family of one arc and one circle contain a repetition. -/
theorem arc_circle_tri (x y z : Fin 1 ⊕ Fin 1) : x = y ∨ y = z ∨ x = z := by
  revert x y z
  decide

/-- The arc and the round circle form a tangle. -/
theorem isTangle_ringChord : IsTangle bowArcs ringCircles where
  arc_contDiff _ := contDiff_quadArc 1 (1 / 4) 0 0 0
  circle_contDiff _ := contDiff_ring
  circle_periodic _ := ring_periodic
  arc_deriv_ne_zero _ t _ := deriv_quadArc_ne_zero one_ne_zero (1 / 4) 0 0 0 t
  circle_deriv_ne_zero _ t := deriv_ring_ne_zero t
  arc_injective _ _ _ _ _ _ h :=
    ⟨Subsingleton.elim _ _, quadArc_fst_injective one_ne_zero (1 / 4) 0 0 0 (congrArg Prod.fst h)⟩
  circle_injective _ _ _ ht _ ht' h := ⟨Subsingleton.elim _ _, ring_injOn ht ht' h⟩
  arc_ne_circle _ _ t _ t' := bow_ne_ring t t'
  arc_mem_openBall _ _ ht := bow_mem_openBall ht
  circle_mem_openBall _ t := ring_mem_openBall t
  arc_zero_mem _ := by norm_num [bowArcs, quadArc, greatCircle]
  arc_one_mem _ := by norm_num [bowArcs, quadArc, greatCircle]

/-- On a curve of the family that consists of the arc `bowArcs` and the round circle, two points
with the same projection are equal. -/
theorem ringChord_proj_injective (x : Fin 1 ⊕ Fin 1) (s t : ℝ)
    (h : proj (curve bowArcs ringCircles x s) = proj (curve bowArcs ringCircles x t)) :
    curve bowArcs ringCircles x s = curve bowArcs ringCircles x t := by
  rcases x with i | j
  · have h' : proj (quadArc 1 (1 / 4) 0 0 0 s) = proj (quadArc 1 (1 / 4) 0 0 0 t) := h
    have h2 := congrArg Prod.fst h'
    exact congrArg _ (quadArc_fst_injective one_ne_zero (1 / 4) 0 0 0 h2)
  · exact ring_proj_injective h

/-- A point of the arc and a point of the circle lie over the same point of the plane exactly
when the circle is at height `0` there. -/
theorem bow_proj_eq_iff {s t : ℝ} :
    proj (quadArc 1 (1 / 4) 0 0 0 s) = proj (ring t) ↔
      2 * s - 1 = Real.cos (2 * Real.pi * t) / 2 ∧ Real.sin (2 * Real.pi * t) = 0 := by
  simp only [proj, quadArc, ring, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by rw [h2]; ring⟩

/-- At each double point of the projection the arc passes behind the circle. -/
theorem ring_lt_bow {s t : ℝ} (h : proj (quadArc 1 (1 / 4) 0 0 0 s) = proj (ring t)) :
    (ring t).2.1 < (quadArc 1 (1 / 4) 0 0 0 s).2.1 := by
  have hu := (bow_proj_eq_iff.1 h).1
  have hc := Real.cos_sq_le_one (2 * Real.pi * t)
  simp only [ring, quadArc, hu]
  nlinarith

/-- The projection of the arc and the round circle is generic. -/
theorem isGeneric_ringChord : IsGeneric bowArcs ringCircles := by
  have key : ∀ s t : ℝ, proj (quadArc 1 (1 / 4) 0 0 0 s) = proj (ring t) →
      Real.cos (2 * Real.pi * t) ≠ 0 := by
    intro s t h hcos
    have hsin := (bow_proj_eq_iff.1 h).2
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    rw [hsin, hcos] at this
    norm_num at this
  refine isGeneric_of ?_ (fun x s _ t _ h => ringChord_proj_injective x s t h) ?_ arc_circle_tri
  · rintro (i | j) t -
    · change proj (deriv (quadArc 1 (1 / 4) 0 0 0) t) ≠ 0
      rw [deriv_quadArc]
      intro h
      have := congrArg Prod.fst h
      norm_num [proj] at this
    · exact proj_deriv_ring_ne_zero t
  · rintro (i | j) (i' | j') hxy s hs t ht h
    · exact absurd (congrArg Sum.inl (Subsingleton.elim i i')) hxy
    · change (proj (deriv (quadArc 1 (1 / 4) 0 0 0) s)).1 * (proj (deriv ring t)).2 -
        (proj (deriv (quadArc 1 (1 / 4) 0 0 0) s)).2 * (proj (deriv ring t)).1 ≠ 0
      have hcos := key s t h
      rw [deriv_quadArc, deriv_ring]
      simp only [proj]
      intro h0
      have h1 : Real.pi * Real.cos (2 * Real.pi * t) = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Real.pi_ne_zero h2
      · exact hcos h2
    · change (proj (deriv ring s)).1 * (proj (deriv (quadArc 1 (1 / 4) 0 0 0) t)).2 -
        (proj (deriv ring s)).2 * (proj (deriv (quadArc 1 (1 / 4) 0 0 0) t)).1 ≠ 0
      have hcos := key t s h.symm
      rw [deriv_quadArc, deriv_ring]
      simp only [proj]
      intro h0
      have h1 : Real.pi * Real.cos (2 * Real.pi * s) = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Real.pi_ne_zero h2
      · exact hcos h2
    · exact absurd (congrArg Sum.inr (Subsingleton.elim j j')) hxy

/-- The projection of the point `ring 0` is `(1 / 2, 0)`. -/
theorem proj_ring_zero : proj (ring 0) = (1 / 2, 0) := by
  simp [ring, proj]

/-- The projection of the point `ring (1 / 2)` is `(-1 / 2, 0)`. -/
theorem proj_ring_half : proj (ring (1 / 2)) = (-1 / 2, 0) := by
  have h : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  simp only [ring, proj, h, Real.cos_pi, Real.sin_pi]
  norm_num

/-- The projection of the point `ring (s + 1 / 4)` is `(-sin (2 π s) / 2, cos (2 π s) / 2)`. -/
theorem proj_ring_add_quarter (s : ℝ) :
    proj (ring (s + 1 / 4)) =
      (-Real.sin (2 * Real.pi * s) / 2, Real.cos (2 * Real.pi * s) / 2) := by
  have h : 2 * Real.pi * (s + 1 / 4) = 2 * Real.pi * s + Real.pi / 2 := by ring
  simp only [ring, proj, h, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- A point of the plane that is the projection both of a point of the arc `u ↦ (u, (1 - u²) / 4,
0)` and of a point of `ring` is `(-1 / 2, 0)` or `(1 / 2, 0)`. -/
theorem bow_ring_proj {s t : ℝ} {p : ℝ × ℝ} (h1 : proj (quadArc 1 (1 / 4) 0 0 0 s) = p)
    (h2 : proj (ring t) = p) : p = (-1 / 2, 0) ∨ p = (1 / 2, 0) := by
  obtain ⟨-, hsin⟩ := bow_proj_eq_iff.1 (h1.trans h2.symm)
  rw [← h2]
  simp only [proj, ring, hsin]
  rcases cos_eq_of_sin_eq_zero hsin with hc | hc
  · right
    rw [hc]
    norm_num
  · left
    rw [hc]
    norm_num

/-- The projections of the arc and the circle cross at `(-1 / 2, 0)` and at `(1 / 2, 0)`. -/
theorem crossings_ringChord :
    crossings bowArcs ringCircles = {((-1 / 2 : ℝ), (0 : ℝ)), (1 / 2, 0)} := by
  ext p
  rw [mem_crossings_iff (fun x s _ t _ h => ringChord_proj_injective x s t h), mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨i | j, i' | j', hxy, s, hs, t, ht, -, h1, h2⟩
    · exact absurd (congrArg Sum.inl (Subsingleton.elim i i')) hxy
    · exact bow_ring_proj h1 h2
    · exact bow_ring_proj h2 h1
    · exact absurd (congrArg Sum.inr (Subsingleton.elim j j')) hxy
  · rintro (rfl | rfl)
    · exact ⟨Sum.inl 0, Sum.inr 0, by decide, 1 / 4, by norm_num [parameters], 1 / 2, mem_univ _,
        bow_ne_ring _ _, by norm_num [curve, bowArcs, proj, quadArc], proj_ring_half⟩
    · exact ⟨Sum.inl 0, Sum.inr 0, by decide, 3 / 4, by norm_num [parameters], 0, mem_univ _,
        bow_ne_ring _ _, by norm_num [curve, bowArcs, proj, quadArc], proj_ring_zero⟩

/-- The circle is over a double point exactly at the parameters where its height vanishes. -/
theorem ring_mem_crossings_iff {t : ℝ} :
    proj (ring t) ∈ crossings bowArcs ringCircles ↔ Real.sin (2 * Real.pi * t) = 0 := by
  rw [crossings_ringChord, mem_insert_iff, mem_singleton_iff]
  simp only [proj, ring, Prod.mk.injEq]
  constructor
  · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> linarith
  · intro h
    rcases cos_eq_of_sin_eq_zero h with hc | hc
    · right
      rw [hc, h]
      norm_num
    · left
      rw [hc, h]
      norm_num

/-- The arc is over a double point exactly at the parameters `1 / 4` and `3 / 4`. -/
theorem bow_mem_crossings_iff {s : ℝ} :
    proj (quadArc 1 (1 / 4) 0 0 0 s) ∈ crossings bowArcs ringCircles ↔ s = 1 / 4 ∨ s = 3 / 4 := by
  rw [crossings_ringChord, mem_insert_iff, mem_singleton_iff]
  simp only [proj, quadArc, Prod.mk.injEq]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · left
      linarith
    · right
      linarith
  · rintro (rfl | rfl) <;> norm_num

/-- The end points of the arc, its middle point and the top and the bottom of the circle. -/
def ringChordMarks : Set (ℝ × ℝ) :=
  {((-1 : ℝ), (0 : ℝ)), (1, 0), (0, 0), (0, 1 / 2), (0, -1 / 2)}

/-- The five points mark the projection of the arc and the circle. -/
theorem isMarking_ringChord : IsMarking bowArcs ringCircles ringChordMarks where
  generic := isGeneric_ringChord
  finite_marks := by simp [ringChordMarks]
  marks_subset := by
    rintro p (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_, mem_carrier_iff.2 ⟨Sum.inl 0, 0, by norm_num [parameters], rfl⟩,
        by norm_num [curve, bowArcs, proj, quadArc]⟩
    · exact ⟨_, mem_carrier_iff.2 ⟨Sum.inl 0, 1, by norm_num [parameters], rfl⟩,
        by norm_num [curve, bowArcs, proj, quadArc]⟩
    · exact ⟨_, mem_carrier_iff.2 ⟨Sum.inl 0, 1 / 2, by norm_num [parameters], rfl⟩,
        by norm_num [curve, bowArcs, proj, quadArc]⟩
    · refine ⟨_, mem_carrier_iff.2 ⟨Sum.inr 0, 0 + 1 / 4, mem_univ _, rfl⟩, ?_⟩
      change proj (ring (0 + 1 / 4)) = _
      rw [proj_ring_add_quarter]
      simp
    · refine ⟨_, mem_carrier_iff.2 ⟨Sum.inr 0, 1 / 2 + 1 / 4, mem_univ _, rfl⟩, ?_⟩
      change proj (ring (1 / 2 + 1 / 4)) = _
      have h : 2 * Real.pi * (1 / 2) = Real.pi := by ring
      rw [proj_ring_add_quarter, h, Real.sin_pi, Real.cos_pi]
      norm_num
  boundary_mem _ := by norm_num [bowArcs, ringChordMarks, proj, quadArc]
  exists_mark x s _ t _ hst hs ht _ := by
    rcases x with i | j
    · have hs' := bow_mem_crossings_iff.1 hs
      have ht' := bow_mem_crossings_iff.1 ht
      refine ⟨1 / 2, ?_, ?_⟩
      · rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl
        · exact absurd hst (lt_irrefl _)
        · norm_num
        · exact absurd hst (by norm_num)
        · exact absurd hst (lt_irrefl _)
      · norm_num [curve, bowArcs, ringChordMarks, proj, quadArc]
    · have hs' : Real.sin (2 * Real.pi * s) = 0 := ring_mem_crossings_iff.1 hs
      have ht' : Real.sin (2 * Real.pi * t) = 0 := ring_mem_crossings_iff.1 ht
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs'
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 ht'
      have hn' : (n : ℝ) = 2 * s :=
        mul_right_cancel₀ Real.pi_ne_zero (by linarith : (n : ℝ) * Real.pi = 2 * s * Real.pi)
      have hm' : (m : ℝ) = 2 * t :=
        mul_right_cancel₀ Real.pi_ne_zero (by linarith : (m : ℝ) * Real.pi = 2 * t * Real.pi)
      have hnm : n < m := by
        have : (n : ℝ) < m := by linarith
        exact_mod_cast this
      have hnm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_iff.2 hnm
      refine ⟨s + 1 / 4, ⟨by linarith, by linarith⟩, ?_⟩
      change proj (ring (s + 1 / 4)) ∈ ringChordMarks
      rw [proj_ring_add_quarter, hs']
      rcases cos_eq_of_sin_eq_zero hs' with hc | hc
      · rw [hc]
        norm_num [ringChordMarks]
      · rw [hc]
        norm_num [ringChordMarks]

/-- Marks of the projection of the arc and the circle include a point of the upper half of the
circle and a point of its lower half, which is run through across the parameter `1`. -/
theorem exists_mark_ringChord {m : Set (ℝ × ℝ)}
    (h : ∀ (x : Fin 1 ⊕ Fin 1), ∀ s ∈ parameters x, ∀ t ∈ parameters x, s < t →
      proj (curve bowArcs ringCircles x s) ∈ crossings bowArcs ringCircles →
      proj (curve bowArcs ringCircles x t) ∈ crossings bowArcs ringCircles →
      (∀ u ∈ Ioo s t, proj (curve bowArcs ringCircles x u) ∉ crossings bowArcs ringCircles) →
      ∃ u ∈ Ioo s t, proj (curve bowArcs ringCircles x u) ∈ m) :
    (∃ p ∈ m, 0 < p.2) ∧ ∃ p ∈ m, p.2 < 0 := by
  have hpi := Real.pi_pos
  have hhalf : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  have hpos : ∀ u ∈ Ioo (0 : ℝ) (1 / 2), 0 < Real.sin (2 * Real.pi * u) := fun u hu =>
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hu.1]) (by nlinarith [hu.2])
  have hneg : ∀ u ∈ Ioo (1 / 2 : ℝ) 1, Real.sin (2 * Real.pi * u) < 0 := fun u hu => by
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [hu.2]) (by nlinarith [hu.1])
  constructor
  · obtain ⟨u, hu, hm⟩ := h (Sum.inr 0) 0 (mem_univ _) (1 / 2) (mem_univ _) (by norm_num)
      (ring_mem_crossings_iff.2 (by simp))
      (ring_mem_crossings_iff.2 (by rw [hhalf]; exact Real.sin_pi))
      (fun u hu hc => (hpos u hu).ne' (ring_mem_crossings_iff.1 hc))
    refine ⟨_, hm, ?_⟩
    have := hpos u hu
    change 0 < Real.sin (2 * Real.pi * u) / 2
    linarith
  · obtain ⟨u, hu, hm⟩ := h (Sum.inr 0) (1 / 2) (mem_univ _) 1 (mem_univ _) (by norm_num)
      (ring_mem_crossings_iff.2 (by rw [hhalf]; exact Real.sin_pi))
      (ring_mem_crossings_iff.2 (by rw [mul_one]; exact Real.sin_two_pi))
      (fun u hu hc => (hneg u hu).ne (ring_mem_crossings_iff.1 hc))
    refine ⟨_, hm, ?_⟩
    have := hneg u hu
    change Real.sin (2 * Real.pi * u) / 2 < 0
    linarith

/-- Within one turn the circle is over a double point at the parameters `0` and `1 / 2` only. -/
theorem ring_param_of_mem_Ico {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (h : Real.sin (2 * Real.pi * s) = 0) : s = 0 ∨ s = 1 / 2 := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  have hn' : (n : ℝ) = 2 * s :=
    mul_right_cancel₀ Real.pi_ne_zero (by linarith : (n : ℝ) * Real.pi = 2 * s * Real.pi)
  have h0 : (-1 : ℝ) < n := by linarith [hs.1]
  have h2 : (n : ℝ) < 2 := by linarith [hs.2]
  have h0' : -1 < n := by exact_mod_cast h0
  have h2' : n < 2 := by exact_mod_cast h2
  have h3 : n = 0 ∨ n = 1 := by omega
  rcases h3 with rfl | rfl
  · left
    norm_num at hn'
    linarith
  · right
    norm_num at hn'
    linarith

/-- The end points of the arc, its middle point and the top of the circle. -/
def ringChordUpperMarks : Set (ℝ × ℝ) :=
  {((-1 : ℝ), (0 : ℝ)), (1, 0), (0, 0), (0, 1 / 2)}

/-- The set `ringChordUpperMarks` is finite. -/
theorem ringChordUpperMarks_finite : ringChordUpperMarks.Finite := by
  simp [ringChordUpperMarks]

/-- The points of `ringChordUpperMarks` lie on the projection of the arc `bowArcs` and the round
circle. -/
theorem ringChordUpperMarks_subset :
    ringChordUpperMarks ⊆ proj '' carrier bowArcs ringCircles := by
  refine Subset.trans ?_ isMarking_ringChord.marks_subset
  rintro p (rfl | rfl | rfl | rfl) <;> simp [ringChordMarks]

/-- The projections of the two end points of the arc `bowArcs` lie in `ringChordUpperMarks`. -/
theorem ringChord_boundary_mem (i : Fin 1) :
    proj (bowArcs i 0) ∈ ringChordUpperMarks ∧ proj (bowArcs i 1) ∈ ringChordUpperMarks := by
  norm_num [bowArcs, ringChordUpperMarks, proj, quadArc]

/-- None of these points lies below the arc. -/
theorem ringChordUpperMarks_snd_nonneg : ∀ p ∈ ringChordUpperMarks, 0 ≤ p.2 := by
  rintro p (rfl | rfl | rfl | rfl) <;> norm_num

/-- If the parameters of the circle are confined to one turn `[0, 1)`, the segments between double
points that are seen contain one of the four points: the lower half of the circle is missed. -/
theorem exists_mark_ringChord_of_mem_Ico (x : Fin 1 ⊕ Fin 1) (s : ℝ)
    (hs : s ∈ Sum.elim (fun _ : Fin 1 => Icc (0 : ℝ) 1) (fun _ : Fin 1 => Ico (0 : ℝ) 1) x) (t : ℝ)
    (ht : t ∈ Sum.elim (fun _ : Fin 1 => Icc (0 : ℝ) 1) (fun _ : Fin 1 => Ico (0 : ℝ) 1) x)
    (hst : s < t) (hcs : proj (curve bowArcs ringCircles x s) ∈ crossings bowArcs ringCircles)
    (hct : proj (curve bowArcs ringCircles x t) ∈ crossings bowArcs ringCircles) :
    ∃ u ∈ Ioo s t, proj (curve bowArcs ringCircles x u) ∈ ringChordUpperMarks := by
  rcases x with i | j
  · have hs' := bow_mem_crossings_iff.1 hcs
    have ht' := bow_mem_crossings_iff.1 hct
    refine ⟨1 / 2, ?_, ?_⟩
    · rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl
      · exact absurd hst (lt_irrefl _)
      · norm_num
      · exact absurd hst (by norm_num)
      · exact absurd hst (lt_irrefl _)
    · norm_num [curve, bowArcs, ringChordUpperMarks, proj, quadArc]
  · have hs' := ring_param_of_mem_Ico hs (ring_mem_crossings_iff.1 hcs)
    have ht' := ring_param_of_mem_Ico ht (ring_mem_crossings_iff.1 hct)
    have hs0 : s = 0 := by
      rcases hs' with rfl | rfl
      · rfl
      · rcases ht' with rfl | rfl
        · exact absurd hst (by norm_num)
        · exact absurd hst (lt_irrefl _)
    have ht0 : t = 1 / 2 := by
      rcases ht' with rfl | rfl
      · rw [hs0] at hst
        exact absurd hst (lt_irrefl _)
      · rfl
    subst hs0 ht0
    refine ⟨0 + 1 / 4, by norm_num, ?_⟩
    change proj (ring (0 + 1 / 4)) ∈ ringChordUpperMarks
    rw [proj_ring_add_quarter]
    simp [ringChordUpperMarks]

/-! ### Marks and double points -/

/-- A point of the projection may be added to the marks of a marking. -/
theorem IsMarking.insert {k l : ℕ} {arc : Fin k → ℝ → ℝ × ℝ × ℝ} {circle : Fin l → ℝ → ℝ × ℝ × ℝ}
    {m : Set (ℝ × ℝ)} (h : IsMarking arc circle m) {p : ℝ × ℝ}
    (hp : p ∈ proj '' carrier arc circle) : IsMarking arc circle (insert p m) where
  generic := h.generic
  finite_marks := h.finite_marks.insert p
  marks_subset := insert_subset hp h.marks_subset
  boundary_mem i := ⟨mem_insert_of_mem p (h.boundary_mem i).1,
    mem_insert_of_mem p (h.boundary_mem i).2⟩
  exists_mark x s hs t ht hst hcs hct hno := by
    obtain ⟨u, hu, hm⟩ := h.exists_mark x s hs t ht hst hcs hct hno
    exact ⟨u, hu, mem_insert_of_mem p hm⟩

/-- The four end points of the two arcs that cross once are not double points of the
projection. -/
theorem cross_ends_notMem_crossings {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} :
    ∀ p ∈ ({((-1 : ℝ), (0 : ℝ)), (1, 0), (-3 / 5, -4 / 5), (3 / 5, 4 / 5)} : Set (ℝ × ℝ)),
      p ∉ crossings crossArcs circle := by
  rw [crossings_cross]
  rintro p (rfl | rfl | rfl | rfl) <;> norm_num

/-- The centre, over which the two arcs that cross once pass, is a point of their projection. -/
theorem cross_centre_mem {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} :
    ((0 : ℝ), (0 : ℝ)) ∈ proj '' carrier crossArcs circle :=
  ⟨_, mem_carrier_iff.2 ⟨Sum.inl 0, 1 / 2, by norm_num [parameters], rfl⟩,
    by norm_num [curve, crossArcs, proj, quadArc]⟩

/-- The six marks of the two arcs that cross twice are not double points of the projection. -/
theorem claspMarks_notMem_crossings {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} :
    ∀ p ∈ claspMarks, p ∉ crossings claspArcs circle := by
  rw [crossings_clasp]
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

/-- The four end points of the two arcs whose projections touch are not double points of the
projection. -/
theorem touchEnds_notMem_crossings {circle : Fin 0 → ℝ → ℝ × ℝ × ℝ} :
    ∀ p ∈ touchEnds, p ∉ crossings touchArcs circle := by
  rw [crossings_touch]
  rintro p (rfl | rfl | rfl | rfl) <;> norm_num

/-- The five marks of the arc through the circle are not double points of the projection. -/
theorem ringChordMarks_notMem_crossings :
    ∀ p ∈ ringChordMarks, p ∉ crossings bowArcs ringCircles := by
  rw [crossings_ringChord]
  rintro p (rfl | rfl | rfl | rfl | rfl) <;> norm_num

/-- The end points of the arc, its middle point and the top of the circle are not double points
of the projection. -/
theorem ringChordUpperMarks_notMem_crossings :
    ∀ p ∈ ringChordUpperMarks, p ∉ crossings bowArcs ringCircles := by
  rw [crossings_ringChord]
  rintro p (rfl | rfl | rfl | rfl) <;> norm_num

end BallCurves

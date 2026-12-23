/-
The band of a surface outside a thin tube of its boundary, in collar coordinates.
-/
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.HalfSolvable.Slice.BandModel
import Canon.Lemmas.Knot.Seifert

/-!
# The band in collar coordinates

Let `F` be a compact surface with a normal field `ν` and boundary knot `k`, `C (x, t)` smooth
coordinates of a collar `0 ≤ x ≤ 3b` extended to all `x`, and `Φ (t, x + i y) = C + y ν (C)`.  For a
radius `r < b` the part of the surface outside the disc `|z| < r` is reached by shifting the collar
(`Knot.SliceBand.Coords.moved`), so that the normal push of the shifted surface is a two-sided band
of the surface outside the thin tube.

## Main results

* `Knot.SliceBand.Coords.continuousOn_moved`, `Knot.SliceBand.Coords.continuousOn_level`.
* `Knot.SliceBand.Coords.injOn_bandPush`, `Knot.SliceBand.Coords.image_bandPush_mem_nhdsWithin`:
  the band is one-to-one and is open in the complement of the tube.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.SliceBand

/-- The normal push. -/
def push (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) := q.1 + q.2 • ν q.1

/-- Collar coordinates of a surface along its boundary knot with a radius so small that the normal
push of that width is injective and open and meets the thin tube only where the coordinates say. -/
structure Coords (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) where
  /-- The collar, extended to the plane. -/
  collar : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The distance from the knot on the collar. -/
  height : EuclideanSpace ℝ (Fin 3) → ℝ
  /-- A neighbourhood of the collar. -/
  dom : Set (EuclideanSpace ℝ (Fin 3))
  /-- A third of the width of the collar. -/
  width : ℝ
  /-- The radius of the tube. -/
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt : radius < width
  isCompact_surface : IsCompact F
  continuous_normal : Continuous ν
  continuous_collar : Continuous collar
  periodic : ∀ x t, collar (x, t + 2 * Real.pi) = collar (x, t)
  collar_zero : ∀ t, collar (0, t) = k 0 t
  isOpen_dom : IsOpen dom
  continuous_height : Continuous height
  height_nonneg : ∀ p ∈ F ∩ dom, 0 ≤ height p
  collar_mem : ∀ x t, 0 ≤ x → x ≤ 3 * width →
    collar (x, t) ∈ F ∩ dom ∧ height (collar (x, t)) = x
  injective_level : ∀ x t t', 0 ≤ x → x ≤ 3 * width → collar (x, t) = collar (x, t') →
    ∃ m : ℤ, t - t' = m * (2 * Real.pi)
  exists_angle : ∀ p ∈ F ∩ dom, height p ≤ 3 * width → ∃ V ∈ 𝓝 p, ∃ θ : EuclideanSpace ℝ (Fin 3) →
      ℝ,
    ContinuousOn θ V ∧ ∀ y ∈ F ∩ V, height y ≤ 3 * width → collar (height y, θ y) = y
  injOn_push : InjOn (push ν) (F ×ˢ Icc (-radius) radius)
  nhds_le_map_push : ∀ q ∈ F, q ∉ k.carrier → ∀ y : ℝ, |y| < radius →
    𝓝 (push ν (q, y)) ≤ map (push ν) (𝓝[F ×ˢ univ] (q, y))
  sep : ∀ q ∈ F, ∀ y : ℝ, |y| ≤ radius → ∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ radius →
    push ν (q, y) = push ν (collar (z.re, t), z.im) → q ∈ dom ∧ height q = z.re ∧ y = z.im

namespace Coords

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (D : Coords k F ν)

/-- The width is positive. -/
theorem width_pos : 0 < D.width := D.radius_pos.trans D.radius_lt

/-- The collar has every multiple of `2π` as a period. -/
theorem collar_eq_of_sub_eq {x t t' : ℝ} {m : ℤ} (h : t - t' = m * (2 * Real.pi)) :
    D.collar (x, t) = D.collar (x, t') := by
  have h1 : t = t' + m * (2 * Real.pi) := by linarith
  rw [h1]
  exact (Function.Periodic.int_mul (f := fun t => D.collar (x, t)) (D.periodic x) m) t'

/-- Points of the collar have a parameter. -/
theorem exists_param {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F ∩ D.dom)
    (h : D.height p ≤ 3 * D.width) :
    ∃ t, D.collar (D.height p, t) = p := by
  obtain ⟨V, hV, θ, -, hθ⟩ := D.exists_angle p hp h
  exact ⟨θ p, hθ p ⟨hp.1, mem_of_mem_nhds hV⟩ h⟩

open Classical in
/-- A parameter of a point of the collar. -/
def angle (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if h : p ∈ F ∩ D.dom ∧ D.height p ≤ 3 * D.width then (D.exists_param h.1 h.2).choose else 0

/-- The parameter of a point of the collar. -/
theorem collar_angle {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F ∩ D.dom)
    (h : D.height p ≤ 3 * D.width) :
    D.collar (D.height p, D.angle p) = p := by
  rw [angle, dif_pos ⟨hp, h⟩]
  exact (D.exists_param hp h).choose_spec

/-- Two parameters of one point of the collar give the same points at every height. -/
theorem collar_congr {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F ∩ D.dom)
    (h : D.height p ≤ 3 * D.width) {t t' : ℝ}
    (ht : D.collar (D.height p, t) = p) (ht' : D.collar (D.height p, t') = p) (x : ℝ) :
    D.collar (x, t) = D.collar (x, t') := by
  obtain ⟨m, hm⟩ := D.injective_level _ t t' (D.height_nonneg p hp) h (ht.trans ht'.symm)
  exact D.collar_eq_of_sub_eq hm

open Classical in
/-- The surface moved out of the tube at the level `u`. -/
def moved (q : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if q.1 ∈ D.dom ∧ D.height q.1 < D.width then
    D.collar (shift D.width D.radius (D.height q.1) q.2, D.angle q.1) else q.1

open Classical in
/-- The parameter of the family of homeomorphisms of the line: `0` on the knot, `1` off the
collar. -/
def level (p : EuclideanSpace ℝ (Fin 3)) : ℝ := if p ∈ D.dom then 1 - fade D.width (D.height p)
    else 1

/-- Off the inner collar nothing moves. -/
theorem moved_eq_self {p : EuclideanSpace ℝ (Fin 3)} (h : p ∈ D.dom → D.width ≤ D.height p)
    (u : ℝ) :
    D.moved (p, u) = p :=
  if_neg fun hc => absurd (h hc.1) (not_le.2 hc.2)

/-- On the collar the moved point is the shifted one. -/
theorem moved_eq_collar {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F ∩ D.dom)
    (h : D.height p ≤ 3 * D.width) {t : ℝ}
    (ht : D.collar (D.height p, t) = p) (u : ℝ) :
    D.moved (p, u) = D.collar (shift D.width D.radius (D.height p) u, t) := by
  by_cases hb : D.height p < D.width
  · rw [moved, if_pos ⟨hp.2, hb⟩]
    exact D.collar_congr hp h (D.collar_angle hp h) ht _
  · rw [D.moved_eq_self (fun _ => not_lt.1 hb) u, shift_of_le D.width_pos (not_lt.1 hb), ht]

/-- A point of the inner collar is shifted within it. -/
theorem exists_moved_eq {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F ∩ D.dom)
    (h : D.height p < D.width) (u : ℝ) :
    ∃ t, D.collar (D.height p, t) = p ∧
      D.moved (p, u) = D.collar (shift D.width D.radius (D.height p) u, t) ∧
        D.moved (p, u) ∈ F ∩ D.dom ∧
          D.height (D.moved (p, u)) = shift D.width D.radius (D.height p) u := by
  have hw := D.width_pos
  obtain ⟨t, ht⟩ := D.exists_param hp (by linarith)
  have h0 := (D.height_nonneg p hp).trans (le_shift D.radius_pos.le (D.height p) u (b := D.width))
  have h1 := (shift_lt_iff D.radius_pos D.radius_lt u).2 h
  have hm := D.moved_eq_collar hp (by linarith) ht u
  rw [hm]
  exact ⟨t, ht, rfl, D.collar_mem _ t h0 (by linarith)⟩

/-- The moved surface lies in the surface. -/
theorem moved_mem {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) (u : ℝ) : D.moved (p, u) ∈ F := by
  by_cases h : p ∈ D.dom ∧ D.height p < D.width
  · obtain ⟨-, -, -, hm, -⟩ := D.exists_moved_eq ⟨hp, h.1⟩ h.2 u
    exact hm.1
  · rwa [moved, if_neg h]

/-- A point away from the closed inner collar has a neighbourhood away from the inner collar. -/
theorem eventually_width_le {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F)
    (h : ¬(p ∈ D.dom ∧ D.height p < 3 * D.width)) :
    ∀ᶠ y in 𝓝[F] p, y ∈ D.dom → D.width ≤ D.height y := by
  have hw := D.width_pos
  set K := D.collar '' (Icc 0 D.width ×ˢ Icc 0 (2 * Real.pi)) with hK
  have hKc : IsClosed K :=
    ((isCompact_Icc.prod isCompact_Icc).image D.continuous_collar).isClosed
  have hpK : p ∉ K := by
    rintro ⟨⟨x, t⟩, ⟨hx, -⟩, rfl⟩
    obtain ⟨h1, h2⟩ := D.collar_mem x t hx.1 (by linarith [hx.2])
    exact h ⟨h1.2, by rw [h2]; linarith [hx.2]⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hKc.isOpen_compl.mem_nhds hpK),
    self_mem_nhdsWithin] with y hy hyF hyd
  by_contra hlt
  obtain ⟨t, ht⟩ := D.exists_param ⟨hyF, hyd⟩ (by linarith [not_le.1 hlt])
  set t' := toIcoMod Real.two_pi_pos 0 t with ht'
  have htm : t - t' = toIcoDiv Real.two_pi_pos 0 t * (2 * Real.pi) := by
    rw [ht', self_sub_toIcoMod, zsmul_eq_mul]
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 t
  rw [zero_add] at hmem
  refine hy ⟨(D.height y, t'), ⟨⟨D.height_nonneg y ⟨hyF, hyd⟩, (not_le.1 hlt).le⟩,
    hmem.1, hmem.2.le⟩, ?_⟩
  rw [← D.collar_eq_of_sub_eq htm, ht]

/-- The moving is continuous. -/
theorem continuousOn_moved : ContinuousOn D.moved (F ×ˢ univ) := by
  rintro ⟨p, u⟩ ⟨hp, -⟩
  by_cases h : p ∈ D.dom ∧ D.height p < 3 * D.width
  · obtain ⟨V, hV, θ, hθ, hθe⟩ := D.exists_angle p ⟨hp, h.1⟩ h.2.le
    have hg : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 3) × ℝ =>
        D.collar (shift D.width D.radius (D.height q.1) q.2, θ q.1)) (p, u) :=
      D.continuous_collar.continuousAt.comp
        ((((continuous_shift D.width D.radius).comp
          ((D.continuous_height.comp continuous_fst).prodMk continuous_snd)).continuousAt).prodMk
          ((hθ.continuousAt hV).comp (f := fun q : EuclideanSpace ℝ (Fin 3) × ℝ => q.1)
              continuousAt_fst))
    refine hg.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ ⟨hp, mem_univ u⟩
    have hN : ∀ᶠ q : EuclideanSpace ℝ (Fin 3) × ℝ in 𝓝 (p, u),
        q.1 ∈ V ∧ q.1 ∈ D.dom ∧ D.height q.1 < 3 * D.width := by
      refine (continuousAt_fst (p := (p, u))).eventually
        (p := fun y => y ∈ V ∧ y ∈ D.dom ∧ D.height y < 3 * D.width) ?_
      filter_upwards [hV, D.isOpen_dom.mem_nhds h.1,
        (D.continuous_height.continuousAt (x := p)).eventually_lt_const h.2] with y h1 h2 h3
      exact ⟨h1, h2, h3⟩
    filter_upwards [nhdsWithin_le_nhds hN, self_mem_nhdsWithin] with q hq hqm
    exact D.moved_eq_collar ⟨hqm.1, hq.2.1⟩ hq.2.2.le (hθe _ ⟨hqm.1, hq.1⟩ hq.2.2.le) q.2
  · refine continuousWithinAt_fst.congr_of_eventuallyEq_of_mem ?_ ⟨hp, mem_univ u⟩
    have ht : Tendsto Prod.fst (𝓝[F ×ˢ univ] (p, u)) (𝓝[F] p) :=
      continuousWithinAt_fst.tendsto_nhdsWithin fun q hq => hq.1
    filter_upwards [ht.eventually (D.eventually_width_le hp h)] with q hq
    exact D.moved_eq_self hq q.2

/-- The parameter is continuous. -/
theorem continuousOn_level : ContinuousOn D.level F := by
  intro p hp
  by_cases h : p ∈ D.dom
  · refine ((continuous_const (y := (1 : ℝ))).sub ((continuous_fade D.width).comp
      D.continuous_height)).continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hp
    filter_upwards [mem_nhdsWithin_of_mem_nhds (D.isOpen_dom.mem_nhds h)] with y hy
    exact if_pos hy
  · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq_of_mem ?_ hp
    filter_upwards [D.eventually_width_le hp fun hc => h hc.1] with y hy
    by_cases hyd : y ∈ D.dom
    · rw [level, if_pos hyd, fade_of_le D.width_pos (hy hyd), sub_zero]
    · exact if_neg hyd

/-- The parameter is not negative. -/
theorem level_nonneg {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) : 0 ≤ D.level p := by
  by_cases h : p ∈ D.dom
  · rw [level, if_pos h]
    linarith [fade_le_one D.width_pos (D.height_nonneg p ⟨hp, h⟩)]
  · rw [level, if_neg h]
    exact zero_le_one

/-- For each level the moving is injective. -/
theorem eq_of_moved_eq {p p' : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) (hp' : p' ∈ F) {u : ℝ}
    (h : D.moved (p, u) = D.moved (p', u)) : p = p' := by
  have hw := D.width_pos
  have hside : ∀ a ∈ F, a ∈ D.dom → D.height a < D.width → ∀ b ∈ F,
      D.moved (a, u) = D.moved (b, u) → b ∈ D.dom ∧ D.height b < D.width := by
    intro a ha had hah b _ hab
    by_contra hb
    obtain ⟨-, -, -, hm, hh⟩ := D.exists_moved_eq ⟨ha, had⟩ hah u
    rw [hab, moved, if_neg hb] at hm hh
    exact hb ⟨hm.2, by rw [hh]; exact (shift_lt_iff D.radius_pos D.radius_lt u).2 hah⟩
  by_cases hc : p ∈ D.dom ∧ D.height p < D.width
  · have hc' := hside p hp hc.1 hc.2 p' hp' h
    obtain ⟨t, ht, hm, -, hh⟩ := D.exists_moved_eq ⟨hp, hc.1⟩ hc.2 u
    obtain ⟨t', ht', hm', -, hh'⟩ := D.exists_moved_eq ⟨hp', hc'.1⟩ hc'.2 u
    have hx : D.height p = D.height p' :=
      shift_injective D.radius_pos D.radius_lt u (hh.symm.trans (h ▸ hh'))
    have h1 := h
    rw [hm, hm', ← hx] at h1
    obtain ⟨m, hmm⟩ := D.injective_level _ t t'
      ((D.height_nonneg p ⟨hp, hc.1⟩).trans (le_shift D.radius_pos.le _ _))
      (by linarith [(shift_lt_iff D.radius_pos D.radius_lt u).2 hc.2]) h1
    rw [← ht, ← ht', ← hx]
    exact D.collar_eq_of_sub_eq hmm
  · have hc' : ¬(p' ∈ D.dom ∧ D.height p' < D.width) := fun hh =>
      hc (hside p' hp' hh.1 hh.2 p hp h.symm)
    rwa [moved, moved, if_neg hc, if_neg hc'] at h

/-- On the collar the height of a moved point is at least that of the circle. -/
theorem radius_mul_sqrt_le_height {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) (u : ℝ)
    (h : D.moved (p, u) ∈ D.dom) :
    D.radius * √(1 - u ^ 2) ≤ D.height (D.moved (p, u)) ∧
      (p ∉ k.carrier → D.radius * √(1 - u ^ 2) < D.height (D.moved (p, u))) := by
  have hA := radius_mul_sqrt_le D.radius_pos.le u
  have hr := D.radius_lt
  by_cases hc : p ∈ D.dom ∧ D.height p < D.width
  · obtain ⟨t, ht, -, -, hh⟩ := D.exists_moved_eq ⟨hp, hc.1⟩ hc.2 u
    have h0 := D.height_nonneg p ⟨hp, hc.1⟩
    rw [hh]
    refine ⟨radius_mul_sqrt_le_shift D.radius_pos D.radius_lt h0 u, fun hk =>
      radius_mul_sqrt_lt_shift D.radius_pos D.radius_lt (h0.lt_of_ne fun h0' => hk ?_) u⟩
    rw [← ht, ← h0', D.collar_zero]
    exact mem_iUnion.2 ⟨0, t, rfl⟩
  · rw [moved, if_neg hc] at h ⊢
    have h1 : D.width ≤ D.height p := not_lt.1 fun h' => hc ⟨h, h'⟩
    exact ⟨by linarith, fun _ => by linarith⟩

/-- Every point outside the disc is a moved point. -/
theorem exists_moved {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ F) (u : ℝ)
    (h : q ∈ D.dom → D.radius * √(1 - u ^ 2) ≤ D.height q) : ∃ p ∈ F, D.moved (p, u) = q := by
  by_cases hc : q ∈ D.dom ∧ D.height q < D.width
  · have hw := D.width_pos
    obtain ⟨x, hx0, hx⟩ := exists_shift_eq D.radius_pos D.radius_lt u (h hc.1)
    obtain ⟨t, ht⟩ := D.exists_param ⟨hq, hc.1⟩ (by linarith [hc.2])
    have hxb : x < D.width :=
      (shift_lt_iff D.radius_pos D.radius_lt u).1 (by rw [hx]; exact hc.2)
    obtain ⟨hm, hh⟩ := D.collar_mem x t hx0 (by linarith)
    refine ⟨_, hm.1, ?_⟩
    rw [D.moved_eq_collar hm (by rw [hh]; linarith) (t := t) (by rw [hh]) u, hh, hx, ht]
  · exact ⟨q, hq, if_neg hc⟩

/-- The band: the normal push of the moved surface. -/
def bandPush (q : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) := push ν
    (D.moved q, D.radius * q.2)

/-- The band is continuous. -/
theorem continuousOn_bandPush : ContinuousOn D.bandPush (F ×ˢ univ) :=
  D.continuousOn_moved.add
    ((continuous_const.mul continuous_snd).continuousOn.smul
      (D.continuous_normal.comp_continuousOn D.continuousOn_moved))

/-- The band is one-to-one, its two ends included. -/
theorem injOn_bandPush : InjOn D.bandPush (F ×ˢ Icc (-1) 1) := by
  have hmem : ∀ q ∈ F ×ˢ Icc (-1 : ℝ) 1,
      (D.moved q, D.radius * q.2) ∈ F ×ˢ Icc (-D.radius) D.radius := fun q hq =>
    ⟨D.moved_mem hq.1 q.2, by nlinarith [D.radius_pos, hq.2.1],
      by nlinarith [D.radius_pos, hq.2.2]⟩
  intro q hq q' hq' h
  have h1 := D.injOn_push (hmem q hq) (hmem q' hq') h
  rw [Prod.mk.injEq, mul_right_inj' D.radius_pos.ne'] at h1
  obtain ⟨p, u⟩ := q
  obtain ⟨p', u'⟩ := q'
  obtain ⟨h1, h2⟩ := h1
  simp only at h2
  subst h2
  exact congrArg (·, u) (D.eq_of_moved_eq hq.1 hq'.1 h1)

/-- The band misses the disc, and meets its circle only over the knot. -/
theorem radius_le_of_bandPush_eq {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) {u : ℝ} (hu : |u| ≤ 1)
    {t : ℝ} {z : ℂ}
    (h : D.bandPush (p, u) = push ν (D.collar (z.re, t), z.im)) :
    D.radius ≤ ‖z‖ ∧ (‖z‖ = D.radius → |u| < 1 → p ∈ k.carrier) := by
  have key : ‖z‖ ≤ D.radius → D.moved (p, u) ∈ D.dom ∧
      ‖z‖ ^ 2 = D.height (D.moved (p, u)) ^ 2 + (D.radius * u) ^ 2 := by
    intro hz
    obtain ⟨h1, h2, h3⟩ := D.sep _ (D.moved_mem hp u) (D.radius * u)
      (by rw [abs_mul, abs_of_pos D.radius_pos]; exact mul_le_of_le_one_right D.radius_pos.le hu)
      t z hz h
    refine ⟨h1, ?_⟩
    rw [h2, h3, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hs : 0 ≤ 1 - u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
  have hc : (D.radius * √(1 - u ^ 2)) ^ 2 + (D.radius * u) ^ 2 = D.radius ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hs]
    ring
  have hc0 : 0 ≤ D.radius * √(1 - u ^ 2) := by have := D.radius_pos; positivity
  refine ⟨?_, fun hz _ => ?_⟩
  · by_contra hlt
    obtain ⟨h1, h2⟩ := key (not_le.1 hlt).le
    have h3 := (D.radius_mul_sqrt_le_height hp u h1).1
    nlinarith [norm_nonneg z, not_le.1 hlt]
  · by_contra hk
    obtain ⟨h1, h2⟩ := key hz.le
    rw [hz] at h2
    have h3 := (D.radius_mul_sqrt_le_height hp u h1).2 hk
    nlinarith

/-- The band is open outside the disc. -/
theorem image_bandPush_mem_nhdsWithin {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) {u : ℝ}
    (hu : |u| < 1) {O : Set (EuclideanSpace ℝ (Fin 3))}
    (hO : ∀ (t : ℝ) (z : ℂ), ‖z‖ < D.radius → push ν (D.collar (z.re, t), z.im) ∉ O) :
    D.bandPush '' (F ×ˢ Ioo (-1) 1) ∈ 𝓝[O] D.bandPush (p, u) := by
  have hr := D.radius_pos
  have hw := D.width_pos
  have hq := D.moved_mem hp u
  have hqk : D.moved (p, u) ∉ k.carrier := by
    intro hk
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hk
    rw [Subsingleton.elim i 0] at ht
    obtain ⟨hm, hh⟩ := D.collar_mem 0 t le_rfl (by linarith)
    rw [D.collar_zero, ht] at hm hh
    have h3 := (D.radius_mul_sqrt_le_height hp u hm.2).1
    rw [hh] at h3
    have : (0 : ℝ) < D.radius * √(1 - u ^ 2) :=
      mul_pos hr (Real.sqrt_pos.2 (by nlinarith [sq_abs u, abs_nonneg u]))
    linarith
  have hy : |D.radius * u| < D.radius := by
    rw [abs_mul, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr hu
  set S : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := F ×ˢ Ioo (-D.radius) D.radius
  have hS : S ∈ 𝓝[F ×ˢ univ] (D.moved (p, u), D.radius * u) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact prod_mem_prod self_mem_nhdsWithin (isOpen_Ioo.mem_nhds (abs_lt.1 hy))
  have h1 : push ν '' S ∈ 𝓝[O] D.bandPush (p, u) :=
    mem_nhdsWithin_of_mem_nhds (D.nhds_le_map_push _ hq hqk _ hy (image_mem_map hS))
  filter_upwards [h1, self_mem_nhdsWithin] with x ⟨⟨q', y⟩, ⟨hq', hy'⟩, hx⟩ hxO
  set v := y / D.radius with hv
  have hvy : D.radius * v = y := mul_div_cancel₀ _ hr.ne'
  have hv1 : v ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by rw [hv, lt_div_iff₀ hr]; linarith [hy'.1], by rw [hv, div_lt_one hr]; exact hy'.2⟩
  obtain ⟨p', hp', hp'e⟩ := D.exists_moved hq' v (fun hd => by
    by_contra hlt
    have hA := radius_mul_sqrt_le hr.le v
    obtain ⟨t, ht⟩ := D.exists_param ⟨hq', hd⟩ (by linarith [D.radius_lt, not_le.1 hlt])
    refine hO t ⟨D.height q', y⟩ ?_ (by rw [ht, hx]; exact hxO)
    have hs : 0 ≤ 1 - v ^ 2 := by nlinarith [hv1.1, hv1.2]
    have h0 := D.height_nonneg q' ⟨hq', hd⟩
    have hsq : D.height q' ^ 2 < (D.radius * √(1 - v ^ 2)) ^ 2 :=
      pow_lt_pow_left₀ (not_le.1 hlt) h0 two_ne_zero
    rw [← Real.sqrt_sq hr.le, Complex.norm_def, Complex.normSq_apply]
    refine Real.sqrt_lt_sqrt (by nlinarith) ?_
    rw [mul_pow, Real.sq_sqrt hs] at hsq
    simp only [← hvy]
    nlinarith)
  exact ⟨(p', v), ⟨hp', hv1⟩, by simp only [bandPush, hp'e, hvy, hx]⟩

end Coords

end Knot.SliceBand

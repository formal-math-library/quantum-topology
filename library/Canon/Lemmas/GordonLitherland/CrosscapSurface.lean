/-
The model crosscap on the edge of a half-plane.
-/
import Canon.Lemmas.GordonLitherland.CrosscapProfile
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Knot.SurfaceLocal

/-!
# The model crosscap

The model surface is the half-plane `y₀ = 0`, `y₁ ≥ -2` less a hole round the origin and less a
neck between hole and edge, with a band turned by half a turn put back into the neck.  Its edge
is a curve that runs once round the hole and is the line `y₀ = 0`, `y₁ = -2` outside a small ball.

## Main definitions

* `Knot.GordonLitherland.Crosscap.surface`, `Knot.GordonLitherland.Crosscap.edge`.

## Main results

* `Knot.GordonLitherland.Crosscap.isSurfaceAt_surface`,
  `Knot.GordonLitherland.Crosscap.isSurfaceWithEdgeAt_surface`.
* `Knot.GordonLitherland.Crosscap.mem_surface_iff_of_le`: it is the half-plane outside a ball.
-/

open Set Real
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.GordonLitherland.Crosscap

/-- The closed half-plane of the model. -/
def halfPlane : Set E3 := {p | p 0 = 0 ∧ -2 ≤ p 1}

/-- The edge line of the model. -/
def edgeLine : Set E3 := {p | p 0 = 0 ∧ p 1 = -2}

/-- The distance from the axis of height. -/
def radius (p : E3) : ℝ := √(p 1 ^ 2 + p 2 ^ 2)

/-- A function that is positive outside the hole. -/
def hole (p : E3) : ℝ := radius p - holeProfile (p 1 / radius p)

/-- The equation of the band in the neck. -/
def neckLevel (p : E3) : ℝ :=
  (-p 1 - 3 / 2) * sin (neckTwist (p 2 / -p 1)) - p 0 * cos (neckTwist (p 2 / -p 1))

/-- A function that is nonnegative on the band, across the neck. -/
def neckWidth (p : E3) : ℝ := 1 / 4 - ((-p 1 - 3 / 2) ^ 2 + p 0 ^ 2)

/-- The flat part of the model surface. -/
def IsFlat (p : E3) : Prop := p 0 = 0 ∧ -2 ≤ p 1 ∧ 0 ≤ hole p ∧ -p 1 ≤ 8 * |p 2|

/-- The twisted part of the model surface. -/
def IsBand (p : E3) : Prop := 8 * |p 2| ≤ -p 1 ∧ neckLevel p = 0 ∧ 0 ≤ neckWidth p

/-- The model surface. -/
def surface : Set E3 := {p | IsFlat p ∨ IsBand p}

/-- The edge of the model surface. -/
def edge : Set E3 :=
  {p | IsFlat p ∧ (p 1 = -2 ∨ hole p = 0) ∨ IsBand p ∧ neckWidth p = 0}

/-- The square of the distance from the axis. -/
theorem radius_sq (p : E3) : radius p ^ 2 = p 1 ^ 2 + p 2 ^ 2 := sq_sqrt (by positivity)

/-- The distance from the axis is not negative. -/
theorem radius_nonneg (p : E3) : 0 ≤ radius p := sqrt_nonneg _

/-- The absolute value of the first coordinate is at most the distance from the axis. -/
theorem abs_le_radius (p : E3) : |p 1| ≤ radius p := by
  rw [radius, ← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (by nlinarith)

/-- The cosine of a point is at least `-1`. -/
theorem neg_one_le_div_radius (p : E3) : -1 ≤ p 1 / radius p := by
  rcases (radius_nonneg p).lt_or_eq with h | h
  · rw [le_div_iff₀ h]; linarith [(abs_le.1 (abs_le_radius p)).1]
  · rw [← h, div_zero]; norm_num

/-- Outside the hole the distance from the axis is at least one. -/
theorem one_le_radius {p : E3} (h : 0 ≤ hole p) : 1 ≤ radius p := by
  have := (holeProfile_bounds (neg_one_le_div_radius p)).1
  rw [hole] at h; linarith

/-- Far from the axis is outside the hole. -/
theorem hole_pos_of_lt {p : E3} (h : 5 / 4 < radius p) : 0 < hole p := by
  have := (holeProfile_bounds (neg_one_le_div_radius p)).2.1
  rw [hole]; linarith

/-- The edge of the hole does not reach the edge line. -/
theorem hole_pos_of_eq {p : E3} (h : p 1 = -2) : 0 < hole p := by
  refine hole_pos_of_lt (lt_of_lt_of_le ?_ (abs_le_radius p))
  rw [h]; norm_num

/-- The model surface lies in the slab `|y₀| ≤ 1/2` over the half-plane. -/
theorem bounds_of_mem_surface {p : E3} (h : p ∈ surface) : -2 ≤ p 1 ∧ |p 0| ≤ 1 / 2 := by
  rcases h with ⟨h0, h1, -, -⟩ | ⟨-, -, h3⟩
  · exact ⟨h1, by rw [h0]; norm_num⟩
  · rw [neckWidth] at h3
    exact ⟨by nlinarith, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩

/-- The band lies in the neck. -/
theorem IsBand.bounds {p : E3} (h : IsBand p) : p 1 ∈ Icc (-2) (-1) ∧ |p 2| ≤ 1 / 4 := by
  obtain ⟨h1, -, h3⟩ := h
  rw [neckWidth] at h3
  have : p 1 ∈ Icc (-2 : ℝ) (-1) := ⟨by nlinarith, by nlinarith⟩
  exact ⟨this, by linarith [this.1]⟩

/-- Outside a ball of radius four the model surface is the half-plane. -/
theorem mem_surface_iff_of_le {p : E3} (hp : 4 ≤ ‖p‖) : p ∈ surface ↔ p ∈ halfPlane := by
  have hn : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  constructor
  · rintro (⟨h0, h1, -, -⟩ | hb)
    · exact ⟨h0, h1⟩
    · obtain ⟨⟨h1, h1'⟩, h2⟩ := hb.bounds
      have h3 := hb.2.2
      rw [neckWidth] at h3
      obtain ⟨h2a, h2b⟩ := abs_le.1 h2
      nlinarith [norm_nonneg p]
  · rintro ⟨h0, h1⟩
    refine Or.inl ⟨h0, h1, (hole_pos_of_lt ?_).le, ?_⟩
    · rw [h0] at hn
      nlinarith [radius_sq p, radius_nonneg p, norm_nonneg p]
    · by_contra h
      push Not at h
      rw [h0] at hn
      have h2 : |p 2| < 1 / 4 := by linarith
      obtain ⟨h2a, h2b⟩ := abs_lt.1 h2
      nlinarith [norm_nonneg p, abs_nonneg (p 2)]

/-- Outside a ball of radius four the edge of the model surface is the line. -/
theorem mem_edge_iff_of_le {p : E3} (hp : 4 ≤ ‖p‖) : p ∈ edge ↔ p ∈ edgeLine := by
  have hn : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  constructor
  · rintro (⟨⟨h0, -, hh, -⟩, h | h⟩ | ⟨hb, -⟩)
    · exact ⟨h0, h⟩
    · have := hole_pos_of_lt (p := p) (by
        rw [h0] at hn; nlinarith [radius_sq p, radius_nonneg p, norm_nonneg p])
      linarith
    · obtain ⟨⟨h1, h1'⟩, h2⟩ := hb.bounds
      have h3 := hb.2.2
      rw [neckWidth] at h3
      obtain ⟨h2a, h2b⟩ := abs_le.1 h2
      nlinarith [norm_nonneg p]
  · rintro ⟨h0, h1⟩
    rcases ((mem_surface_iff_of_le hp).2 ⟨h0, h1.ge⟩) with hf | hb
    · exact Or.inl ⟨hf, Or.inl h1⟩
    · obtain ⟨-, h2⟩ := hb.bounds
      rw [h0, h1] at hn
      obtain ⟨h2a, h2b⟩ := abs_le.1 h2
      nlinarith [norm_nonneg p]

/-- The edge lies on the surface. -/
theorem edge_subset_surface : edge ⊆ surface := by
  rintro p (⟨h, -⟩ | ⟨h, -⟩)
  · exact Or.inl h
  · exact Or.inr h

/-- The region in which the model surface is flat. -/
def flatRegion : Set E3 := {p | -p 1 < 8 * |p 2|}

/-- The region of the neck. -/
def neckRegion : Set E3 := {p | 4 * |p 2| < -p 1 ∧ (-p 1 - 3 / 2) ^ 2 + p 0 ^ 2 < 1}

/-- The flat region is open. -/
theorem isOpen_flatRegion : IsOpen flatRegion :=
  isOpen_lt (by fun_prop) (by fun_prop)

/-- The region of the neck is open. -/
theorem isOpen_neckRegion : IsOpen neckRegion :=
  (isOpen_lt (by fun_prop : Continuous fun q : E3 => 4 * |q 2|)
    (by fun_prop : Continuous fun q : E3 => -q 1)).inter
    (isOpen_lt (by fun_prop : Continuous fun q : E3 => (-q 1 - 3 / 2) ^ 2 + q 0 ^ 2)
      continuous_const)

/-- The axis avoids the flat region. -/
theorem radius_pos_of_mem_flatRegion {p : E3} (h : p ∈ flatRegion) : 0 < radius p := by
  rcases (radius_nonneg p).lt_or_eq with h' | h'
  · exact h'
  · have hz := radius_sq p
    rw [← h'] at hz
    have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    have h2 : p 2 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    simp [flatRegion, h1, h2] at h

/-- Off the axis the hole function is smooth. -/
theorem contDiffAt_hole {p : E3} (h : 0 < radius p) : ContDiffAt ℝ ∞ hole p := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := contDiff_euclidean.1 contDiff_id
  have hr : ContDiffAt ℝ ∞ radius p :=
    (((hc 1).pow 2).add ((hc 2).pow 2)).contDiffAt.sqrt (by
      have := radius_sq p; nlinarith)
  exact hr.sub (contDiff_holeProfile.contDiffAt.comp p ((hc 1).contDiffAt.div hr h.ne'))

/-- In the neck the hole is the region `-y₁ < 1`. -/
theorem hole_nonneg_iff_of_neck {p : E3} (h : p ∈ neckRegion) :
    (0 ≤ hole p ↔ p 1 ≤ -1) ∧ (hole p = 0 ↔ p 1 = -1) := by
  obtain ⟨h1, -⟩ := h
  have hl : 0 < -p 1 := by linarith [abs_nonneg (p 2)]
  have hr : 0 < radius p := lt_of_lt_of_le hl
    (le_trans (neg_le_abs _) (abs_le_radius p))
  have hsq := radius_sq p
  have hc : p 1 / radius p ≤ -(9 / 10) := by
    rw [div_le_iff₀ hr]
    nlinarith [sq_abs (p 2), abs_nonneg (p 2)]
  have he : hole p = radius p * (1 - 1 / -p 1) := by
    rw [hole, holeProfile_of_le hc, inv_div]
    field_simp
  have hiff : 1 - 1 / -p 1 = 0 ↔ p 1 = -1 := by
    rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hl.ne']
    constructor <;> intro <;> linarith
  refine ⟨?_, by rw [he, mul_eq_zero, hiff]; simp [hr.ne']⟩
  rw [he, mul_nonneg_iff_of_pos_left hr, sub_nonneg, div_le_one hl]
  constructor <;> intro <;> linarith

/-- The surface and its edge in the flat region. -/
theorem inter_flatRegion :
    surface ∩ flatRegion = {p | p 0 = 0 ∧ -2 ≤ p 1 ∧ 0 ≤ hole p} ∩ flatRegion ∧
      edge ∩ flatRegion = {p | p 0 = 0 ∧ -2 ≤ p 1 ∧ 0 ≤ hole p ∧
        (p 1 = -2 ∨ hole p = 0)} ∩ flatRegion := by
  have hb : ∀ p ∈ flatRegion, ¬IsBand p := fun p hp h => by
    have h1 : -p 1 < 8 * |p 2| := hp
    linarith [h.1]
  constructor <;> ext p <;> refine and_congr_left fun hp => ?_
  · exact ⟨fun h => (h.resolve_right (hb p hp)).imp_right fun h => ⟨h.1, h.2.1⟩,
      fun h => Or.inl ⟨h.1, h.2.1, h.2.2, le_of_lt hp⟩⟩
  · exact ⟨fun h => (h.resolve_right fun h' => hb p hp h'.1).elim fun hf he =>
        ⟨hf.1, hf.2.1, hf.2.2.1, he⟩,
      fun h => Or.inl ⟨⟨h.1, h.2.1, h.2.2.1, le_of_lt hp⟩, h.2.2.2⟩⟩

/-- The surface and its edge in the neck. -/
theorem inter_neckRegion :
    surface ∩ neckRegion = {p | neckLevel p = 0 ∧ 0 ≤ neckWidth p} ∩ neckRegion ∧
      edge ∩ neckRegion = {p | neckLevel p = 0 ∧ neckWidth p = 0} ∩ neckRegion := by
  have flat : ∀ p ∈ neckRegion, -p 1 ≤ 8 * |p 2| →
      (neckLevel p = 0 ↔ p 0 = 0) := fun p hp h => by
    have hl : 0 < -p 1 := by linarith [abs_nonneg (p 2), hp.1]
    have hs := sin_neckTwist (q := p 2 / -p 1) (by
      rw [abs_div, abs_of_pos hl, le_div_iff₀ hl]; linarith)
    have hc : cos (neckTwist (p 2 / -p 1)) ≠ 0 := fun hc => by
      have := sin_sq_add_cos_sq (neckTwist (p 2 / -p 1))
      rw [hs, hc] at this; norm_num at this
    simp [neckLevel, hs, hc]
  have width : ∀ p : E3, p 0 = 0 →
      (0 ≤ neckWidth p ↔ -2 ≤ p 1 ∧ p 1 ≤ -1) ∧
        (neckWidth p = 0 ↔ p 1 = -2 ∨ p 1 = -1) := fun p h0 => by
    have e : neckWidth p = (p 1 + 2) * (-1 - p 1) := by rw [neckWidth, h0]; ring
    refine ⟨⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩, by rw [e, mul_eq_zero]; constructor <;>
      (rintro (h | h) <;> [left; right] <;> linarith)⟩
    · rw [e] at h; nlinarith
    · rw [e] at h; nlinarith
    · rw [e]; exact mul_nonneg (by linarith [h.1]) (by linarith [h.2])
  constructor <;> ext p <;> refine and_congr_left fun hp => ?_
  · obtain ⟨hh, -⟩ := hole_nonneg_iff_of_neck hp
    refine ⟨?_, fun h => ?_⟩
    · rintro (⟨h0, h1, h2, h3⟩ | h)
      · exact ⟨(flat p hp h3).2 h0, (width p h0).1.2 ⟨h1, hh.1 h2⟩⟩
      · exact h.2
    · rcases le_or_gt (8 * |p 2|) (-p 1) with h' | h'
      · exact Or.inr ⟨h', h⟩
      · have h0 := (flat p hp h'.le).1 h.1
        have h1 := (width p h0).1.1 h.2
        exact Or.inl ⟨h0, h1.1, hh.2 h1.2, h'.le⟩
  · obtain ⟨hh, hh'⟩ := hole_nonneg_iff_of_neck hp
    refine ⟨?_, fun h => ?_⟩
    · rintro (⟨⟨h0, h1, h2, h3⟩, h4⟩ | h)
      · exact ⟨(flat p hp h3).2 h0, (width p h0).2.2 (h4.imp_right hh'.1)⟩
      · exact ⟨h.1.2.1, h.2⟩
    · rcases le_or_gt (8 * |p 2|) (-p 1) with h' | h'
      · exact Or.inr ⟨⟨h', h.1, h.2.ge⟩, h.2⟩
      · have h0 := (flat p hp h'.le).1 h.1
        have h1 := (width p h0).1.1 h.2.ge
        exact Or.inl ⟨⟨h0, h1.1, hh.2 h1.2, h'.le⟩, ((width p h0).2.1 h.2).imp_right hh'.2⟩

/-- The two regions cover the model surface. -/
theorem mem_region_of_mem_surface {p : E3} (h : p ∈ surface) :
    p ∈ flatRegion ∨ p ∈ neckRegion := by
  rcases h with ⟨h0, h1, h2, h3⟩ | h
  · rcases h3.lt_or_eq with h3 | h3
    · exact Or.inl h3
    refine Or.inr ?_
    have hr := one_le_radius h2
    have hsq := radius_sq p
    have hl : 0 < -p 1 := by
      rcases eq_or_ne (p 1) 0 with h | h
      · rw [h] at h3 hsq; simp at h3; rw [h3] at hsq; nlinarith
      · exact lt_of_le_of_ne (h3 ▸ by positivity) fun e => h (by linarith)
    refine ⟨by linarith, ?_⟩
    rw [h0]
    nlinarith [sq_abs (p 2)]
  · refine Or.inr ⟨?_, ?_⟩
    · linarith [h.1, h.bounds.1.2, abs_nonneg (p 2)]
    · have := h.2.2; rw [neckWidth] at this; linarith

/-- The derivative of a function along a line is the value of its differential. -/
theorem fderiv_eq_of_line {f : E3 → ℝ} {p v : E3} (hf : DifferentiableAt ℝ f p) {c : ℝ}
    (h : HasDerivAt (fun s : ℝ => f (p + s • v)) c 0) : fderiv ℝ f p v = c := by
  have hline : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).unique h

/-- The neck equation is smooth in the neck. -/
theorem contDiffOn_neckLevel : ContDiffOn ℝ ∞ neckLevel neckRegion := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := contDiff_euclidean.1 contDiff_id
  have hn : ContDiffOn ℝ ∞ (fun q : E3 => neckTwist (q 2 / -q 1)) neckRegion :=
    contDiff_neckTwist.comp_contDiffOn ((hc 2).contDiffOn.div (hc 1).neg.contDiffOn
      fun q hq => by linarith [hq.1, abs_nonneg (q 2)])
  exact (((hc 1).neg.sub contDiff_const).contDiffOn.mul (contDiff_sin.comp_contDiffOn hn)).sub
    ((hc 0).contDiffOn.mul (contDiff_cos.comp_contDiffOn hn))

/-- The width function is smooth. -/
theorem contDiff_neckWidth : ContDiff ℝ ∞ neckWidth := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := contDiff_euclidean.1 contDiff_id
  exact contDiff_const.sub ((((hc 1).neg.sub contDiff_const).pow 2).add ((hc 0).pow 2))

/-- The neck equation and the width are linear along the lines that keep the slope. -/
theorem neck_line {p : E3} (hp : p ∈ neckRegion) (dl dz : ℝ) :
    let v := vec dz (-dl) (p 2 / -p 1 * dl)
    fderiv ℝ neckLevel p v = dl * sin (neckTwist (p 2 / -p 1)) -
        dz * cos (neckTwist (p 2 / -p 1)) ∧
      fderiv ℝ neckWidth p v = -2 * ((-p 1 - 3 / 2) * dl + p 0 * dz) := by
  intro v
  have hl : 0 < -p 1 := by linarith [hp.1, abs_nonneg (p 2)]
  have e0 : ∀ s : ℝ, (p + s • v) 0 = p 0 + s * dz := fun s => by simp [v]
  have e1 : ∀ s : ℝ, -(p + s • v) 1 = -p 1 + s * dl := fun s => by simp [v]; ring
  have e2 : ∀ s : ℝ, (p + s • v) 2 = p 2 / -p 1 * (-p 1 + s * dl) := fun s => by
    rw [mul_add, div_mul_cancel₀ _ hl.ne']; simp [v]; ring
  refine ⟨fderiv_eq_of_line
    ((contDiffOn_neckLevel.contDiffAt (isOpen_neckRegion.mem_nhds hp)).differentiableAt
      (by simp)) ?_, fderiv_eq_of_line (contDiff_neckWidth.differentiable (by simp) p) ?_⟩
  · have hev : (fun s : ℝ => neckLevel (p + s • v)) =ᶠ[𝓝 0] fun s : ℝ =>
        (-p 1 - 3 / 2 + s * dl) * sin (neckTwist (p 2 / -p 1)) -
          (p 0 + s * dz) * cos (neckTwist (p 2 / -p 1)) := by
      have hc : Filter.Tendsto (fun s : ℝ => -p 1 + s * dl) (𝓝 0) (𝓝 (-p 1)) :=
        (by fun_prop : Continuous fun s : ℝ => -p 1 + s * dl).tendsto' 0 _ (by simp)
      filter_upwards [hc.eventually (eventually_gt_nhds hl)] with s hs
      have hq : (p + s • v) 2 / -(p + s • v) 1 = p 2 / -p 1 := by
        rw [e1, e2, mul_div_assoc, div_self hs.ne', mul_one]
      rw [neckLevel, hq, e0, e1]
      ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const dl).const_add (-p 1 - 3 / 2)).mul_const
      (sin (neckTwist (p 2 / -p 1))) |>.fun_sub ((((hasDerivAt_id (0 : ℝ)).mul_const
        dz).const_add (p 0)).mul_const (cos (neckTwist (p 2 / -p 1))))
  · have he : (fun s : ℝ => neckWidth (p + s • v)) = fun s : ℝ =>
        1 / 4 - (((-p 1 - 3 / 2) + s * dl) ^ 2 + (p 0 + s * dz) ^ 2) := funext fun s => by
      rw [neckWidth, e0, e1]; ring
    rw [he]
    have hd := (((((hasDerivAt_id (0 : ℝ)).mul_const dl).const_add (-p 1 - 3 / 2)).fun_pow 2
      ).fun_add ((((hasDerivAt_id (0 : ℝ)).mul_const dz).const_add (p 0)).fun_pow 2)).const_sub
        (1 / 4 : ℝ)
    refine hd.congr_deriv ?_
    simp
    ring

/-- The height is a regular function. -/
theorem contDiff_apply_zero : ContDiff ℝ ∞ fun q : E3 => q 0 :=
  contDiff_euclidean.1 contDiff_id 0

/-- The differential of the height is the height. -/
theorem fderiv_apply_zero (p v : E3) : fderiv ℝ (fun q : E3 => q 0) p v = v 0 := by
  have h := (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt (x := p)
  exact congrArg (fun D : E3 →L[ℝ] ℝ => D v) h.fderiv

/-- The model surface is a surface off its edge. -/
theorem isSurfaceAt_surface {p : E3} (hp : p ∈ surface \ edge) : IsSurfaceAt surface p := by
  rcases mem_region_of_mem_surface hp.1 with hr | hr
  · have hp' : p ∈ {q : E3 | q 0 = 0 ∧ -2 ≤ q 1 ∧ 0 ≤ hole q} ∩ flatRegion :=
      inter_flatRegion.1 ▸ ⟨hp.1, hr⟩
    have hne : ¬(p 1 = -2 ∨ hole p = 0) := fun h =>
      hp.2 ((inter_flatRegion.2.symm ▸ ⟨⟨hp'.1.1, hp'.1.2.1, hp'.1.2.2, h⟩, hr⟩ :
        p ∈ edge ∩ flatRegion)).1
    push Not at hne
    set U := flatRegion ∩ {q : E3 | -2 < q 1} ∩ hole ⁻¹' Ioi 0 with hU
    have hUo : IsOpen U := by
      have hc : ContinuousOn hole (flatRegion ∩ {q : E3 | -2 < q 1}) := fun q hq =>
        (contDiffAt_hole (radius_pos_of_mem_flatRegion hq.1)).continuousAt.continuousWithinAt
      exact hc.isOpen_inter_preimage
        (isOpen_flatRegion.inter (isOpen_lt continuous_const (by fun_prop))) isOpen_Ioi
    have hpU : p ∈ U := ⟨⟨hr, lt_of_le_of_ne hp'.1.2.1 (Ne.symm hne.1)⟩,
      lt_of_le_of_ne hp'.1.2.2 (Ne.symm hne.2)⟩
    refine isSurfaceAt_of_levelSet hUo hpU (f := fun q : E3 => q 0)
      (contMDiff_iff_contDiff.2 contDiff_apply_zero).contMDiffOn ?_ ?_
    · rw [mfderiv_eq_fderiv]
      intro h
      have := fderiv_apply_zero p (vec 1 0 0)
      rw [h, vec_zero] at this
      exact (zero_ne_one (α := ℝ)) this
    · ext q
      refine and_congr_left fun hq => ⟨fun h => ?_, fun h => ?_⟩
      · exact ((inter_flatRegion.1 ▸ ⟨h, hq.1.1⟩ :
          q ∈ {q : E3 | q 0 = 0 ∧ -2 ≤ q 1 ∧ 0 ≤ hole q} ∩ flatRegion)).1.1
      · exact (inter_flatRegion.1.symm ▸ ⟨⟨h, le_of_lt hq.1.2, le_of_lt hq.2⟩, hq.1.1⟩ :
          q ∈ surface ∩ flatRegion).1
  · have hp' : p ∈ {q | neckLevel q = 0 ∧ 0 ≤ neckWidth q} ∩ neckRegion :=
      inter_neckRegion.1 ▸ ⟨hp.1, hr⟩
    have hne : 0 < neckWidth p := lt_of_le_of_ne hp'.1.2 fun h =>
      hp.2 ((inter_neckRegion.2.symm ▸ ⟨⟨hp'.1.1, h.symm⟩, hr⟩ : p ∈ edge ∩ neckRegion)).1
    refine isSurfaceAt_of_levelSet (isOpen_neckRegion.inter
      (isOpen_lt continuous_const contDiff_neckWidth.continuous)) (p := p) ⟨hr, hne⟩
      (f := neckLevel) ((contMDiffOn_iff_contDiffOn.2 contDiffOn_neckLevel).mono
        inter_subset_left) ?_ ?_
    · rw [mfderiv_eq_fderiv]
      intro h
      have := (neck_line hr (sin (neckTwist (p 2 / -p 1)))
        (-cos (neckTwist (p 2 / -p 1)))).1
      rw [h] at this
      replace this : (0 : ℝ) = _ := this
      linarith [sin_sq_add_cos_sq (neckTwist (p 2 / -p 1))]
    · ext q
      refine and_congr_left fun hq => ⟨fun h => ?_, fun h => ?_⟩
      · exact ((inter_neckRegion.1 ▸ ⟨h, hq.1⟩ :
          q ∈ {q | neckLevel q = 0 ∧ 0 ≤ neckWidth q} ∩ neckRegion)).1.1
      · exact (inter_neckRegion.1.symm ▸ ⟨⟨h, le_of_lt hq.2⟩, hq.1⟩ :
          q ∈ surface ∩ neckRegion).1

/-- The model surface has the model curve as its edge. -/
theorem isSurfaceWithEdgeAt_surface {p : E3} (hp : p ∈ edge) :
    IsSurfaceWithEdgeAt surface edge p := by
  have hps := edge_subset_surface hp
  rcases mem_region_of_mem_surface hps with hr | hr
  · have hp' : p ∈ {q : E3 | q 0 = 0 ∧ -2 ≤ q 1 ∧ 0 ≤ hole q ∧
        (q 1 = -2 ∨ hole q = 0)} ∩ flatRegion := inter_flatRegion.2 ▸ ⟨hp, hr⟩
    have hc : ContinuousOn hole flatRegion := fun q hq =>
      (contDiffAt_hole (radius_pos_of_mem_flatRegion hq)).continuousAt.continuousWithinAt
    have hf : ∀ U : Set E3, ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (fun q : E3 => q 0) U := fun U =>
      (contMDiff_iff_contDiff.2 contDiff_apply_zero).contMDiffOn
    have hv : ∀ q : E3, mfderiv (𝓡 3) 𝓘(ℝ) (fun q : E3 => q 0) q (vec 1 0 0) ≠ (0 : ℝ) :=
      fun q => by
        rw [mfderiv_eq_fderiv]
        exact fun h => by simpa using (fderiv_apply_zero q _).symm.trans h
    rcases hp'.1.2.2.2 with he | he
    · refine isSurfaceWithEdgeAt_of_levelSet (hc.isOpen_inter_preimage isOpen_flatRegion
        isOpen_Ioi) (p := p) ⟨hr, hole_pos_of_eq he⟩ (f := fun q : E3 => q 0)
        (h := fun q : E3 => q 1 + 2) (hf _) (contMDiff_iff_contDiff.2
          ((contDiff_euclidean.1 contDiff_id 1).add contDiff_const)).contMDiffOn
        (v := vec 1 0 0) (w := vec 0 1 0) (hv p) ?_ ?_ ?_ ?_
      · rw [mfderiv_eq_fderiv]; exact fderiv_apply_zero p _
      · rw [mfderiv_eq_fderiv]
        intro h
        have h1 := ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt (x := p)).add_const
          (2 : ℝ)
        erw [h1.fderiv] at h
        exact one_ne_zero (α := ℝ) h
      · ext q
        refine and_congr_left fun hq => ⟨fun h => ?_, fun h => ?_⟩
        · have := (inter_flatRegion.1 ▸ ⟨h, hq.1⟩ :
            q ∈ {q : E3 | q 0 = 0 ∧ -2 ≤ q 1 ∧ 0 ≤ hole q} ∩ flatRegion)
          exact ⟨this.1.1, show 0 ≤ q 1 + 2 by linarith [this.1.2.1]⟩
        · obtain ⟨h0, h1⟩ : q 0 = 0 ∧ 0 ≤ q 1 + 2 := h
          exact (inter_flatRegion.1.symm ▸ ⟨⟨h0, by linarith, le_of_lt hq.2⟩, hq.1⟩ :
            q ∈ surface ∩ flatRegion).1
      · ext q
        refine and_congr_left fun hq => ⟨fun h => ?_, fun h => ?_⟩
        · have := (inter_flatRegion.2 ▸ ⟨h, hq.1⟩ : q ∈ {q : E3 | q 0 = 0 ∧ -2 ≤ q 1 ∧
            0 ≤ hole q ∧ (q 1 = -2 ∨ hole q = 0)} ∩ flatRegion)
          refine ⟨this.1.1, show q 1 + 2 = 0 from ?_⟩
          rcases this.1.2.2.2 with e | e
          · linarith
          · linarith [show 0 < hole q from hq.2]
        · obtain ⟨h0, h1⟩ : q 0 = 0 ∧ q 1 + 2 = 0 := h
          exact (inter_flatRegion.2.symm ▸
            ⟨⟨h0, by linarith, le_of_lt hq.2, Or.inl (by linarith)⟩, hq.1⟩ :
            q ∈ edge ∩ flatRegion).1
    · have hp1 : -2 < p 1 := lt_of_le_of_ne hp'.1.2.1 fun h =>
        (hole_pos_of_eq h.symm).ne' he
      have hr0 := radius_pos_of_mem_flatRegion hr
      refine isSurfaceWithEdgeAt_of_levelSet (isOpen_flatRegion.inter
        (isOpen_lt continuous_const (by fun_prop : Continuous fun q : E3 => q 1)))
        (p := p) ⟨hr, hp1⟩ (f := fun q : E3 => q 0) (h := hole) (hf _)
        (contMDiffOn_iff_contDiffOn.2 fun q hq =>
          (contDiffAt_hole (radius_pos_of_mem_flatRegion hq.1)).contDiffWithinAt)
        (v := vec 1 0 0) (w := vec 0 (p 1) (p 2)) (hv p) ?_ ?_ ?_ ?_
      · rw [mfderiv_eq_fderiv]; exact fderiv_apply_zero p _
      · have hd : fderiv ℝ hole p (vec 0 (p 1) (p 2)) = radius p := by
          refine fderiv_eq_of_line ((contDiffAt_hole hr0).differentiableAt (by simp)) ?_
          have hev : (fun s : ℝ => hole (p + s • vec 0 (p 1) (p 2))) =ᶠ[𝓝 0]
              fun s => (1 + s) * radius p - holeProfile (p 1 / radius p) := by
            filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
            have e : radius (p + s • vec 0 (p 1) (p 2)) = (1 + s) * radius p := by
              rw [radius, radius, show (1 + s) * √(p 1 ^ 2 + p 2 ^ 2) =
                √((1 + s) ^ 2 * (p 1 ^ 2 + p 2 ^ 2)) by
                  rw [sqrt_mul (sq_nonneg _), sqrt_sq (by linarith)]]
              congr 1; simp; ring
            rw [hole, e]
            congr 2
            simp only [PiLp.add_apply, PiLp.smul_apply, vec_one, smul_eq_mul]
            rw [show p 1 + s * p 1 = (1 + s) * p 1 by ring,
              mul_div_mul_left _ _ (by linarith : (1 + s : ℝ) ≠ 0)]
          refine HasDerivAt.congr_of_eventuallyEq ?_ hev
          simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const (radius p)).sub_const
            (holeProfile (p 1 / radius p))
        rw [mfderiv_eq_fderiv]
        exact fun h => hr0.ne' (hd.symm.trans h)
      · ext q
        refine and_congr_left fun hq => ⟨fun h => ?_, fun h => ?_⟩
        · have := (inter_flatRegion.1 ▸ ⟨h, hq.1⟩ :
            q ∈ {q : E3 | q 0 = 0 ∧ -2 ≤ q 1 ∧ 0 ≤ hole q} ∩ flatRegion)
          exact ⟨this.1.1, this.1.2.2⟩
        · exact (inter_flatRegion.1.symm ▸ ⟨⟨h.1, le_of_lt hq.2, h.2⟩, hq.1⟩ :
            q ∈ surface ∩ flatRegion).1
      · ext q
        refine and_congr_left fun hq => ⟨fun h => ?_, fun h => ?_⟩
        · have := (inter_flatRegion.2 ▸ ⟨h, hq.1⟩ : q ∈ {q : E3 | q 0 = 0 ∧ -2 ≤ q 1 ∧
            0 ≤ hole q ∧ (q 1 = -2 ∨ hole q = 0)} ∩ flatRegion)
          refine ⟨this.1.1, this.1.2.2.2.resolve_left fun e => ?_⟩
          linarith [show -2 < q 1 from hq.2]
        · exact (inter_flatRegion.2.symm ▸
            ⟨⟨h.1, le_of_lt hq.2, h.2.ge, Or.inr h.2⟩, hq.1⟩ : q ∈ edge ∩ flatRegion).1
  · have hp' : p ∈ {q | neckLevel q = 0 ∧ neckWidth q = 0} ∩ neckRegion :=
      inter_neckRegion.2 ▸ ⟨hp, hr⟩
    obtain ⟨φ, hφ⟩ : ∃ φ, φ = neckTwist (p 2 / -p 1) := ⟨_, rfl⟩
    have hline := fun dl dz => neck_line hr dl dz
    simp only [← hφ] at hline
    refine isSurfaceWithEdgeAt_of_levelSet isOpen_neckRegion hr (f := neckLevel) (h := neckWidth)
      (contMDiffOn_iff_contDiffOn.2 contDiffOn_neckLevel)
      (contMDiff_iff_contDiff.2 contDiff_neckWidth).contMDiffOn
      (v := vec (-cos φ) (-sin φ) (p 2 / -p 1 * sin φ))
      (w := vec (sin φ) (-cos φ) (p 2 / -p 1 * cos φ)) ?_ ?_ ?_
      inter_neckRegion.1 inter_neckRegion.2
    · rw [mfderiv_eq_fderiv]
      intro h
      have := ((hline (sin φ) (-cos φ)).1).symm.trans h
      replace this : sin φ * sin φ - -cos φ * cos φ = (0 : ℝ) := this
      linarith [sin_sq_add_cos_sq φ]
    · rw [mfderiv_eq_fderiv]
      exact (hline (cos φ) (sin φ)).1.trans (by ring_nf; rfl)
    · rw [mfderiv_eq_fderiv]
      intro h
      have h2 : (-p 1 - 3 / 2) * cos φ + p 0 * sin φ = 0 := by
        have h3 : -2 * ((-p 1 - 3 / 2) * cos φ + p 0 * sin φ) = (0 : ℝ) :=
          ((hline (cos φ) (sin φ)).2).symm.trans h
        linarith
      have hg : (-p 1 - 3 / 2) * sin φ - p 0 * cos φ = 0 := hφ ▸ hp'.1.1
      have hw := hp'.1.2
      rw [neckWidth] at hw
      have key : ((-p 1 - 3 / 2) * cos φ + p 0 * sin φ) ^ 2 +
          ((-p 1 - 3 / 2) * sin φ - p 0 * cos φ) ^ 2 =
          ((-p 1 - 3 / 2) ^ 2 + p 0 ^ 2) * (sin φ ^ 2 + cos φ ^ 2) := by ring
      rw [h2, hg, sin_sq_add_cos_sq] at key
      linarith

end Knot.GordonLitherland.Crosscap

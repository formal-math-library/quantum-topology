/-
The flat sectors over the arcs of a tetrahedral point.
-/
import Canon.InstantonFloer.Webs.Foam
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Sectors over great-circle arcs

The flat sector over an arc from `a` to `b` with middle `m` is an angle in the plane of `a` and `m`.
Near an inner point it is this plane, and near a point of the ray of `a` it is a half-plane.

## Main results

* `FurtherNotions.FoamSeams.IsArc`: an arc with its middle.
* `FurtherNotions.FoamSeams.IsArc.eventually_mem_iff_plane`, `IsArc.eventually_mem_iff_half`.
-/

open Set Filter Topology InstantonWeb
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherNotions.FoamSeams

/-- The great-circle arc from `a` to `b`, of length at most `π`, has the middle `m`, and `c` is the
cosine of half its length. -/
structure IsArc (a b m : Space) (c : ℝ) : Prop where
  /-- The first end is on the sphere. -/
  norm_left : ‖a‖ = 1
  /-- The middle is on the sphere. -/
  norm_middle : ‖m‖ = 1
  /-- The cosine of half the length. -/
  inner_eq : ⟪a, m⟫ = c
  /-- The arc has at most the length `π`. -/
  nonneg : 0 ≤ c
  /-- The second end is the reflection of the first in the middle. -/
  eq_sub : b = (2 * c) • m - a
  /-- The two ends are different. -/
  ne : a ≠ b

namespace IsArc

variable {a b m : Space} {c : ℝ} (h : IsArc a b m c)
include h

/-- An arc is not a point, so half its length has cosine less than one. -/
theorem lt_one : c < 1 := by
  rw [← h.inner_eq, inner_lt_one_iff_real_of_norm_eq_one h.norm_left h.norm_middle]
  rintro rfl
  have hc : c = 1 := by rw [← h.inner_eq, real_inner_self_eq_norm_sq, h.norm_left, one_pow]
  refine h.ne ?_
  rw [h.eq_sub, hc]
  module

/-- The first end and the middle are linearly independent. -/
theorem linearIndependent : LinearIndependent ℝ ![a, m] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have h1 := congrArg (fun x => ⟪a, x⟫) hst
  have h2 := congrArg (fun x => ⟪m, x⟫) hst
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h.norm_left,
    h.norm_middle, h.inner_eq, real_inner_comm a m, inner_zero_right, one_pow, mul_one] at h1 h2
  have hc : 0 < 1 - c ^ 2 := by nlinarith [h.nonneg, h.lt_one]
  have ht : t * (1 - c ^ 2) = 0 := by linear_combination h2 - c * h1
  have ht0 : t = 0 := (mul_eq_zero.1 ht).resolve_right hc.ne'
  exact ⟨by simpa [ht0] using h1, ht0⟩

/-- The sector over the arc is an angle in the plane of its first end and its middle. -/
theorem mem_arcSector_iff {x : Space} : x ∈ arcSector a b m ↔
    ∃ s t : ℝ, s • a + t • m = x ∧ 0 ≤ t ∧ 0 ≤ 2 * c * s + t := by
  have hc := h.nonneg
  constructor
  · rintro ⟨p, q, r, hp, hq, hr, rfl⟩
    refine ⟨p - q, r + 2 * c * q, ?_, by positivity, ?_⟩
    · rw [h.eq_sub]
      module
    · have : 0 ≤ 2 * c * p + r := by positivity
      linarith
  · rintro ⟨s, t, rfl, ht, hst⟩
    rcases le_total 0 s with hs | hs
    · exact ⟨s, 0, t, hs, le_rfl, ht, by module⟩
    · refine ⟨0, -s, 2 * c * s + t, le_rfl, by linarith, hst, ?_⟩
      rw [h.eq_sub]
      module

/-- The coordinates in the plane of the arc. -/
def plane (_ : IsArc a b m c) : ℝ × ℝ →ₗ[ℝ] Space :=
  (LinearMap.toSpanSingleton ℝ Space a).coprod (LinearMap.toSpanSingleton ℝ Space m)

/-- The coordinates are a closed embedding of the plane. -/
theorem isClosedEmbedding_plane : IsClosedEmbedding h.plane := by
  refine LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot'.2 fun p hp => ?_)
  have := LinearIndependent.pair_iff.1 h.linearIndependent p.1 p.2 (by simpa [plane] using hp)
  exact Prod.ext this.1 this.2

/-- The sector over an arc is closed. -/
theorem isClosed_arcSector : IsClosed (arcSector a b m) := by
  have e : arcSector a b m = h.plane '' {p | 0 ≤ p.2 ∧ 0 ≤ 2 * c * p.1 + p.2} := by
    ext x
    rw [h.mem_arcSector_iff]
    constructor
    · rintro ⟨s, t, hx, ht⟩
      exact ⟨(s, t), ht, by simpa [plane] using hx⟩
    · rintro ⟨p, hp, hx⟩
      exact ⟨p.1, p.2, by simpa [plane] using hx, hp⟩
  rw [e]
  refine h.isClosedEmbedding_plane.isClosedMap _ ?_
  exact (isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_const ((continuous_const.mul continuous_fst).add continuous_snd))

/-- What holds for coordinates near those of a point holds for the coordinates of points near it. -/
theorem eventually_plane {P : ℝ × ℝ → Prop} {p : ℝ × ℝ} (hP : ∀ᶠ y in 𝓝 p, P y) :
    ∀ᶠ x in 𝓝 (p.1 • a + p.2 • m), ∀ s t : ℝ, s • a + t • m = x → P (s, t) := by
  rw [h.isClosedEmbedding_plane.isInducing.nhds_eq_comap, eventually_comap] at hP
  have e : h.plane p = p.1 • a + p.2 • m := by simp [plane]
  rw [← e]
  exact hP.mono fun x hx s t hst => hx (s, t) (by simpa [plane] using hst)

/-- **Near a point of the ray of an end the sector is a half-plane.** -/
theorem eventually_mem_iff_half {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in 𝓝 (r • a), x ∈ arcSector a b m ↔ ∃ s t : ℝ, s • a + t • m = x ∧ 0 ≤ t := by
  have h1 := h.eventually_plane (P := fun p => 0 < p.1) (p := (r, 0))
    (continuous_fst.continuousAt.eventually_const_lt hr)
  simp only [zero_smul, add_zero] at h1
  filter_upwards [h1] with x hx
  rw [h.mem_arcSector_iff]
  have hc := h.nonneg
  refine exists_congr fun s => exists_congr fun t => and_congr_right fun e =>
    and_iff_left_of_imp fun ht => ?_
  have := hx s t e
  positivity

/-- **Near a point that is on the ray of neither end the sector is a plane.** -/
theorem eventually_mem_iff_plane {x : Space} (hx : x ∈ arcSector a b m)
    (ha : ∀ r : ℝ, 0 ≤ r → x ≠ r • a) (hb : ∀ r : ℝ, 0 ≤ r → x ≠ r • b) :
    ∀ᶠ y in 𝓝 x, y ∈ arcSector a b m ↔ ∃ s t : ℝ, s • a + t • m = y := by
  have hc := h.nonneg
  obtain ⟨s, t, rfl, ht, hst⟩ := h.mem_arcSector_iff.1 hx
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ht fun e => ?_
    rcases le_total 0 s with hs | hs
    · exact ha s hs (by rw [← e]; module)
    · rw [← e, add_zero] at hst
      rcases hs.eq_or_lt with rfl | hs
      · exact ha 0 le_rfl (by rw [← e]; module)
      · have hc0 : c = 0 := by nlinarith
        refine hb (-s) (by linarith) ?_
        rw [h.eq_sub, hc0, ← e]
        module
  have hst0 : 0 < 2 * c * s + t := by
    refine lt_of_le_of_ne hst fun e => ?_
    have hs : s ≤ 0 := by
      by_contra hs
      push Not at hs
      have : 0 ≤ 2 * c * s := by positivity
      linarith
    refine hb (-s) (by linarith) ?_
    rw [h.eq_sub, show t = -(2 * c * s) by linarith]
    module
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), 0 < p.2 :=
    continuous_snd.continuousAt.eventually_const_lt ht0
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), 0 < 2 * c * p.1 + p.2 :=
    ((continuous_const.mul continuous_fst).add continuous_snd).continuousAt.eventually_const_lt hst0
  filter_upwards [h.eventually_plane (h1.and h2)] with y hy
  rw [h.mem_arcSector_iff]
  exact exists_congr fun s => exists_congr fun t => and_iff_left_of_imp fun e =>
    ⟨(hy s t e).1.le, (hy s t e).2.le⟩

end IsArc

end FurtherNotions.FoamSeams

/-
An annular neighbourhood of a loop on a surface, seen as a round ring of the plane.
-/
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.MarkedSurface.Bracelet.Diagram
import Canon.MarkedSurface.LoopBracelet

/-!
# An annular neighbourhood as a round ring

Let `c` identify an annular neighbourhood of a loop `L` on a surface `S` with the annulus
`Circle × [-1, 1]`.  In polar coordinates the open annulus is the open ring `1 < ‖z‖ < 3` of the
plane, so that curves in the neighbourhood can be studied as curves in the plane.

* `FurtherNotions.Bracelet.ring`: the open ring.
* `FurtherNotions.Bracelet.ringMap c`: the map of the ring into the surface.
* `FurtherNotions.Bracelet.exists_ringChart`: the map of the ring is the inverse of a chart of `S`
  defined on the open annular neighbourhood.
-/

open Set Topology MarkedSurface

namespace FurtherNotions.Bracelet

/-- The open ring `1 < ‖z‖ < 3` of the plane. -/
def ring : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < 3}

/-- The open ring is open. -/
theorem isOpen_ring : IsOpen ring :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The origin is not in the ring. -/
theorem ne_zero_of_mem_ring {z : ℂ} (hz : z ∈ ring) : z ≠ 0 := by
  rintro rfl
  have h : (1 : ℝ) < ‖(0 : ℂ)‖ := hz.1
  rw [norm_zero] at h
  linarith

variable {S : Type*}

/-- The map of the ring into the surface, for a map `c` of `Circle × ℝ`: the point `z` of the
ring goes to the image of the point with direction `z / ‖z‖` and height `‖z‖ - 2`. -/
noncomputable def ringMap (c : Circle × ℝ → S) (z : ℂ) : S := c (Jordan.dir z, ‖z‖ - 2)

/-- The point `(u, y)` of the annulus is the image of the point `(y + 2) u` of the ring. -/
theorem ringMap_mul (c : Circle × ℝ → S) {y : ℝ} (hy : -2 < y) (u : Circle) :
    ringMap c (((y + 2 : ℝ) : ℂ) * u) = c (u, y) := by
  have h : 0 < y + 2 := by linarith
  rw [ringMap, Jordan.dir_ofReal_mul h, Jordan.norm_ofReal_mul_circle h.le, add_sub_cancel_right]

/-- The image of the ring is the image of the open annulus. -/
theorem ringMap_image_ring (c : Circle × ℝ → S) :
    ringMap c '' ring = c '' univ ×ˢ Ioo (-1 : ℝ) 1 := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h1 : (1 : ℝ) < ‖z‖ := hz.1
    have h2 : ‖z‖ < 3 := hz.2
    exact ⟨_, ⟨mem_univ _, by constructor <;> linarith⟩, rfl⟩
  · rintro ⟨⟨u, y⟩, ⟨-, hy⟩, rfl⟩
    have h : 0 < y + 2 := by linarith [hy.1]
    refine ⟨_, ?_, ringMap_mul c (by linarith [hy.1]) u⟩
    change 1 < ‖((y + 2 : ℝ) : ℂ) * u‖ ∧ ‖((y + 2 : ℝ) : ℂ) * u‖ < 3
    rw [Jordan.norm_ofReal_mul_circle h.le]
    constructor <;> linarith [hy.1, hy.2]

/-- The image of the circle of radius `2` is the loop. -/
theorem ringMap_image_sphere (c : Circle × ℝ → S) :
    ringMap c '' Metric.sphere (0 : ℂ) 2 = c '' univ ×ˢ {0} := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h1 : ‖z‖ = 2 := mem_sphere_zero_iff_norm.1 hz
    exact ⟨_, ⟨mem_univ _, by simp [h1]⟩, rfl⟩
  · rintro ⟨⟨u, y⟩, ⟨-, hy⟩, rfl⟩
    obtain rfl : y = 0 := hy
    refine ⟨_, ?_, ringMap_mul c (by norm_num) u⟩
    rw [mem_sphere_zero_iff_norm, Jordan.norm_ofReal_mul_circle (by norm_num)]
    norm_num

variable [TopologicalSpace S]

/-- **The annular neighbourhood as a chart.** The map of the ring into the surface is the inverse
of a chart of the surface, defined on the open annular neighbourhood, with the ring as image. -/
theorem exists_ringChart {M L : Set S} {c : Circle × ℝ → S} (hc : IsAnnularNeighbourhood M L c) :
    ∃ e : OpenPartialHomeomorph S ℂ, e.source = c '' univ ×ˢ Ioo (-1 : ℝ) 1 ∧ e.target = ring ∧
      ∀ z ∈ ring, e.symm z = ringMap c z := by
  obtain ⟨hemb, ho, -, -⟩ := hc
  have hmem : ∀ z : ring,
      (Jordan.dir z, ‖(z : ℂ)‖ - 2) ∈ (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨z, hz⟩
    have h1 : (1 : ℝ) < ‖z‖ := hz.1
    have h2 : ‖z‖ < 3 := hz.2
    exact ⟨mem_univ _, by constructor <;> simp only <;> linarith⟩
  have hdir : Continuous fun z : ring => Jordan.dir (z : ℂ) :=
    Jordan.continuousOn_dir.comp_continuous continuous_subtype_val
      fun z => ne_zero_of_mem_ring z.2
  -- the polar coordinates embed the ring
  have hpol : IsEmbedding fun z : ring =>
      (⟨_, hmem z⟩ : ((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 : Set (Circle × ℝ))) := by
    have hcont : Continuous fun z : ring =>
        (⟨_, hmem z⟩ : ((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 : Set (Circle × ℝ))) := by
      refine Continuous.subtype_mk ?_ _
      exact hdir.prodMk ((continuous_norm.comp continuous_subtype_val).sub continuous_const)
    have hcomp : IsEmbedding
        ((fun q : ((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 : Set (Circle × ℝ)) =>
          (((q : Circle × ℝ).2 + 2 : ℝ) : ℂ) * ((q : Circle × ℝ).1 : ℂ)) ∘ fun z : ring =>
          (⟨_, hmem z⟩ : ((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 : Set (Circle × ℝ)))) := by
      have heq : ((fun q : ((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 : Set (Circle × ℝ)) =>
          (((q : Circle × ℝ).2 + 2 : ℝ) : ℂ) * ((q : Circle × ℝ).1 : ℂ)) ∘ fun z : ring =>
          (⟨_, hmem z⟩ : ((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 : Set (Circle × ℝ)))) =
          Subtype.val := by
        funext z
        change ((‖(z : ℂ)‖ - 2 + 2 : ℝ) : ℂ) * (Jordan.dir (z : ℂ) : ℂ) = z
        rw [sub_add_cancel, Jordan.norm_mul_dir (ne_zero_of_mem_ring z.2)]
      rw [heq]
      exact IsEmbedding.subtypeVal
    exact IsEmbedding.of_comp hcont (by fun_prop) hcomp
  have hrange : range (fun z : ring => ringMap c z) = c '' univ ×ˢ Ioo (-1 : ℝ) 1 := by
    rw [← ringMap_image_ring, image_eq_range]
  have hring : IsOpenEmbedding fun z : ring => ringMap c z :=
    ⟨hemb.comp hpol, by rw [hrange]; exact ho⟩
  let U : TopologicalSpace.Opens ℂ := ⟨ring, isOpen_ring⟩
  have hne : Nonempty U := ⟨⟨2, by change 1 < ‖(2 : ℂ)‖ ∧ ‖(2 : ℂ)‖ < 3; norm_num⟩⟩
  refine ⟨(IsOpenEmbedding.toOpenPartialHomeomorph (X := U) _ hring).symm.trans
    (U.openPartialHomeomorphSubtypeCoe hne), ?_, ?_, fun z hz => ?_⟩
  · simpa using hrange
  · simp [U]
  · have h1 : (U.openPartialHomeomorphSubtypeCoe hne).symm z = ⟨z, hz⟩ :=
      (U.openPartialHomeomorphSubtypeCoe hne).left_inv (x := ⟨z, hz⟩) (mem_univ _)
    change ringMap c ((U.openPartialHomeomorphSubtypeCoe hne).symm z) = _
    rw [h1]

end FurtherNotions.Bracelet

import Canon.Lemmas.HigherFusion.Ribbon.CurveClass

/-!
# The class of a framed curve depends on the orientation and the normal modulo tangents

The tangent field may be scaled by positive factors and the normal field changed by multiples of
the tangent field, without changing the class.

## Main results

* `HigherFusion.Ribbon.IsCurveClass.congr_mod`.
-/

open Set Function
open scoped RealInnerProductSpace

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

variable {S S' : Set EuclideanThree} {W H : ℝ} {v ν v' ν' : EuclideanThree → EuclideanThree}

/-- A point of a segment moved by multiples of `d` is a point of the segment plus a multiple. -/
theorem exists_segment_add_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {a η d u : V} {s : ℝ}
    (hu : u ∈ segment ℝ (a + s • d) η) : ∃ p ∈ segment ℝ a η, ∃ q : ℝ, u = p + q • d := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hu
  refine ⟨α • a + β • η, ⟨α, β, hα, hβ, hαβ, rfl⟩, α * s, ?_⟩
  rw [smul_add, smul_smul]
  abel

/-- A presentation presents the same curve with the fields changed modulo tangents. -/
theorem IsPresentation.congr_mod {m n : ℕ} {T : FramedTangleB m n}
    (h : IsPresentation T S W H v ν) (hv : IsTangentField S v)
    (hS : S ∩ height ⁻¹' Icc 0 H = S' ∩ height ⁻¹' Icc 0 H)
    (hc : ∀ x ∈ S, height x ∈ Icc 0 H → ∃ c : ℝ, 0 < c ∧ v' x = c • v x)
    (hs : ∀ x ∈ S, height x ∈ Icc 0 H → ∃ s : ℝ, ν' x = ν x + s • v x) :
    IsPresentation T S' W H v' ν' where
  width_eq := h.width_eq
  height_eq := h.height_eq
  carrier_eq := hS ▸ h.carrier_eq
  arc_forward i t ht := by
    obtain ⟨c, hc0, hc'⟩ := hc _ (h.arc_mem i ht).1 (h.arc_mem i ht).2
    rw [hc', real_inner_smul_right]
    exact mul_pos hc0 (h.arc_forward i t ht)
  circle_forward j t := by
    obtain ⟨c, hc0, hc'⟩ := hc _ (h.circle_mem j t).1 (h.circle_mem j t).2
    rw [hc', real_inner_smul_right]
    exact mul_pos hc0 (h.circle_forward j t)
  arc_frame i t ht u hu r e := by
    obtain ⟨k, hk, hk'⟩ := h.arc_velocity hv i ht
    obtain ⟨s, hs'⟩ := hs _ (h.arc_mem i ht).1 (h.arc_mem i ht).2
    rw [hs', map_add, map_smul] at hu
    obtain ⟨p, hp, q, rfl⟩ := exists_segment_add_smul hu
    refine h.arc_frame i t ht p hp (r - q / k) ?_
    rw [sub_smul, ← e, hk', smul_smul, div_mul_cancel₀ _ hk.ne', add_sub_cancel_right]
  circle_frame j t u hu r e := by
    obtain ⟨k, hk, hk'⟩ := h.circle_velocity hv j t
    obtain ⟨s, hs'⟩ := hs _ (h.circle_mem j t).1 (h.circle_mem j t).2
    rw [hs', map_add, map_smul] at hu
    obtain ⟨p, hp, q, rfl⟩ := exists_segment_add_smul hu
    refine h.circle_frame j t p hp (r - q / k) ?_
    rw [sub_smul, ← e, hk', smul_smul, div_mul_cancel₀ _ hk.ne', add_sub_cancel_right]

/-- **The class modulo tangents.**  Scaling the tangents positively and changing the normals by
multiples of the tangents keeps the class. -/
theorem IsCurveClass.congr_mod {a b : List Bool} {f : FramedHom a b}
    (hf : IsCurveClass S W H v ν f) (hv : IsTangentField S v)
    (hS : S ∩ height ⁻¹' Icc 0 H = S' ∩ height ⁻¹' Icc 0 H)
    (hc : ∀ x ∈ S, height x ∈ Icc 0 H → ∃ c : ℝ, 0 < c ∧ v' x = c • v x)
    (hs : ∀ x ∈ S, height x ∈ Icc 0 H → ∃ s : ℝ, ν' x = ν x + s • v x) :
    IsCurveClass S' W H v' ν' f := by
  obtain ⟨m, n, T, h, hT⟩ := hf
  exact ⟨m, n, T, h.congr_mod hv hS hc hs, hT⟩

end HigherFusion.Ribbon

/-
Points of the 3-sphere given by pairs of complex numbers.
-/
import Canon.Lemmas.FurtherProofs.SingularDetection.HopfMapSphere

/-!
# The 3-sphere in complex coordinates

A point of the 3-sphere is given by a pair of complex numbers, up to a positive factor.  In these
coordinates the link of two great circles and its arc are where one number is `0` and where both are
real and not negative.

## Main results

* `SingularDetection.exists_smul_of_unitPoint_eq`: the coordinates are determined up to a factor.
* `SingularDetection.unitPoint_mem_link_iff`, `SingularDetection.unitPoint_mem_curve_iff`: the link
  and the arc.
-/

open GaugeAnalysis.KnotClosure FarTopology.Excision Lasagna.SphereSquare FurtherProofs.InstantonKnot
open Metric
open SingularInstanton (greatDisk)
open scoped ComplexOrder

noncomputable section

namespace FurtherProofs.SingularDetection

variable {z w : ℂ × ℂ}

/-- The coordinates of a point given by a pair. -/
theorem complexCoords_unitPoint (hz : z ≠ 0) :
    complexCoords (unitPoint z) = ‖complexCoords.symm z‖⁻¹ • z := by
  rw [coe_unitPoint_eq hz, map_smul, complexCoords.apply_symm_apply]

/-- The factor is positive. -/
theorem inv_norm_pos (hz : z ≠ 0) : 0 < ‖complexCoords.symm z‖⁻¹ :=
  inv_pos.2 (norm_pos_iff.2 fun h => hz (complexCoords.symm.map_eq_zero_iff.1 h))

/-- Positive multiples of a pair give the same point. -/
theorem unitPoint_smul {r : ℝ} (hr : 0 < r) (z : ℂ × ℂ) : unitPoint (r • z) = unitPoint z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [smul_zero]
  · refine Subtype.ext ?_
    rw [coe_unitPoint_eq hz, coe_unitPoint_eq (smul_ne_zero hr.ne' hz), map_smul, norm_smul,
      Real.norm_of_nonneg hr.le, smul_smul, mul_inv, mul_assoc, mul_comm, mul_assoc,
      mul_inv_cancel₀ hr.ne', mul_one]

/-- A point is given by its coordinates. -/
theorem unitPoint_complexCoords (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    unitPoint (complexCoords x) = x := by
  refine Subtype.ext ?_
  rw [coe_unitPoint_eq fun h => ne_zero_of_mem_unit_sphere x (complexCoords.map_eq_zero_iff.1 h),
    complexCoords.symm_apply_apply, norm_eq_of_mem_sphere, inv_one, one_smul]

/-- The coordinates of a point are determined up to a positive factor. -/
theorem exists_smul_of_unitPoint_eq (hz : z ≠ 0) (hw : w ≠ 0) (h : unitPoint z = unitPoint w) :
    ∃ r : ℝ, 0 < r ∧ z = r • w := by
  have h1 := complexCoords_unitPoint hz
  rw [h, complexCoords_unitPoint hw] at h1
  refine ⟨‖complexCoords.symm z‖⁻¹⁻¹ * ‖complexCoords.symm w‖⁻¹,
    mul_pos (inv_pos.2 (inv_norm_pos hz)) (inv_norm_pos hw), ?_⟩
  rw [mul_smul, h1, inv_smul_smul₀ (inv_norm_pos hz).ne']

/-- The coordinates are determined if the first has norm one. -/
theorem unitPoint_fst_injective {a b : Circle} {w v : ℂ}
    (h : unitPoint ((a : ℂ), w) = unitPoint ((b : ℂ), v)) : a = b ∧ w = v := by
  obtain ⟨r, hr, h1⟩ := exists_smul_of_unitPoint_eq
    (fun h => Circle.coe_ne_zero a (congrArg Prod.fst h))
    (fun h => Circle.coe_ne_zero b (congrArg Prod.fst h)) h
  have h2 : ‖(a : ℂ)‖ = ‖r • (b : ℂ)‖ := congrArg (fun z : ℂ × ℂ => ‖z.1‖) h1
  rw [norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le] at h2
  rw [← h2, one_smul] at h1
  exact ⟨Circle.ext (congrArg Prod.fst h1), congrArg Prod.snd h1⟩

/-- The coordinates are determined if the second has norm one. -/
theorem unitPoint_snd_injective {p q : Circle} {z w : ℂ}
    (h : unitPoint (z, (p : ℂ)) = unitPoint (w, (q : ℂ))) : p = q ∧ z = w := by
  obtain ⟨r, hr, h1⟩ := exists_smul_of_unitPoint_eq
    (fun h => Circle.coe_ne_zero p (congrArg Prod.snd h))
    (fun h => Circle.coe_ne_zero q (congrArg Prod.snd h)) h
  have h2 : ‖(p : ℂ)‖ = ‖r • (q : ℂ)‖ := congrArg (fun z : ℂ × ℂ => ‖z.2‖) h1
  rw [norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le] at h2
  rw [← h2, one_smul] at h1
  exact ⟨Circle.ext (congrArg Prod.snd h1), congrArg Prod.fst h1⟩

/-- Coordinates with the larger one first and second give different points. -/
theorem unitPoint_fst_ne_snd {a p : Circle} {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    (unitPoint ((a : ℂ), w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠
      unitPoint (z, (p : ℂ)) := by
  intro h
  obtain ⟨r, hr, h1⟩ := exists_smul_of_unitPoint_eq
    (fun h => Circle.coe_ne_zero a (congrArg Prod.fst h))
    (fun h => Circle.coe_ne_zero p (congrArg Prod.snd h)) h
  have h2 : ‖(a : ℂ)‖ = ‖r • z‖ := congrArg (fun z : ℂ × ℂ => ‖z.1‖) h1
  have h3 : ‖w‖ = ‖r • (p : ℂ)‖ := congrArg (fun z : ℂ × ℂ => ‖z.2‖) h1
  rw [norm_smul, Circle.norm_coe, Real.norm_of_nonneg hr.le] at h2 h3
  nlinarith

/-- The direction of a number. -/
theorem coe_phase_eq_smul {c : ℂ} (hc : c ≠ 0) : (phase c : ℂ) = ‖c‖⁻¹ • c := by
  rw [coe_phase hc, div_eq_inv_mul, Complex.real_smul, Complex.ofReal_inv]

/-- Every point has coordinates of which one has norm one and the other is not larger. -/
theorem exists_unitPoint_eq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (∃ (a : Circle) (w : ℂ), ‖w‖ < 1 ∧ unitPoint ((a : ℂ), w) = x) ∨
      (∃ (p : Circle) (z : ℂ), ‖z‖ < 1 ∧ unitPoint (z, (p : ℂ)) = x) ∨
      ∃ a b : Circle, unitPoint ((a : ℂ), (b : ℂ)) = x := by
  have h0 := ne_zero_of_mem_unit_sphere x
  rw [← complexCoords.map_ne_zero_iff] at h0
  rw [← unitPoint_complexCoords x]
  generalize complexCoords (x : EuclideanSpace ℝ (Fin 4)) = z at h0
  have h1 {c : ℂ} (hc : 0 < ‖c‖) := coe_phase_eq_smul (norm_pos_iff.1 hc)
  have h2 {b c : ℂ} (h : ‖b‖ < ‖c‖) : ‖‖c‖⁻¹ • b‖ < 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_lt_one₀ ((norm_nonneg b).trans_lt h)]
    exact h
  rcases lt_trichotomy ‖z.2‖ ‖z.1‖ with h | h | h
  · have hz := (norm_nonneg _).trans_lt h
    exact Or.inl ⟨phase z.1, ‖z.1‖⁻¹ • z.2, h2 h, by
      rw [h1 hz]; exact unitPoint_smul (inv_pos.2 hz) z⟩
  · have hz : 0 < ‖z.1‖ := norm_pos_iff.2 fun hz =>
      h0 (Prod.ext hz (norm_eq_zero.1 (by simp [h, hz])))
    refine Or.inr (Or.inr ⟨phase z.1, phase z.2, ?_⟩)
    rw [h1 hz, h1 (h ▸ hz), h]
    exact unitPoint_smul (inv_pos.2 hz) z
  · have hz := (norm_nonneg _).trans_lt h
    exact Or.inr (Or.inl ⟨phase z.2, ‖z.2‖⁻¹ • z.1, h2 h, by
      rw [h1 hz]; exact unitPoint_smul (inv_pos.2 hz) z⟩)

/-- The link in these coordinates. -/
theorem unitPoint_mem_link_iff (hz : z ≠ 0) :
    (unitPoint z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      greatDisk.arcLink.toTwistedLink.link ↔ z.2 = 0 ∨ z.1 = 0 := by
  rw [mem_greatDisk_link_iff, complexCoords_unitPoint hz, Prod.smul_fst, Prod.smul_snd,
    smul_eq_zero_iff_right (inv_norm_pos hz).ne', smul_eq_zero_iff_right (inv_norm_pos hz).ne']

/-- The arc in these coordinates. -/
theorem unitPoint_mem_curve_iff (hz : z ≠ 0) :
    (unitPoint z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      greatDisk.arcLink.toTwistedLink.curve ↔ 0 ≤ z.2 ∧ 0 ≤ z.1 := by
  rw [mem_greatDisk_curve_iff, complexCoords_unitPoint hz, Prod.smul_fst, Prod.smul_snd,
    smul_nonneg_iff_nonneg_of_pos_left (inv_norm_pos hz),
    smul_nonneg_iff_nonneg_of_pos_left (inv_norm_pos hz)]

end FurtherProofs.SingularDetection

/-
Gauge transformations which carry a connection near to the same model.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NearlyParallel

/-!
# Two gauge transformations on a slice

On a closed manifold let two gauge transformations carry a connection near to the same connection,
which has no parallel functions.  Then they are close to each other up to the sign at each point.

## Main result

* `FurtherProofs.PropertyP.exists_norm_sub_le_or`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {ι : Type*} {f : ι → (y : N) → TangentSpace I y} {A X Y : ι → N → ℍ[ℝ]} {u v : N → ℍ[ℝ]}

/-- If `u` carries `A` near to `X` and `v` carries it near to `Y`, then their quotient carries `X`
near to `Y`. -/
theorem norm_defect_inv_mul_le {y : N} (hu : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) u y)
    (hu' : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun z => (u z)⁻¹) y) (hu1 : ‖u y‖ = 1)
    (hv : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) v y) (hv1 : ‖v y‖ = 1) (i : ι) :
    ‖defect f X Y (fun z => (u z)⁻¹ * v z) i y‖ ≤
      ‖gaugeTransform f u A i y - X i y‖ + ‖gaugeTransform f v A i y - Y i y‖ := by
  have hu0 : u y ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  have hv0 : v y ≠ 0 := norm_ne_zero_iff.1 (by rw [hv1]; exact one_ne_zero)
  set P := gaugeTransform f u A
  set Q := gaugeTransform f v A
  set w : N → ℍ[ℝ] := fun z => (u z)⁻¹ * v z
  have h1 : defect f P Q w i y = 0 := by
    rw [defect_mul (B := A) hu' hv, defect_gaugeTransform_inv hu hu0, defect_gaugeTransform hv0,
      zero_mul, mul_zero, add_zero]
  have h2 : defect f X Y w i y =
      defect f P Q w i y - (P i y - X i y) * w y + w y * (Q i y - Y i y) := by
    simp only [defect]
    noncomm_ring
  have h3 : ‖w y‖ = 1 := by simp [w, hu1, hv1]
  rw [h2, h1, zero_sub]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_neg, norm_mul _ (w y), norm_mul (w y), h3, mul_one, one_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [I.Boundaryless] [T2Space N] [CompactSpace N] [Fintype ι]
  [Nonempty ι] {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}

/-- **Two gauge transformations which carry a connection near to the same model** are close to each
other up to the sign. -/
theorem exists_norm_sub_le_or (hf : IsLocalFrameOn I E ∞ f univ) (ht : IsTwist f q)
    (hX : IsConnection I q X)
    (h0 : ∀ h : N → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ h → (∀ y, (h y).re = 0) → IsTwisted q h →
      (∀ i y, covDeriv f X h i y = 0) → h = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ι → N → ℍ[ℝ]), ∀ u ∈ gaugeGroup I q, ∀ v ∈ gaugeGroup I q, ∀ ε : ℝ,
      (∀ i y, ‖gaugeTransform f u A i y - X i y‖ ≤ ε) →
      (∀ i y, ‖gaugeTransform f v A i y - X i y‖ ≤ ε) →
      ∀ y, ‖u y - v y‖ ≤ C * ε ∨ ‖u y + v y‖ ≤ C * ε := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sub_one_le hf ht hX h0
  refine ⟨C * 2, by positivity, fun A u hu v hv ε huA hvA y => ?_⟩
  have hu' := inv_mem_gaugeGroup hu
  have h1 := hC _ ((gaugeGroup I q).mul_mem hu' hv) (2 * ε) (fun i y =>
    (norm_defect_inv_mul_le (A := A) (hu.1.mdifferentiableAt (by simp))
      (hu'.1.mdifferentiableAt (by simp)) (hu.2.1 y) (hv.1.mdifferentiableAt (by simp))
      (hv.2.1 y) i).trans ((add_le_add (huA i y) (hvA i y)).trans_eq (two_mul ε).symm)) y
  have h2 : u y * (u y)⁻¹ = 1 := mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hu y)
  have h3 : ∀ a : ℍ[ℝ], ‖u y * a‖ = ‖a‖ := fun a => by rw [norm_mul, hu.2.1, one_mul]
  rw [mul_assoc]
  refine h1.imp (fun h => ?_) fun h => ?_
  · rw [← h3, mul_sub, Pi.mul_apply, ← mul_assoc, h2, one_mul, mul_one, norm_sub_rev] at h
    exact h
  · rw [← h3, mul_add, Pi.mul_apply, ← mul_assoc, h2, one_mul, mul_one, add_comm] at h
    exact h

end FurtherProofs.PropertyP

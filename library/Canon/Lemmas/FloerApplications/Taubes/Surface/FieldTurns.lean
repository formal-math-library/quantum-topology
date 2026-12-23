/-
The turns of vector fields at the punctures of a surface.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerTurns
import Canon.Lemmas.FloerApplications.Taubes.Surface.Coordinates

/-!
# The turns of vector fields at the punctures

The numbers of turns of a nowhere zero vector field at the punctures of a surface, taken with the
signs of the ends, have the same sum for all such fields: minus the Euler number of the punctured
surface.

## Main results

* `FarFloer.Taubes.IsSurfaceField.sum_eq`
-/

universe u

open BorderedFloer.Strips.Adjunction Complex EmbeddedContact Filter Set
open FurtherProofs.ContactClass.Stein
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l l' : v.Domain → ℤ}
  {X X' : v.Domain → ℂ}

/-- The quotient of two vector fields is that of their coordinates in a chart. -/
theorem div_eq_fieldInChart [IsManifold 𝓘(ℂ) ω v.Domain] {z₀ z : v.Domain}
    (hz : z ∈ (chartAt ℂ z₀).source) : X' z / X z =
      fieldInChart v X' z₀ (chartAt ℂ z₀ z) / fieldInChart v X z₀ (chartAt ℂ z₀ z) := by
  have hφ : (chartAt ℂ z₀).MDifferentiable 𝓘(ℂ) 𝓘(ℂ) := mdifferentiable_chart z₀
  let D : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ z₀) z
  have h1 (X : v.Domain → ℂ) : fieldInChart v X z₀ (chartAt ℂ z₀ z) = D 1 * X z := by
    have h2 : fieldInChart v X z₀ (chartAt ℂ z₀ z) = D (X z) := by
      unfold fieldInChart
      rw [(chartAt ℂ z₀).left_inv hz,
        (hasMFDerivAt_restrictScalars (hφ.mdifferentiableAt hz).hasMFDerivAt).mfderiv]
      rfl
    rw [h2, ← mul_one (X z), ← smul_eq_mul, map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  have h2 : D 1 ≠ 0 := fun h =>
    one_ne_zero (α := ℂ) (hφ.mfderiv_injective hz (h.trans (map_zero D).symm))
  rw [h1, h1, mul_div_mul_left _ _ h2]

/-- The number of turns as an order. -/
theorem hasOrder_endTurn {p : v.Domain} (s : ℤˣ) (k : ℤ) :
    HasOrder (fun ζ => endTurn v p s k ((chartAt ℂ p).symm ζ)) (chartAt ℂ p p) (-(s * k)) := by
  obtain ⟨R, hR⟩ := exists_forall_exp (a := chartAt ℂ p p) (P := fun ζ => ζ ∈ (chartAt ℂ p).target)
    (nhdsWithin_le_nhds ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)))
  have hs : ((s : ℤ) : ℂ) * (s : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine ⟨R, fun w => -((s * k : ℤ) * w.im * I), by fun_prop, fun w hw => ⟨?_, ?_⟩⟩
  · have h1 : -(2 * Real.pi * (s : ℤ) * (-((s : ℤ) / (2 * Real.pi) : ℝ) * w)) = w := by
      push_cast
      field_simp
      linear_combination w * hs
    have h2 : endMap v p s (-((s : ℤ) / (2 * Real.pi) : ℝ) * w) =
        (chartAt ℂ p).symm (chartAt ℂ p p + exp w) := by rw [endMap_eq, h1]
    change endTurn v p s k ((chartAt ℂ p).symm (chartAt ℂ p p + exp w)) = _
    rw [← h2, endTurn_endMap k (by rw [h1]; exact hR w hw), ← ofReal_neg, im_ofReal_mul]
    congr 1
    push_cast
    field_simp
  · simp
    ring

/-- The turns of a vector field at the punctures, with the signs of the ends, have the same sum for
all vector fields without zeros. -/
theorem IsSurfaceField.sum_eq [CompactSpace v.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X) (hX' : IsSurfaceField v σ l' X') :
    ∑ p ∈ v.punctures, (σ p : ℤ) * l p = ∑ p ∈ v.punctures, (σ p : ℤ) * l' p := by
  have : RiemannSurface v.Domain := {}
  have h := sum_order_eq_zero (P := v.punctures) (F := fun z => X' z / X z)
    (m := fun p => -(σ p * (l' p - l p))) (fun z hz => ContinuousAt.continuousWithinAt ?_)
    (fun z hz => div_ne_zero (hX'.ne_zero z hz) (hX.ne_zero z hz)) fun p hp => ?_
  · simp_rw [mul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib] at h
    linarith
  · have h1 : (chartAt ℂ z).target ∩ (chartAt ℂ z).symm ⁻¹' v.interior ∈ 𝓝 (chartAt ℂ z z) :=
      ((chartAt ℂ z).symm.isOpen_inter_preimage isOpen_punctured).mem_nhds
        ⟨mem_chart_target ℂ z, by simpa [Parametrisation.interior] using hz⟩
    have h2 := ((hX'.contDiffOn z).continuousOn.continuousAt h1).div
      ((hX.contDiffOn z).continuousOn.continuousAt h1) ?_
    · refine (ContinuousAt.comp (f := chartAt ℂ z) h2
        ((chartAt ℂ z).continuousAt (mem_chart_source ℂ z))).congr ?_
      filter_upwards [(chartAt ℂ z).open_source.mem_nhds (mem_chart_source ℂ z)] with w hw
      exact (div_eq_fieldInChart hw).symm
    · intro h3
      have h4 := div_eq_fieldInChart (X := X) (X' := X) (mem_chart_source ℂ z)
      rw [h3, div_zero, div_self (hX.ne_zero z hz)] at h4
      exact one_ne_zero h4
  · refine (hasOrder_endTurn (v := v) (p := p) (σ p) (l' p - l p)).congr ?_
    have h1 := eventually_nhdsWithin_iff.1 ((hX.eventually_eq p hp).and (hX'.eventually_eq p hp))
    have h2 : ∀ᶠ ζ in 𝓝 (chartAt ℂ p p), ζ ∈ (chartAt ℂ p).target ∧
        ((chartAt ℂ p).symm ζ ≠ p → _) :=
      ((chartAt ℂ p).open_target.eventually_mem (mem_chart_target ℂ p)).and
        (((chartAt ℂ p).tendsto_symm (mem_chart_source ℂ p)).eventually h1)
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with ζ hζ hζp
    have h3 : (chartAt ℂ p).symm ζ ≠ p := fun h => hζp (by
      rw [mem_singleton_iff, ← (chartAt ℂ p).right_inv hζ.1, h])
    obtain ⟨h4, h5⟩ := hζ.2 h3
    have h6 (X : v.Domain → ℂ) : endCoordinateDeriv v p (σ p) ((chartAt ℂ p).symm ζ)
        (X ((chartAt ℂ p).symm ζ)) = -(((σ p : ℤ) : ℂ) / (2 * Real.pi)) *
          (ζ - chartAt ℂ p p)⁻¹ * fieldInChart v X p ζ := by
      rw [endCoordinateDeriv, (chartAt ℂ p).right_inv hζ.1]
      rfl
    rw [h6] at h4 h5
    have h7 : -(((σ p : ℤ) : ℂ) / (2 * Real.pi)) * (ζ - chartAt ℂ p p)⁻¹ ≠ 0 := fun h => by
      rw [h, zero_mul] at h4
      exact exp_ne_zero _ h4.symm
    rw [div_eq_fieldInChart ((chartAt ℂ p).map_target hζ.1), (chartAt ℂ p).right_inv hζ.1,
      ← mul_div_mul_left _ _ h7, h4, h5, endTurn, endTurn, endTurn, ← exp_sub]
    congr 1
    push_cast
    ring

end FarFloer.Taubes

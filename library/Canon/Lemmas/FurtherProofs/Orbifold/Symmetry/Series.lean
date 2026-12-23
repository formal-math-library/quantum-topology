/-
Series of slice terms over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.PerturbationSeries
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.LimitTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Basic

/-!
# Series of slice terms over orbifolds

Series of slice terms with bounded majorants are perturbations on the slices: they vary in `L²` at
most as much as the connection, they are equivariant, and they commute with the automorphisms which
commute with their terms.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.eLpNorm_tsum_toFun_sub_le`: the bound.
* `FurtherProofs.Orbifold.SliceTerm.tsum_toFun_gaugeTransform`: equivariance.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.keeps_tsum`: automorphisms.
-/

open scoped Manifold Quaternion ENNReal NNReal
open MeasureTheory
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold

/-- Isomorphisms of the values commute with series of one-forms. -/
private theorem formMap_tsum (e : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]) (f : ℕ → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    formMap 1 (e : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (∑' m, f m) =
      ∑' m, formMap 1 (e : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (f m) :=
  (ContinuousLinearEquiv.equivOfInverse (formMap 1 (e : ℍ[ℝ] →L[ℝ] ℍ[ℝ]))
    (formMap 1 (e.symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]))
    (fun a => PiLp.ext fun i => by simp [InstantonKnot.formMap_apply, Matrix.one_apply])
    fun a => PiLp.ext fun i => by simp [InstantonKnot.formMap_apply, Matrix.one_apply]).map_tsum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} (S : ℕ → SliceTerm F) {c : ℕ → ℝ}
  {A B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **Series of slice terms** vary in `L²` at most as much as the connection. -/
theorem SliceTerm.eLpNorm_tsum_toFun_sub_le
    (hc : Summable fun m => ‖c m‖₊ * (S m).majorant.bound) (hA : F.IsConnection A)
    (hB : F.IsConnection B) :
    eLpNorm ((fun x => ∑' m, c m • (S m).toFun A x) - fun x => ∑' m, c m • (S m).toFun B x) 2
      T.volume ≤ (∑' m, ‖c m‖₊ * (S m).majorant.bound : ℝ≥0) * eLpNorm (A - B) 2 T.volume := by
  set q : ℕ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := fun m => (S m).toFun A - (S m).toFun B
  have hq (m : ℕ) : F.IsConnection (q m) := ((S m).isConnection hA).sub ((S m).isConnection hB)
  have h1 (x : N) : ‖(∑' m, c m • (S m).toFun A x) - ∑' m, c m • (S m).toFun B x‖ₑ ≤
      ∑' m, ‖(c m • q m) x‖ₑ := by
    by_cases h : ∑' m, ‖(c m • q m) x‖ₑ = ⊤
    · exact h ▸ le_top
    have h2 : Summable fun m => c m • (S m).toFun A x - c m • (S m).toFun B x := by
      refine (ENNReal.tsum_coe_ne_top_iff_summable.1 h).of_nnnorm.congr fun m => ?_
      simp [q, smul_sub]
    by_cases h3 : Summable fun m => c m • (S m).toFun A x
    · rw [← h3.tsum_sub (by simpa using h3.sub h2)]
      refine enorm_tsum_le_tsum_enorm.trans_eq ?_
      simp [q, smul_sub]
    · have h4 : ¬ Summable fun m => c m • (S m).toFun B x := fun h => h3 (by simpa using h2.add h)
      rw [tsum_eq_zero_of_not_summable h3, tsum_eq_zero_of_not_summable h4, sub_zero, enorm_zero]
      exact zero_le
  have h2 (m : ℕ) : Measurable fun x => ‖(c m • q m) x‖ₑ := by
    have h := ((hq m).1.const_smul (c m)).continuous_norm.measurable.ennreal_ofReal
    simp only [ofReal_norm] at h
    exact h
  refine (eLpNorm_mono_enorm h1).trans ((PropertyP.eLpNorm_tsum_le h2 one_le_two).trans ?_)
  rw [ENNReal.coe_tsum hc, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun m => ?_
  rw [eLpNorm_enorm, eLpNorm_const_smul, ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul' le_rfl ((S m).eLpNorm_toFun_sub_le hA hB)

/-- **Series of slice terms** at a gauge transform. -/
theorem SliceTerm.tsum_toFun_gaugeTransform [I.Boundaryless] {u : N → ℍ[ℝ]} (hA : F.IsConnection A)
    (hu : u ∈ F.gaugeGroup) (x : N) (i : Fin 3) :
    (∑' m, c m • (S m).toFun (F.gaugeTransform u A) x) i =
      (u x)⁻¹ * (∑' m, c m • (S m).toFun A x) i * u x := by
  have h0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hu x
  let e : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ] := .equivOfInverse
    (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (u x)⁻¹ (u x))
    (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (u x) (u x)⁻¹)
    (fun p => by simp [mul_assoc, h0]) fun p => by simp [mul_assoc, h0]
  have h1 (m : ℕ) : c m • (S m).toFun (F.gaugeTransform u A) x =
      formMap 1 (e : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (c m • (S m).toFun A x) := by
    rw [map_smul]
    refine congrArg _ (PiLp.ext fun i => ?_)
    rw [(S m).toFun_gaugeTransform hA hu]
    simp [InstantonKnot.formMap_apply, Matrix.one_apply, e]
  simp only [h1]
  rw [← formMap_tsum]
  simp [InstantonKnot.formMap_apply, Matrix.one_apply, e]

/-- **Series of slice terms** which commute with an automorphism. -/
theorem QuaternionBundle.IsTurn.keeps_tsum {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : F.IsTurn F U b)
    (hS : ∀ m, c m = 0 ∨ h.Keeps (S m).toFun) :
    h.Keeps fun a x => ∑' m, c m • (S m).toFun a x := fun a ha x => by
  have h1 (m : ℕ) : c m • (S m).toFun (h.carry a) x =
      formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (c m • (S m).toFun a x) := by
    rcases hS m with h0 | h0
    · rw [h0, zero_smul, zero_smul, map_zero]
    · rw [h0 a ha x, map_smul]
  simp only [h1]
  exact (formMap_tsum (U x).symm.toContinuousLinearEquiv _).symm

end FurtherProofs.Orbifold

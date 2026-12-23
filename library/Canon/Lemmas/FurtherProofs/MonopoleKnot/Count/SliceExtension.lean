/-
Operators on the pairs on a slice which extend to square integrable pairs.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceFunction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.SmoothingTranspose
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.SquareIntegrable

/-!
# Operators on square integrable pairs

Smoothing operators on the one-form of a pair and Hermitian products with its spinor extend to
bounded operators on the square integrable pairs.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_clm_form`: the one-form.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_clm_spinor`: the spinor.
-/

open scoped Manifold ContDiff ENNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

private instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Smoothing operators** applied to half the one-form of a pair extend. -/
theorem exists_clm_form {A : (D.Slice → Fin 3 → ℝ) → D.Slice → ℝ} (hA : IsSmoothing D.frame A) :
    ∃ T : Lp SlicePair 2 D.metric.volume →L[ℝ] Lp ℝ 4 D.metric.volume,
      ∀ x : MonopoleFloer.Field D.Slice, IsSmoothField x → ∀ w : Lp SlicePair 2 D.metric.volume,
        w =ᵐ[D.metric.volume] D.toSection (0, x) →
          T w =ᵐ[D.metric.volume] A fun y i => x.1 y i / 2 := by
  let L := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ
  obtain ⟨T, hT⟩ := (hA.comp_clm L.toContinuousLinearMap).exists_clm D.isLocalFrameOn
  let P : SlicePair →L[ℝ] PiLp 2 fun _ : Fin 3 => ℝ := sndL 2 ℝ _ _ ∘L fstL 2 ℝ _ _
  refine ⟨T ∘L P.compLpL 2 _, fun x hx w hw => ?_⟩
  refine hT (fun y => L.symm fun i => x.1 y i / 2) (L.symm.contDiff.contMDiff.comp ?_) _ ?_
  · exact contMDiff_pi_space.2 fun i => (contMDiff_pi_space.1 hx.1 i).div_const 2
  · filter_upwards [P.coeFn_compLpL w, hw] with y h1 h2
    exact h1.trans (congrArg P h2)

/-- **The Hermitian product** of the spinor of a pair with a smooth spinor extends. -/
theorem exists_clm_spinor {U : D.Slice → ℍ[ℝ]} (hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ U) :
    ∃ q : Lp SlicePair 2 D.metric.volume →L[ℝ] Lp ℂ 2 D.metric.volume,
      ∀ (x : MonopoleFloer.Field D.Slice) (w : Lp SlicePair 2 D.metric.volume),
        w =ᵐ[D.metric.volume] D.toSection (0, x) → q w =ᵐ[D.metric.volume] fun y =>
          SeibergWitten.spinorInner (SeibergWitten.direction D.isLocalFrameOn D.field y) (x.2 y)
            (U y) := by
  have hs {V : D.Slice → ℍ[ℝ]} (hV : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ V) :
      MemLp (D.toSection (0, (0, V))) ∞ D.metric.volume :=
    (D.isSmooth_toSection ⟨contMDiff_const, contMDiff_const, hV⟩).memLp _ (.of_compactSpace _)
  have hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => SeibergWitten.spinorSMul
      (SeibergWitten.direction D.isLocalFrameOn D.field y) Complex.I (U y) :=
    contMDiff_spinorSMul (SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field
      D.contMDiff_field D.field_ne_zero) contMDiff_const hU
  let m := (innerSL ℝ (E := SlicePair)).holderL D.metric.volume ∞ 2 2
  have hm {V : D.Slice → ℍ[ℝ]} (hV : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ V)
      (x : MonopoleFloer.Field D.Slice) (w : Lp SlicePair 2 D.metric.volume)
      (hw : w =ᵐ[D.metric.volume] D.toSection (0, x)) :
      m (hs hV).toLp w =ᵐ[D.metric.volume] fun y => ⟪x.2 y, V y⟫ := by
    filter_upwards [(innerSL ℝ (E := SlicePair)).coeFn_holder (r := 2) (hs hV).toLp w, hw,
      (hs hV).coeFn_toLp] with y h1 h2 h3
    refine h1.trans ?_
    rw [h2, h3]
    obtain ⟨r, -, hr⟩ := exists_toSpinor_eq D.isLocalFrameOn D.contMDiff_field D.field_ne_zero y
    have h4 : ⟪V y * r, x.2 y * r⟫ = ⟪x.2 y, V y⟫ := by
      rw [real_inner_comm, Quaternion.inner_def, star_mul, mul_assoc, ← mul_assoc (r : ℍ[ℝ]),
        Unitary.mul_star_self_of_mem r.2, one_mul, ← Quaternion.inner_def]
    change ⟪D.toSection (0, (0, V)) y, D.toSection (0, x) y⟫ = _
    simp [toSection, hr, WithLp.prod_inner_apply, PiLp.inner_apply, h4]
  let i := Complex.ofRealCLM.compLpL 2 D.metric.volume
  refine ⟨i ∘L m (hs hU).toLp + Complex.I • i ∘L m (hs hI).toLp, fun x w hw => ?_⟩
  filter_upwards [Lp.coeFn_add (i (m (hs hU).toLp w)) (Complex.I • i (m (hs hI).toLp w)),
    Lp.coeFn_smul Complex.I (i (m (hs hI).toLp w)),
    Complex.ofRealCLM.coeFn_compLpL (m (hs hU).toLp w),
    Complex.ofRealCLM.coeFn_compLpL (m (hs hI).toLp w), hm hU x w hw, hm hI x w hw] with
    y h1 h2 h3 h4 h5 h6
  refine h1.trans ?_
  rw [Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, h6, Quaternion.inner_def, Quaternion.inner_def]
  exact Complex.ext (by simp [SeibergWitten.spinorInner]) (by simp [SeibergWitten.spinorInner])

end FurtherProofs.MonopoleKnot.SliceDatum

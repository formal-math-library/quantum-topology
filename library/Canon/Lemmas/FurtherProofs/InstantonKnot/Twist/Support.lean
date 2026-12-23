/-
Perturbations vanish where their loops do not pass.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceTerm

/-!
# Perturbations off their loops

The estimates of the gradient of a perturbation use averages along loops.  Inside a set which the
loops avoid the gradient vanishes: there it commutes with all quaternions, and it is imaginary.
Connections which differ only there have the same gradient.

## Main results

* `FurtherProofs.InstantonKnot.SliceField.toFun_eq_zero_of_dependsOn`
* `FurtherProofs.InstantonKnot.SliceField.toFun_congr_of_dependsOn`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **A perturbation vanishes** inside a set which its loops avoid. -/
theorem SliceField.toFun_eq_zero_of_dependsOn (P : SliceField F) {K : Set N}
    (hK : DependsOn P.majorant.toFun Kᶜ) (hA : F.IsConnection A) {x : N} (hx : x ∈ interior K) :
    P.toFun A x = 0 := by
  set k := T.index x
  have hk := T.mem_source_index x
  obtain ⟨β, -, hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (inter_mem (mem_interior_iff_mem_nhds.1 hx) ((T.isOpen_source k).mem_nhds hk))
  have h (p : ℍ[ℝ]) (i : Fin 3) : p * P.toFun A x i = P.toFun A x i * p := by
    let f (y : N) : ℍ[ℝ] := β y • (F.turn k y).symm (F.turn k x p)
    have hfx : f x = p := by simp [f]
    have hf0 {y : N} (hy : y ∉ tsupport β) : f =ᶠ[𝓝 y] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      simp only [f, hz, Pi.zero_apply, zero_smul]
    have hf : F.IsSmooth f := MetricBundle.isSmooth_iff.2 fun y => by
      by_cases hy : y ∈ tsupport β
      · exact (MetricBundle.isSmoothAt_iff (hβ hy).2).2 (((β.contMDiff y).smul
          (contMDiffAt_const (c := F.turn k x p))).congr_of_eventuallyEq
            (.of_forall fun z => by simp [MetricBundle.read, f]))
      · exact (MetricBundle.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq (hf0 hy)
    have h1 := P.enorm_mul_sub_le x hA hA hf
    have h2 : P.majorant.toFun (fun y => ‖WithLp.toLp 2 fun i : Fin 3 =>
        F.deriv i f y + A y i * f y - f y * A y i‖ₑ) = P.majorant.toFun fun _ => 0 := by
      refine hK fun y hy => ?_
      have h3 := hf0 (mt (fun h => (hβ h).1) hy)
      have h4 (i : Fin 3) : F.deriv i f y = 0 := MetricBundle.deriv_eq_zero_of_notMem_tsupport i
        (notMem_tsupport_iff_eventuallyEq.2 h3)
      simp only [h4, h3.self_of_nhds, Pi.zero_apply, mul_zero, zero_mul, add_zero, sub_zero]
      exact enorm_zero
    have h3 : P.majorant.toFun (fun _ => 0) x = 0 := by
      simpa using congrFun (P.majorant.smul 0 (f := fun _ => 0) measurable_const) x
    rw [h2, h3, nonpos_iff_eq_zero, enorm_eq_zero] at h1
    have h4 := sub_eq_zero.1 (congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) h1)
    rwa [hfx] at h4
  ext i : 1
  have h1 (p : ℍ[ℝ]) := congrArg QuaternionAlgebra.imI (h p i)
  have h2 (p : ℍ[ℝ]) := congrArg QuaternionAlgebra.imJ (h p i)
  simp only [Quaternion.imI_mul, Quaternion.imJ_mul] at h1 h2
  have h3 := h1 ⟨0, 0, 1, 0⟩
  have h4 := h1 ⟨0, 0, 0, 1⟩
  have h5 := h2 ⟨0, 0, 0, 1⟩
  dsimp only at h3 h4 h5
  refine Quaternion.ext _ _ (((P.isConnectionPath hA.path).isConnection 0).2 x i) ?_ ?_ ?_ <;>
    simp only [PiLp.zero_apply, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero] <;>
    linarith

omit [T2Space N] in
/-- **Connections which differ only off the loops** of a perturbation. -/
theorem SliceField.toFun_congr_of_dependsOn (P : SliceField F) {V : Set N}
    (hV : DependsOn P.majorant.toFun V) {B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.IsConnection A) (hB : F.IsConnection B) (h : ∀ x ∈ V, A x = B x) :
    P.toFun A = P.toFun B := by
  funext x
  have h1 := P.enorm_mul_sub_le x hA hB F.isSmooth_one
  have h2 : P.majorant.toFun (fun y => ‖WithLp.toLp 2 fun i : Fin 3 =>
      F.deriv i (fun _ => 1) y + A y i * 1 - 1 * B y i‖ₑ) = P.majorant.toFun fun _ => 0 := by
    refine hV fun y hy => ?_
    simp only [F.deriv_one, h y hy, mul_one, one_mul, zero_add, sub_self]
    exact enorm_zero
  have h3 : P.majorant.toFun (fun _ => 0) x = 0 := by
    simpa using congrFun (P.majorant.smul 0 (f := fun _ => 0) measurable_const) x
  rw [h2, h3, nonpos_iff_eq_zero, enorm_eq_zero] at h1
  ext i : 1
  have h4 := sub_eq_zero.1 (congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) h1)
  rw [one_mul, mul_one] at h4
  exact h4.symm

end FurtherProofs.InstantonKnot

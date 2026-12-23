/-
The frames of a crossed section in charts.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.StaticRep
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedSection

/-!
# Crossed sections in charts

In charts of the submanifold and of the manifold, the frame of a crossed section is a smooth family
of linear maps.

## Main results

* `SeidelSmith.IsCrossedSection.contDiffOn_crossedChartFrame`: the frame is smooth in charts.
* `SeidelSmith.IsCrossedSection.chartDeriv_comp_crossedFrame`: the frame in charts.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d n m : ℕ} (e : FibreSplitting d n m) {Z X : Type*} [TopologicalSpace Z]
  [ChartedSpace (Fin d → ℂ) Z] [TopologicalSpace X] [ChartedSpace (Fin m → ℂ) X]

/-- A map read in the charts at `x` and `w`. -/
def crossedChart (j : Z → X) (x : Z) (w : X) : (Fin d → ℂ) → Fin m → ℂ :=
  extChartAt 𝓘(ℝ, Fin m → ℂ) w ∘ j ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm

/-- The coordinates, in the chart at `x`, of the points that `j` sends into the chart at `w`. -/
def crossedDomain (j : Z → X) (x : Z) (w : X) : Set (Fin d → ℂ) :=
  (extChartAt 𝓘(ℝ, Fin d → ℂ) x).target ∩
    (j ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm) ⁻¹' (extChartAt 𝓘(ℝ, Fin m → ℂ) w).source

/-- The frame of a crossed section read in the charts at `x` and `w`. -/
def crossedChartFrame (j : Z → X) (N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)) (x : Z) (w : X)
    (y : Fin d → ℂ) : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
  let z := (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm y
  (fderiv ℝ (crossedChart j x w) y).comp e.fst + ((chartDeriv w (j z)).comp (N z)).comp e.snd

/-- The frame on the first block is the differential of `j`. -/
theorem crossedFrame_inl (j : Z → X)
    (N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)) (z : Z) (v : Fin d → ℂ) :
    crossedFrame e j N z (e.inl v) =
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) j z : (Fin d → ℂ) →L[ℝ] (Fin m → ℂ)) v := by
  let D : (Fin d → ℂ) →L[ℝ] (Fin m → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) j z
  show D (e.fst (e.inl v)) + N z (e.snd (e.inl v)) = D v
  rw [e.fst_inl, e.snd_inl, map_zero, add_zero]

/-- The frame on the second block is the normal frame. -/
theorem crossedFrame_inr (j : Z → X) (N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)) (z : Z)
    (w : Fin n → ℂ) : crossedFrame e j N z (e.inr w) = N z w := by
  let D : (Fin d → ℂ) →L[ℝ] (Fin m → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) j z
  show D (e.fst (e.inr w)) + N z (e.snd (e.inr w)) = N z w
  rw [e.fst_inr, e.snd_inr, map_zero, zero_add]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {e} {c : Fin n → ℝ}
  {j : C(Z, X)} {N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] in
/-- The domain of a map between charts is open. -/
theorem isOpen_crossedDomain (j : C(Z, X)) (x : Z) (w : X) :
    IsOpen (crossedDomain (d := d) (m := m) j x w) :=
  (j.continuous.comp_continuousOn (continuousOn_extChartAt_symm x)).isOpen_inter_preimage
    (isOpen_extChartAt_target x) (isOpen_extChartAt_source w)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] in
/-- The coordinates of a point lie in the domain. -/
theorem mem_crossedDomain {j : Z → X} {x z : Z} {w : X}
    (hz : z ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source)
    (hw : j z ∈ (extChartAt 𝓘(ℝ, Fin m → ℂ) w).source) :
    extChartAt 𝓘(ℝ, Fin d → ℂ) x z ∈ crossedDomain (d := d) (m := m) j x w :=
  ⟨(extChartAt 𝓘(ℝ, Fin d → ℂ) x).map_source hz, by
    rwa [mem_preimage, Function.comp_apply, (extChartAt 𝓘(ℝ, Fin d → ℂ) x).left_inv hz]⟩

namespace IsCrossedSection

variable (h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ)
include h

/-- The map is smooth in charts. -/
theorem contDiffOn_crossedChart (x : Z) (w : X) :
    ContDiffOn ℝ ∞ (crossedChart (d := d) (m := m) j x w) (crossedDomain (m := m) j x w) :=
  contMDiffOn_iff_contDiffOn.1 <| contMDiffOn_extChartAt.comp
    (h.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt_symm x).mono inter_subset_left))
    fun _ hy => by
      have := hy.2
      rwa [mem_preimage, extChartAt_source] at this

/-- The frame is smooth in charts. -/
theorem contDiffOn_crossedChartFrame (x : Z) (w : X) :
    ContDiffOn ℝ ∞ (crossedChartFrame e j N x w) (crossedDomain (m := m) j x w) := by
  have hO := isOpen_crossedDomain (d := d) (m := m) j x w
  refine (((h.contDiffOn_crossedChart x w).fderiv_of_isOpen hO le_rfl).clm_comp
    contDiffOn_const).add (ContDiffOn.clm_comp ?_ contDiffOn_const)
  refine contDiffOn_clm_apply.2 fun v y hy => ?_
  have h1 : ContMDiffWithinAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ).tangent ∞
      (fun y => (⟨j ((extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm y),
        N ((extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm y) v⟩ : TangentBundle 𝓘(ℝ, Fin m → ℂ) X))
      (crossedDomain (m := m) j x w) y :=
    h.contMDiff_normal.contMDiffAt.comp_contMDiffWithinAt y
      ((((contMDiffOn_extChartAt_symm x).mono inter_subset_left) y hy).prodMk
        contMDiffWithinAt_const)
  have h2 := ((trivializationAt (Fin m → ℂ) (TangentSpace 𝓘(ℝ, Fin m → ℂ))
    w).contMDiffWithinAt_iff (IM := 𝓘(ℝ, Fin d → ℂ)) (IB := 𝓘(ℝ, Fin m → ℂ)) (by
      rw [Bundle.Trivialization.mem_source, TangentBundle.trivializationAt_baseSet]
      have := hy.2
      rwa [mem_preimage, extChartAt_source] at this)).1 h1
  refine (contMDiffWithinAt_iff_contDiffWithinAt.1 h2.2).congr (fun y' hy' => ?_) ?_
  · exact (trivializationAt_snd_eq hy'.2 _).symm
  · exact (trivializationAt_snd_eq hy.2 _).symm

/-- The derivative of the map in charts. -/
theorem fderiv_crossedChart {x z : Z} {w : X}
    (hz : z ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source)
    (hw : j z ∈ (extChartAt 𝓘(ℝ, Fin m → ℂ) w).source) (v : Fin d → ℂ) :
    fderiv ℝ (crossedChart j x w) (extChartAt 𝓘(ℝ, Fin d → ℂ) x z) (chartDeriv x z v) =
      chartDeriv w (j z) (crossedFrame e j N z (e.inl v)) := by
  set ex := extChartAt 𝓘(ℝ, Fin d → ℂ) x with hex
  set ew := extChartAt 𝓘(ℝ, Fin m → ℂ) w with hew
  have hxd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ex z :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)])
  have hwd : MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) ew (j z) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source 𝓘(ℝ, Fin m → ℂ)])
  have hjd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) j z :=
    (h.contMDiff z).mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ)
      (crossedChart (d := d) (m := m) j x w) (ex z) :=
    (((h.contDiffOn_crossedChart x w).contDiffAt ((isOpen_crossedDomain j x w).mem_nhds
      (mem_crossedDomain hz hw))).differentiableAt (by simp)).mdifferentiableAt
  have hev : (crossedChart (d := d) (m := m) j x w ∘ ex) =ᶠ[𝓝 z] ew ∘ j := by
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hz] with u hu
    show ew (j (ex.symm (ex u))) = ew (j u)
    rw [ex.left_inv hu]
  have key := hev.mfderiv_eq (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin m → ℂ))
  rw [mfderiv_comp z hcd hxd, mfderiv_comp z hwd hjd, mfderiv_eq_fderiv] at key
  refine (DFunLike.congr_fun key v).trans (congrArg (chartDeriv w (j z)) ?_)
  rw [crossedFrame_inl]
  rfl

/-- **The frame in charts.** -/
theorem chartDeriv_comp_crossedFrame {x z : Z} {w : X}
    (hz : z ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source)
    (hw : j z ∈ (extChartAt 𝓘(ℝ, Fin m → ℂ) w).source) :
    chartDeriv w (j z) * crossedFrame e j N z =
      crossedChartFrame e j N x w (extChartAt 𝓘(ℝ, Fin d → ℂ) x z) *
        blockMap e (chartDeriv x z) 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := h.fderiv_crossedChart hz hw (e.fst v)
  have h2 : (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm (extChartAt 𝓘(ℝ, Fin d → ℂ) x z) = z :=
    (extChartAt 𝓘(ℝ, Fin d → ℂ) x).left_inv hz
  simp only [mul_apply_eq_comp, crossedChartFrame, add_apply, ContinuousLinearMap.comp_apply,
    fst_blockMap, snd_blockMap, one_apply_eq_self, h1, h2]
  rw [← map_add, ← crossedFrame_inr e j N z, ← map_add, e.inl_add_inr]

end IsCrossedSection

end SeidelSmith

/-
The curvature of connections in the coordinates of a flat tube.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormInCoordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeCoordinates

/-!
# The curvature in a flat tube

The coordinates of a flat tube have commuting derivatives, so the curvature of a connection is given
by the usual formula in them.

## Main result

* `FurtherProofs.InstantonKnot.FlatTube.curvature_localForm`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.FlatTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4}
  {ℓ c σ ρ : ℝ} (U : FlatTube T ℓ c σ ρ) {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {v : ℝ × EuclideanSpace ℝ (Fin 3)}

/-- **The curvature in the coordinates of a flat tube.** -/
theorem curvature_localForm (hA : F.forms.IsSmooth A) (hv : v ∈ tubeDomain σ ρ)
    {b : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]}
    (hb : ∀ i w (hw : w ∈ tubeDomain σ ρ),
      b i w = c • F.localForm U.gauge A i ⟨U.map w, U.map_mem hw⟩) (i j : Fin 4) :
    c ^ 2 • PropertyP.curvature (T.isLocalFrameOn_gaugeFrame U.gauge) (F.localForm U.gauge A) i j
      ⟨U.map v, U.map_mem hv⟩ =
        fderiv ℝ (b j) v (tubeVec i) - fderiv ℝ (b i) v (tubeVec j) + ⁅b i v, b j v⁆ := by
  classical
  have hO := isOpen_tubeDomain σ ρ
  have he := T.isLocalFrameOn_gaugeFrame U.gauge
  let p (w : ℝ × EuclideanSpace ℝ (Fin 3)) : T.piece U.gauge :=
    if hw : w ∈ tubeDomain σ ρ then ⟨U.map w, U.map_mem hw⟩ else ⟨U.map v, U.map_mem hv⟩
  have hp {w} (hw : w ∈ tubeDomain σ ρ) : p w = ⟨U.map w, U.map_mem hw⟩ := dif_pos hw
  have hp1 {w} (hw : w ∈ tubeDomain σ ρ) : Subtype.val ∘ p =ᶠ[𝓝 w] U.map := by
    filter_upwards [hO.mem_nhds hw] with z hz using congrArg Subtype.val (hp hz)
  have hp2 : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I ∞ p (tubeDomain σ ρ) := fun w hw =>
    ((ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ((U.contMDiffOn_map.contMDiffAt
      (hO.mem_nhds hw)).congr_of_eventuallyEq (hp1 hw))).contMDiffWithinAt
  obtain ⟨a, ha, ha1, ha2⟩ := exists_formPullback he hO hp2 (B := F.localForm U.gauge A) fun i x =>
    QuaternionBundle.isSmoothAt_forms_iff.1 (hA.isSmoothAt x) i
  have h1 {w} (hw : w ∈ tubeDomain σ ρ) (i : Fin 4) :
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I p w (tubeVec i) =
        c • T.gaugeFrame U.gauge i (p w) := by
    have h := mfderiv_comp (I' := I) w
      ((contMDiff_subtype_val (n := 1) (U := T.piece U.gauge)).mdifferentiableAt one_ne_zero)
      ((hp2.contMDiffAt (hO.mem_nhds hw)).mdifferentiableAt (by simp))
    rw [mfderiv_opens_subtype_val, (hp1 hw).mfderiv_eq] at h
    refine (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] E => L (tubeVec i))
      h).symm.trans ((U.mfderiv_map i hw).trans ?_)
    rw [hp hw]
    rfl
  have h2 {w} (hw : w ∈ tubeDomain σ ρ) (i j : Fin 4) :
      he.coeff j (p w) (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I p w (tubeVec i)) =
        if i = j then c else 0 := by
    rw [h1 hw, map_smul, he.coeff_self (mem_univ _), smul_eq_mul, mul_ite, mul_one, mul_zero]
  have h3 (i : Fin 4) : (fun w => a w (tubeVec i)) =ᶠ[𝓝 v] b i := by
    filter_upwards [hO.mem_nhds hv] with w hw
    rw [ha1, hb i w hw]
    simp only [h2 hw, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hp hw]
  have h4 (i j : Fin 4) : fderiv ℝ a v (tubeVec i) (tubeVec j) = fderiv ℝ (b j) v (tubeVec i) := by
    have h := ((ha.contDiffAt (hO.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (tubeVec j) v)
    rw [← (h3 j).fderiv_eq, h.fderiv]
    simp
  have h5 := ha2 v hv (tubeVec i) (tubeVec j)
  simp only [h4, h2 hv, ite_mul, mul_ite, zero_mul, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, hp hv] at h5
  rw [h5, hb i v hv, hb j v hv, PropertyP.curvature, PropertyP.extDeriv, smul_add, sq]
  simp only [Ring.lie_def, smul_mul_smul_comm, smul_sub]

end FurtherProofs.InstantonKnot.FlatTube

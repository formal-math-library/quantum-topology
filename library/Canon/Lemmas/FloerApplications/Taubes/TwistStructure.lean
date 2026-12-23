/-
A compatible structure on the twist tube and a frame of its contact planes.
-/
import Canon.Lemmas.EmbeddedContact.SaddleStructure
import Canon.Lemmas.Manifold3.TwistTube

/-!
# The structure of the twist tube

With `R` the Reeb field of the twist form of speed `c`, the vectors `E = ∂x + (y / 2) R` and
`F = ∂y - (x / 2) R` span the contact planes, and the structure turning `E` to `F` is compatible.

## Main results

* `FarFloer.Taubes.TwistStructure.isCompatibleStructure_structureMap`.
* `FarFloer.Taubes.TwistStructure.contMDiff_field`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 EmbeddedContact

noncomputable section

namespace FarFloer.Taubes.TwistStructure

open RadialForm (Space3)

/-- The vector `∂x + (y / 2) R` at a point upstairs. -/
def fieldUpstairs (c : ℝ) (p : Space3) : Space3 :=
  !₂[1 + c * p 1 ^ 2 / 2, -(c * (p 0 * p 1) / 2), p 1 / 2]

/-- The vector `∂y - (x / 2) R` at a point upstairs. -/
def turnedUpstairs (c : ℝ) (p : Space3) : Space3 :=
  !₂[-(c * (p 0 * p 1) / 2), 1 + c * p 0 ^ 2 / 2, -(p 0 / 2)]

/-- The structure at a point upstairs. -/
def structureUpstairs (c : ℝ) (p : Space3) : Space3 →L[ℝ] Space3 :=
  (-((EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ) +
      (c * p 0) • (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ))).smulRight
        (fieldUpstairs c p) +
    ((EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ) -
      (c * p 1) • (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ)).smulRight (turnedUpstairs c p)

/-- The field `∂x + (y / 2) R` of the contact planes. -/
def field (c : ℝ) : (q : SolidTube) → TangentSpace (𝓡 3) q := fun q =>
  fieldUpstairs c !₂[q.1.1, q.1.2, 0]

/-- The structure of the twist tube. -/
def structureMap (c : ℝ) (q : SolidTube) : TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q :=
  show Space3 →L[ℝ] Space3 from structureUpstairs c !₂[q.1.1, q.1.2, 0]

theorem structureMap_apply (c : ℝ) (q : SolidTube) (v : Space3) :
    (structureMap c q v : Space3) =
      (-(v 1 + c * q.1.1 * v 2)) • (!₂[1 + c * q.1.2 ^ 2 / 2, -(c * (q.1.1 * q.1.2) / 2), q.1.2 / 2]
          : Space3) +
        (v 0 - c * q.1.2 * v 2) •
          (!₂[-(c * (q.1.1 * q.1.2) / 2), 1 + c * q.1.1 ^ 2 / 2, -(q.1.1 / 2)] : Space3) := by
  show structureUpstairs c _ v = _
  simp [structureUpstairs, fieldUpstairs, turnedUpstairs]

theorem contDiff_fieldUpstairs (c : ℝ) : ContDiff ℝ ∞ (fieldUpstairs c) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [fieldUpstairs] <;> fun_prop

theorem contDiff_turnedUpstairs (c : ℝ) : ContDiff ℝ ∞ (turnedUpstairs c) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [turnedUpstairs] <;> fun_prop

theorem contDiff_structureUpstairs (c : ℝ) : ContDiff ℝ ∞ (structureUpstairs c) := by
  have h := contDiff_fieldUpstairs c
  have h' := contDiff_turnedUpstairs c
  unfold structureUpstairs
  fun_prop

theorem structureUpstairs_congr (c : ℝ) (p : Space3) :
    structureUpstairs c !₂[(SolidTube.proj p).1.1, (SolidTube.proj p).1.2, 0] =
      structureUpstairs c p := by
  simp [structureUpstairs, fieldUpstairs, turnedUpstairs, SolidTube.proj]

/-- The field is smooth. -/
theorem contMDiff_field (c : ℝ) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, field c q⟩ : TangentBundle (𝓡 3) SolidTube)) :=
  SaddleStructure.contMDiff_section (contDiff_fieldUpstairs c) (field c) fun p => by
    show fieldUpstairs c !₂[(SolidTube.proj p).1.1, (SolidTube.proj p).1.2, 0] = fieldUpstairs c p
    simp [fieldUpstairs, SolidTube.proj]

/-- The field lies in the contact planes. -/
theorem twistForm_field (c : ℝ) (q : SolidTube) :
    TwistTube.twistForm c q (fun _ => field c q) = 0 := by
  refine (TwistTube.twistForm_apply c q _).trans ?_
  simp [field, fieldUpstairs]
  ring

/-- The structure kills the Reeb vectors. -/
theorem structureMap_eq_zero (c : ℝ) (q : SolidTube) (v : Space3)
    (hv : IsReebVector (TwistTube.twistForm c) q v) : (structureMap c q v : Space3) = 0 := by
  have h0 := (TwistTube.extDeriv_twistForm c q v (!₂[0, 1, 0] : Space3)).symm.trans (hv.2 _)
  have h1 := (TwistTube.extDeriv_twistForm c q v (!₂[1, 0, 0] : Space3)).symm.trans (hv.2 _)
  simp at h0 h1
  refine (structureMap_apply c q v).trans ?_
  rw [show v 1 + c * q.1.1 * v 2 = 0 by linarith,
    show v 0 - c * q.1.2 * v 2 = 0 by linarith, neg_zero, zero_smul, zero_smul, add_zero]
  rfl

/-- The structure has values in the contact planes. -/
theorem twistForm_structureMap (c : ℝ) (q : SolidTube) (v : Space3) :
    TwistTube.twistForm c q (fun _ => structureMap c q v) = 0 := by
  refine (TwistTube.twistForm_apply c q _).trans ?_
  erw [structureMap_apply]
  simp
  ring

/-- The structure squares to minus one on the contact planes. -/
theorem structureMap_structureMap (c : ℝ) (q : SolidTube) (v : Space3)
    (hv : TwistTube.twistForm c q (fun _ => v) = 0) :
    (structureMap c q (structureMap c q v) : Space3) = -v := by
  have h := (TwistTube.twistForm_apply c q v).symm.trans hv
  simp at h
  refine (structureMap_apply c q _).trans ?_
  erw [structureMap_apply]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp
  · linear_combination (c * q.1.2) * h
  · linear_combination -(c * q.1.1) * h
  · linear_combination h

/-- The structure is positive on the contact planes. -/
theorem extDeriv_structureMap_pos (c : ℝ) (q : SolidTube) (v : Space3)
    (hv : TwistTube.twistForm c q (fun _ => v) = 0) (hne : v ≠ 0) :
    0 < Manifold.extDeriv (𝓡 3) (TwistTube.twistForm c) q ![v, structureMap c q v] := by
  have h := (TwistTube.twistForm_apply c q v).symm.trans hv
  simp at h
  refine lt_of_lt_of_eq ?_ (TwistTube.extDeriv_twistForm c q v _).symm
  erw [structureMap_apply]
  have key : 0 < (v 0 - c * q.1.2 * v 2) ^ 2 + (v 1 + c * q.1.1 * v 2) ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : v 0 = c * q.1.2 * v 2 := by
      nlinarith [sq_nonneg (v 0 - c * q.1.2 * v 2), sq_nonneg (v 1 + c * q.1.1 * v 2)]
    have h1 : v 1 = -(c * q.1.1 * v 2) := by
      nlinarith [sq_nonneg (v 0 - c * q.1.2 * v 2), sq_nonneg (v 1 + c * q.1.1 * v 2)]
    have h2 : v 2 = 0 := by rw [h0, h1] at h; linarith
    refine hne ?_
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  refine key.trans_eq ?_
  simp
  ring

/-- The structure is compatible with the twist form. -/
theorem isCompatibleStructure_structureMap (c : ℝ) :
    IsCompatibleStructure (TwistTube.twistForm c) (structureMap c) := by
  refine ⟨fun x₀ => ?_, structureMap_eq_zero c, twistForm_structureMap c, fun q v hv =>
    ⟨structureMap_structureMap c q v hv, extDeriv_structureMap_pos c q v hv⟩⟩
  refine (contDiff_structureUpstairs c).contDiffOn.congr fun z hz => ?_
  have hq := (extChartAt (𝓡 3) x₀).map_target hz
  have h2 : ∀ w : SolidTube, w = SolidTube.proj z → w ∈ (extChartAt (𝓡 3) x₀).source →
      (tangentCoordChange (𝓡 3) w x₀ w).comp
        ((show Space3 →L[ℝ] Space3 from structureMap c w).comp
          (tangentCoordChange (𝓡 3) x₀ w w)) = structureUpstairs c z := by
    rintro w rfl h
    rw [SolidTube.tangentCoordChange_eq_id (mem_extChartAt_source _) h,
      SolidTube.tangentCoordChange_eq_id h (mem_extChartAt_source _)]
    exact ContinuousLinearMap.ext fun u =>
      congrArg (fun L : Space3 →L[ℝ] Space3 => L u) (structureUpstairs_congr c z)
  exact h2 _ (SolidTube.extChartAt_symm_apply x₀ z) hq

end FarFloer.Taubes.TwistStructure

end

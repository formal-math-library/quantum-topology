/-
The sign of a strip of a family that varies with time away from the strip.
-/
import Canon.FloerApplications.ContactIndependence.OrientationTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Coherent
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Crossing
import Canon.Lemmas.FloerAnalysis.Orientation.StripFraming
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SectionMaps
import Canon.Lemmas.HeegaardFloer.BigonModuli
import Canon.Lemmas.HeegaardFloer.ShearedStructure

/-!
# Strips of families that vary away from them

The operators of a strip see a family along its map only.  So a static strip whose operator is
invertible has the sign `1` for every family that agrees along it with a path.  An example is the
constant strip at the crossing of two lines and a shear of the plane that grows in time away from
the crossing.

## Main results

* `FarFloer.ContactIndependence.hasStripSign_one_of_agrees`: such a strip has the sign `1`.
* `FarFloer.ContactIndependence.shearFamily`, `shearFamily_ne`: the family, which varies in time.
* `FarFloer.ContactIndependence.hasStripSign_shearFamily`: the crossing has the sign `1` for it.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation (sign_noBorder sectionSubmodule targetSubmodule isLinearMap_operator
  realAxis imaginaryAxis crossingClass crossingRep isSmoothlyOver_crossingRep
  isLinearization_crossingRep isFraming_crossingRep crossingRep_static)
open HeegaardFloer.PlaneModel (standardStructure)
open HeegaardFloer.ShearedStructure

noncomputable section

namespace FarFloer.ContactIndependence

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K : StripFamily 𝓘(ℝ, Fin d → ℂ) X} {u : C(Metric.closedBall (0 : ℂ) 1, X)}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The operator of a family that agrees along the map with a path is the operator of the path. -/
theorem familyOperator_eq_of_agrees {r : StripRep d X}
    (hK : ∀ p ∈ HeegaardFloer.strip, ∀ t, K p.1 t (r.map p) = J p.1 (r.map p)) :
    familyOperator r K = r.operator J := by
  funext ξ p
  simp only [familyOperator, StripRep.operator]
  split_ifs with hp
  · rw [hK p hp]
  · rfl

/-- A static strip with invertible operator has the sign `1` for every family that agrees along it
with the path. -/
theorem hasStripSign_one_of_agrees (o : CoherentOrientation 𝒥 Tα Tβ) {x : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ (x : X) x} (T : ℝ) (hJ : J ∈ 𝒥)
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K Tα Tβ (x : X) x φ) {r : StripRep d X}
    (hr : r.IsOver φ) (hmap : ∀ p ∈ strip, r.map p = diskExtension u (stripPoint p))
    (hl : IsFamilyLinearization r K)
    (hK : ∀ p ∈ HeegaardFloer.strip, ∀ t, K p.1 t (r.map p) = J p.1 (r.map p))
    (hst : ∀ p : ℝ × ℝ, ∀ t : ℝ, r.map p = r.map (p.1, t) ∧ r.frame p = r.frame (p.1, t) ∧
      r.coframe p = r.coframe (p.1, t) ∧ r.potential p = r.potential (p.1, t))
    (he : (emptyBorder d).IsFraming (r.operator J) (stripSections d) (stripTargets d)
      (stripForms d)) :
    HasStripSign o J K T φ u 1 := by
  have hone : o.sign φ J r (emptyBorder d) = 1 := sign_noBorder o hJ hr hst he
  refine ⟨hJ, hu, r, emptyBorder d, 1, hr, hmap, hl, ?_, he, ?_, by rw [hone, mul_one]⟩
  · rw [familyOperator_eq_of_agrees hK]
    exact he
  have hcut : (fun τ => familyOperator r (cutPath K T τ)) = fun _ => r.operator J :=
    funext fun τ => familyOperator_eq_of_agrees fun p hp t => by
      show K p.1 _ (r.map p) = _
      exact hK p hp _
  rw [hcut]
  have hlin : IsLinearMap ℝ fun v : sectionSubmodule d => r.operator J v :=
    isLinearMap_operator r J
  refine ⟨fun _ _ => IsLinearOn.of_isLinearMap (T0 := targetSubmodule d) hlin, 0, ![0, 1],
    fun _ => emptyBorder d, rfl, rfl, Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i; simp,
    fun _ _ _ => he, fun _ _ _ _ => ⟨continuousOn_const, fun q _ => continuousOn_const⟩, ?_⟩
  have h1 : relSign (r.operator J) (stripSections d) (stripTargets d) (stripForms d)
      (emptyBorder d) (emptyBorder d) = 1 :=
    relSign_self he (sectionSubmodule d).zero_mem (targetSubmodule d).zero_mem hlin.map_zero
  show _ * _ * _ = (1 : ℤ)
  erw [h1]
  simp

/-- The shear of the plane by `t ‖x‖²` at the time `t` between zero and one: multiplication by
`i` before the time zero and at the origin, another structure elsewhere. -/
def shearFamily : StripFamily 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) :=
  fun _ t => shearedJ fun x => Real.smoothTransition t * ((x 0).re ^ 2 + (x 0).im ^ 2)

/-- The family varies with time away from the origin. -/
theorem shearFamily_ne (s : ℝ) :
    shearFamily s 1 (fun _ => 1) ≠ shearFamily s 0 (fun _ => 1) := by
  intro h
  let f : ℝ → (Fin 1 → ℂ) → ℝ := fun t x =>
    Real.smoothTransition t * ((x 0).re ^ 2 + (x 0).im ^ 2)
  have h' : shearedJ (f 1) (fun _ => 1) (fun _ => 1) 0 =
      shearedJ (f 0) (fun _ => 1) (fun _ => 1) 0 :=
    congrFun (DFunLike.congr_fun
      (show shearedJ (f 1) (fun _ => 1) = shearedJ (f 0) (fun _ => 1) from h) fun _ => 1) 0
  rw [shearedJ_apply, shearedJ_apply] at h'
  simp [f, Complex.ext_iff, Real.smoothTransition.zero, Real.smoothTransition.one] at h'

/-- The family is a smooth family of almost complex structures. -/
theorem isAlmostComplexFamily_shearFamily :
    IsAlmostComplexFamily 𝓘(ℝ, Fin 1 → ℂ) shearFamily := by
  refine ⟨fun s _ t p v => shearedJ_shearedJ _ p v, ContMDiff.contMDiffOn fun a => ?_⟩
  have h1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ) ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) => a.2.proj) :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin 1 → ℂ))).comp contMDiff_snd
  have hf : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (Fin 1 → ℂ) =>
      Real.smoothTransition q.1.2 * ((q.2 0).re ^ 2 + (q.2 0).im ^ 2) := by
    refine ContDiff.mul (Real.smoothTransition.contDiff.comp (contDiff_snd.comp contDiff_fst)) ?_
    exact ((rePart.contDiff.comp contDiff_snd).pow 2).add
      ((imPart.contDiff.comp contDiff_snd).pow 2)
  have hL : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (Fin 1 → ℂ) =>
      shearedJ (fun x => Real.smoothTransition q.1.2 * ((x 0).re ^ 2 + (x 0).im ^ 2)) q.2 := by
    unfold shearedJ
    exact (((hf.smul contDiff_const).sub ((contDiff_const.add (hf.pow 2)).smul
      contDiff_const)).smulRight contDiff_const).add
        ((contDiff_const.sub (hf.smul contDiff_const)).smulRight contDiff_const)
  have h2 := (hL.contMDiff.comp (contMDiff_fst.prodMk_space h1)).clm_apply
    ((contMDiff_snd_tangentBundle_modelSpace (Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)).comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, Fin 1 → ℂ).tangent)))
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨h1.contMDiffAt, ?_⟩
  simp only [trivializationAt_model_space_apply]
  exact h2.contMDiffAt

/-- The constant strip at the crossing has the sign `1` for the growing shear. -/
theorem hasStripSign_shearFamily {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))}
    (o : CoherentOrientation 𝒥 realAxis imaginaryAxis)
    (hJ : (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) ∈ 𝒥) (T : ℝ) :
    HasStripSign (x := ⟨0, Complex.zero_im, Complex.zero_re⟩)
      (y := ⟨0, Complex.zero_im, Complex.zero_re⟩) o standardStructure shearFamily T
      crossingClass (ContinuousMap.const _ 0) 1 := by
  have hd : diskExtension (ContinuousMap.const (Metric.closedBall (0 : ℂ) 1) (0 : Fin 1 → ℂ)) =
      fun _ => 0 := funext fun w => by unfold diskExtension; split <;> simp
  have hmap : ∀ p, crossingRep.map p = 0 := fun _ => rfl
  have hK : ∀ p ∈ HeegaardFloer.strip, ∀ t, shearFamily p.1 t (crossingRep.map p) =
      standardStructure p.1 (crossingRep.map p) := fun p _ t =>
    ContinuousLinearMap.ext fun v => by
      rw [hmap]
      exact (shearedJ_of_eq_zero (by simp) v).trans rfl
  refine hasStripSign_one_of_agrees o T hJ ⟨isAlmostComplexFamily_shearFamily,
      FloerAnalysis.Orientation.isWhitneyDisk_crossing, rfl, ?_, ?_⟩
    isSmoothlyOver_crossingRep.1 (fun p _ => ?_) ?_ hK crossingRep_static isFraming_crossingRep
  · rw [hd]
    exact contMDiffOn_const
  · intro z _
    rw [hd]
    simp only [mfderiv_const]
    exact (map_zero _).symm
  · rw [hd, hmap]
  · intro ξ hξ p hp
    have hs : p ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp.1, hp.2⟩
    rw [familyOperator_eq_of_agrees hK, isLinearization_crossingRep ξ hξ p hp]
    have hz : fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin 1 → ℂ) (crossingRep.map p)
        (crossingRep.map p')) p (0, 1) = 0 := by
      simp [hmap]
    rw [hz, hK p hs p.2]
    simp

end FarFloer.ContactIndependence

end

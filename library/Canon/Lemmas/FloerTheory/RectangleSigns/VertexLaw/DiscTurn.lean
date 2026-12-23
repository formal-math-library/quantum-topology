/-
The orientation of a disc in framed tori whose angles are shifted by whole turns.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Setting
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.GlueBase
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Transported

/-!
# A disc in turned framed tori

Shifting the angles at the crossings by whole turns keeps the frames on the edges: a gauge times
the rotation of the first coordinate by the turns is a gauge for the shifted angles.  A system of
orientations of the normal forms that is invariant under turns gives the same orientation of the
operators in both.

## Main results

* `FloerTheory.RectangleSigns.isGauge_mul_turn`: the turned gauge.
* `FloerTheory.RectangleSigns.orientationSign_shiftAngle`: the orientation.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs (shiftAngle)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d) Tα Tβ} {r : StripRep d X}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {k : ℤ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Two shifts and the rotations of them. -/
theorem endRotation_mul_turn (k k' : ℤ) (θ : Fin d → ℝ) (s : ℝ) :
    TR.endRotation (shiftEnd k θ) s * TR.endRotation (shiftEnd k' (0 : Fin d → ℝ)) s =
      TR.endRotation (shiftEnd k (shiftEnd k' θ)) s := by
  rw [endRotation_mul_endRotation, shiftEnd_add, shiftEnd_add_turn k' k θ, add_comm k']

/-- **The turned gauge** has the shifted angles. -/
theorem isGauge_mul_turn (hr : r.IsOver φ) (hG : IsGauge F r x y k G) (k' : ℤ) :
    IsGauge (shiftAngle F k') r x y k
      fun p => G p * TR.endRotation (shiftEnd k' (0 : Fin d → ℝ)) p.1 := by
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  have hend : ∀ {z : X} {σ : ℤˣ} {θ : Fin d → ℝ}, r.HasEnd z σ → z ∈ Tβ →
      ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p))
        (fun s => ((F.frameβ z).restrictScalars ℝ).comp (TR.endRotation θ s)) σ →
      ∀ θ' : Fin d → ℝ, (∀ s, TR.endRotation θ s * TR.endRotation (shiftEnd k' 0) s =
        TR.endRotation θ' s) →
      ConvergesAtEnd (fun p => (r.frameInChart z p).comp
          (G p * TR.endRotation (shiftEnd k' (0 : Fin d → ℝ)) p.1))
        (fun s => ((F.frameβ z).restrictScalars ℝ).comp (TR.endRotation θ' s)) σ :=
    fun {z σ θ} he hz hlim θ' hθ => by
      have hl := (hG.endLimit_frameInChart_mul hr he
        (H := fun s => (F.frameβ z).restrictScalars ℝ * TR.endRotation θ s)
        (contDiffOn_const.mul (contDiffOn_rotation _)) hlim).mul
        (EndLimit.of_fst (TR.contDiff_endRotation (shiftEnd k' (0 : Fin d → ℝ))).contDiffOn σ)
      have hl' := (hl.congr_limit (m := fun s => ((F.frameβ z).restrictScalars ℝ).comp
        (TR.endRotation θ' s)) fun s _ => by
          show _ = _ * _ * _
          rw [mul_assoc, hθ]
          rfl).convergesAtEnd
      exact convergesAtEnd_congr_tail (R₀ := 0) hl' fun q _ _ => (mul_assoc _ _ _).symm
  refine ⟨hG.contDiffOn.mul ((TR.contDiff_endRotation _).comp contDiff_fst).contDiffOn,
    fun p hp => ?_, fun p hp v => ?_, fun t v => ?_, fun t v => ?_,
    hend hr.2.2.2.2.2.1 hxI.2 hG.left _ fun s => ?_,
    hend hr.2.2.2.2.2.2 hyI.2 hG.right _ fun s => endRotation_mul_turn k k' _ s⟩
  · exact ContinuousLinearMap.isUnit_iff_bijective.1 ((hG.isUnit hp).mul (isUnit_endRotation _ _))
  · simp only [mul_apply_eq_comp, TR.endRotation_smul_I]
    exact hG.map_smul_I p hp _
  · rw [mul_apply_eq_comp, endRotation_shiftEnd_edge k' (Or.inl rfl)]
    exact hG.edge_zero t v
  · rw [mul_apply_eq_comp, endRotation_shiftEnd_edge k' (Or.inr rfl)]
    exact hG.edge_one t v
  · have h := endRotation_mul_turn 0 k' (F.angle x) s
    rwa [shiftEnd_zero, shiftEnd_zero] at h

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The change by a turned gauge is the turned change. -/
theorem changeBorder_mul_turn (hu : ∀ p ∈ strip, IsUnit (G p)) (k' : ℤ) {f : StripBorder d}
    (hψ : ∀ j, f.ψ j ∈ stripTargets d) :
    changeBorder (fun p => G p * TR.endRotation (shiftEnd k' (0 : Fin d → ℝ)) p.1)
        (fun p => Ring.inverse (G p * TR.endRotation (shiftEnd k' (0 : Fin d → ℝ)) p.1)) f =
      (changeBorder G (fun p => Ring.inverse (G p)) f).transport (turnSection k')
        (turnSection (-k')) := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  replace hψ : ∀ j, ψ j ∈ stripTargets d := hψ
  simp only [changeBorder, Border.transport]
  refine congrArg₂ (fun a b => (⟨m, n, a, b, M⟩ : StripBorder d)) (funext fun j => ?_) ?_
  · funext p
    by_cases hp : p ∈ strip
    · exact DFunLike.congr_fun (inverse_mul_turn (hu p hp) k' p.1) _
    · simp [turnSection, (hψ j).1 p hp]; rfl
  · funext u i
    refine congrArg (fun w => Q w i) (funext fun p => ?_)
    simp [turnSection]

/-- **The orientation does not change under the turn of the angles.** -/
theorem orientationSign_shiftAngle (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
    (hr : r.IsOver φ) (hsys : IsSignSystem sgn) (k' : ℤ) {b : StripBorder d} :
    orientationSign sgn (shiftAngle F k') x y J r b = orientationSign sgn F x y J r b := by
  have hI := hJ.complex
  have hsgn : IsModelSigns sgn := hsys.isModelSign
  obtain ⟨k, G, hG, -⟩ := exists_gauge hF hr
  obtain ⟨f, hf⟩ := hI.exists_framing hF hr
  obtain ⟨σ, hσ⟩ := exists_transportSign_scaling hJ hF hr f b
  have hF' : (shiftAngle F k').ExtendsLocally := hF
  have hG' := isGauge_mul_turn hr hG k'
  rw [orientationSign_eq hJ hF hr hsgn hG hf hσ, orientationSign_eq hJ hF' hr hsgn hG' hf hσ]
  refine congrArg (σ * ·) ?_
  obtain ⟨ha, hb⟩ := isGeneric_ends (F := F) hr k
  have hS := hG.isPotential hr
  have hg := hG.isModelFraming hI hF hr hf
  obtain ⟨ha', hb'⟩ := isGeneric_ends (F := shiftAngle F k') hr k
  rw [gaugeSign, gaugeSign, ← hsys.turn _ _ ha hb _ _ k' hS hg,
    ← changeBorder_mul_turn (fun p hp => hG.isUnit hp) k' hf.1]
  refine (((hsgn _ _ ha' hb').congr ha' hb' (hG'.isPotential hr) (fun p hp =>
    (gaugePotential_mul_turn r hG.contDiffOn k' hp (hG.isUnit hp)).symm)
    (hG'.isModelFraming hI hF' hr hf)).symm).trans ?_
  show sgn (shiftEnd k' (F.angle x)) (shiftEnd k (shiftEnd k' (F.angle y))) _ _ = _
  rw [shiftEnd_add, shiftEnd_add k', add_comm k']

end FloerTheory.RectangleSigns

end

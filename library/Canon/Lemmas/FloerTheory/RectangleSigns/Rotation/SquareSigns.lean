/-
Signs along the sides of the square of rotation.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TurnRotation
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.Square

/-!
# Signs along the sides of the square

The sign in the rotated gauge is the sign times the constant by which the rotation changes the
normal forms, and it is transported along the side of the square at the scaling zero.

## Main results

* `FloerTheory.RectangleSigns.triangleGaugeSign_rotated`: the rotated gauge.
* `FloerTheory.RectangleSigns.triangleGaugeSign_rotationHomotopy`: the side at zero.
-/

open Set HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open FloerAnalysis (cornerCoord EndomorphismFamily TriangleClass)
open FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip IsOverTriangle triangleOperator frameStructure
  triangleSections triangleTargets triangleForms scaleBy)
open ContinuousLinearMap (IsFredholm)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {F : FramedTriple (d := d) Tα Tβ Tγ} {ψ : TriangleClass Tα Tβ Tγ x y v}
  {ψ' : TriangleClass Tγ Tα Tβ v x y} {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {r : StripRep d X}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The sign in a gauge depends on the fields of the representative alone. -/
theorem triangleGaugeSign_congr {q q' : StripRep d X} {k : ℤ}
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    (hp : ∀ p, q.potential p = q'.potential p) (hf : q.frame = q'.frame)
    (hf' : q.coframe = q'.coframe) (H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (h : StripBorder d) :
    triangleGaugeSign sgn F q x y v k H h = triangleGaugeSign sgn F q' x y v k H h := by
  unfold triangleGaugeSign
  congr 1
  funext p
  simp only [gaugePotential, hp, hf, hf']

/-- **The sign in the rotated gauge**, turned at the two ends. -/
theorem triangleGaugeSign_rotated {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d} {ρ k : ℤ}
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f : StripBorder d}
    (hsgn : IsTriangleSignSystem s sgn) (hr : IsOverTriangle r K ψ) (hK : IsComplexFamily K)
    (hrot : IsOverTriangle (rotatedRep r K) K' ψ') (hK' : IsComplexFamily K')
    (hG : IsTriangleGauge F r x y v k G)
    (hρ : ∀ (S) (f : StripBorder d),
      IsTrianglePotential (F.ab.angle x) (F.bc.angle y) (shiftEnd k (F.ac.angle v)) S →
      IsTriangleFraming f S →
        sgn (-(shiftEnd k (F.ac.angle v))) (F.ab.angle x) (-(F.bc.angle y)) (rotatePotential S)
            (f.transport (rotateChange d).out (rotateChange d).back) =
          ρ * sgn (F.ab.angle x) (F.bc.angle y) (shiftEnd k (F.ac.angle v)) S f)
    (hf : f.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hfr : (f.transport (structureTarget (frameStructure r K)) (rotateChange d).back).IsFraming
      (triangleOperator (rotatedRep r K) K') (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    ∃ H, IsTriangleGauge (rotatedTriple F) (rotatedRep r K) v x y k H ∧
      triangleGaugeSign sgn (rotatedTriple F) (rotatedRep r K) v x y k H
          (f.transport (structureTarget (frameStructure r K)) (rotateChange d).back) =
        ρ * triangleGaugeSign sgn F r x y v k G f := by
  have hG₁ := hG.rotate hr hK
  refine ⟨fun p => G (cornerCoord p) * phaseField (d := d) sidePhase k p, ?_, ?_⟩
  · have h := hG₁.turn_sides hrot hK' k
    rwa [turnFirst_neg_turnFirst, zero_add] at h
  have h := hG₁.triangleGaugeSign_turn_sides hsgn hrot hK' k hfr
  rw [turnFirst_neg_turnFirst, zero_add] at h
  rw [h]
  have hborder := changeBorder_structureTarget (A := frameStructure r K) (G := G)
    (fun p hp => by
      rw [hK.frameStructure_eq hp]
      exact hG.inverse_mul_frameStructure hr hp) hf.2.1
  obtain ⟨ga, gb, gc⟩ := isGeneric_corners (F := (rotatedTriple F).turnFirst (-k)) hrot 0
  have hfr' := hG₁.isTriangleFraming hrot hK' hfr
  have hang : shiftEnd (-k) (-(F.ac.angle v)) = -(shiftEnd k (F.ac.angle v)) :=
    (neg_shiftEnd k _).symm
  show sgn (shiftEnd (-k) (-(F.ac.angle v))) (F.ab.angle x) (shiftEnd 0 (-(F.bc.angle y)))
    (gaugePotential (rotatedRep r K) fun p => G (cornerCoord p)) _ = _
  rw [hborder] at hfr' ⊢
  refine (((hsgn.isModelSign _ _ _ ga gb gc).congr ga gb gc (hG₁.isTrianglePotential hrot hK')
    (hG.gaugePotential_rotate hr hK).symm hfr').symm).trans ?_
  show sgn (shiftEnd (-k) (-(F.ac.angle v))) (F.ab.angle x) (shiftEnd 0 (-(F.bc.angle y))) _ _ = _
  rw [shiftEnd_zero, hang, hρ _ _ (hG.isTrianglePotential hr hK) (hG.isTriangleFraming hr hK hf)]
  rfl

/-- **Along the bottom of the square** the signs in a gauge are transported. -/
theorem triangleGaugeSign_rotationHomotopy {k : ℤ} {H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {f g : StripBorder d} {σ : ℤ}
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    (hsgn : IsTriangleModelSigns sgn)
    (hK' : IsTamedTriangleFamily Tγ Tα Tβ K') (hKK' : IsRotatedFamily K K')
    (hr : IsOverTriangle r K ψ) (hr' : IsOverTriangle (rotatedRep r K) K' ψ')
    (hH : IsTriangleGauge (rotatedTriple F)
      (rotatedRep (scaledTriangleRep r K 0) (scaledFamily 0 K)) v x y k H)
    (hf : f.IsFraming (triangleOperator (rotationHomotopy r K K' (0, 0)) (scaledFamily 0 K'))
      (triangleSections d) (triangleTargets d) (triangleForms d))
    (hg : g.IsFraming (triangleOperator (rotationHomotopy r K K' (1, 0)) (scaledFamily 0 K'))
      (triangleSections d) (triangleTargets d) (triangleForms d))
    (hσ : TransportSign (fun u => triangleOperator (rotationHomotopy r K K' (u, 0))
      (scaledFamily 0 K')) (triangleSections d) (triangleTargets d) (triangleForms d) f g σ) :
    triangleGaugeSign sgn (rotatedTriple F) (scaledTriangleRep (rotatedRep r K) K' 0) v x y k H g =
      σ * triangleGaugeSign sgn (rotatedTriple F)
        (rotatedRep (scaledTriangleRep r K 0) (scaledFamily 0 K)) v x y k H f := by
  have hm₁ : (scaledTriangleRep (rotatedRep r K) K' 0).frame = r.frame ∘ cornerCoord :=
    (stripRep_frame_mk _ _ _ _).trans (frame_rotatedRep r K)
  have hc₁ : (scaledTriangleRep (rotatedRep r K) K' 0).coframe = r.coframe ∘ cornerCoord :=
    (stripRep_coframe_mk _ _ _ _).trans (coframe_rotatedRep r K)
  have hm₀ : (rotatedRep (scaledTriangleRep r K 0) (scaledFamily 0 K)).map = r.map ∘ cornerCoord :=
    (map_rotatedRep _ _).trans (congrArg (· ∘ cornerCoord) (stripRep_map_mk _ _ _ _))
  have hf₀ : (rotatedRep (scaledTriangleRep r K 0) (scaledFamily 0 K)).frame =
      r.frame ∘ cornerCoord :=
    (frame_rotatedRep _ _).trans (congrArg (· ∘ cornerCoord) (stripRep_frame_mk _ _ _ _))
  have hc₀ : (rotatedRep (scaledTriangleRep r K 0) (scaledFamily 0 K)).coframe =
      r.coframe ∘ cornerCoord :=
    (coframe_rotatedRep _ _).trans (congrArg (· ∘ cornerCoord) (stripRep_coframe_mk _ _ _ _))
  rw [triangleGaugeSign_congr (q := scaledTriangleRep (rotatedRep r K) K' 0)
      (q' := rotationHomotopy r K K' (1, 0))
      (fun p => (potential_rotationHomotopy_last 0 p).symm)
      (hm₁.trans (frame_rotationHomotopy r K K' _).symm)
      (hc₁.trans (coframe_rotationHomotopy r K K' _).symm),
    triangleGaugeSign_congr (q := rotatedRep (scaledTriangleRep r K 0) (scaledFamily 0 K))
      (q' := rotationHomotopy r K K' (0, 0))
      (fun p => (potential_rotationHomotopy_zero 0 p).symm)
      (hf₀.trans (frame_rotationHomotopy r K K' _).symm)
      (hc₀.trans (coframe_rotationHomotopy r K K' _).symm)]
  exact triangleGaugeSign_segment (R := fun u => rotationHomotopy r K K' (u, 0)) hsgn
    (isComplexFamily_scaledFamily_zero K')
    (fun u _ => isOverTriangle_rotationHomotopy hK' hKK' hr hr' (z := (u, 0))
      (left_mem_Icc.2 zero_le_one))
    (fun u => (map_rotationHomotopy r K K' _).trans (map_rotationHomotopy r K K' _).symm)
    (fun u => (frame_rotationHomotopy r K K' _).trans (frame_rotationHomotopy r K K' _).symm)
    (fun u => (coframe_rotationHomotopy r K K' _).trans (coframe_rotationHomotopy r K K' _).symm)
    (fun u p _ => by
      rw [potential_rotationHomotopy_zero, potential_rotationHomotopy_last,
        potential_rotationHomotopy])
    (isTriangleGauge_of_eq hH ((map_rotationHomotopy r K K' _).trans hm₀.symm)
      ((frame_rotationHomotopy r K K' _).trans hf₀.symm)) hf hg hσ

end FloerTheory.RectangleSigns

end

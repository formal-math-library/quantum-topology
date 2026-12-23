/-
The fields and conjugations of a gauge read through two turns.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.CornerRotatedTerm
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleGauge
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoublePath
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleReading
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedStrip

/-!
# A gauge read through two turns

A gauge followed by the rotation between the origin and the upper end, read through two turns,
makes the structures that the gauge makes at the doubly turned points, rotated.  A change given by
the field of the change of charts is in the two frames the double turn.

## Main results

* `FloerTheory.RectangleSigns.gaugedStructure_doubleTurned`: the structures.
* `FloerTheory.RectangleSigns.exists_doubleTurnedConjugation`: **the conjugation in the frames**.
-/

open Set Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.GLUB
open FloerAnalysis.Punctured (puncturedStrip)
open scoped Real Topology ENNReal ContDiff Manifold

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {H : ℝ} {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {f f' : ℝ × ℝ → Fin d → ℂ} {G G' : ℝ × ℝ → RealLinearMaps d} {n : ℤ}

/-- The inverse rotation. -/
theorem inverse_cornerRotation (n : ℤ) (x : ℝ × ℝ) :
    Ring.inverse (cornerRotation d n x) = cornerRotation d (-n) x := by
  simp only [cornerRotation, inverse_zeroRotation]

/-- The doubly turned ends of rotated angles are the angles of the quadruple turned twice. -/
theorem turnedEnds_cornerRotatedEnds_angles {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X}
    (F : FramedQuadruple (d := d) Ta Tb Tc Td) (x y z v : X) (n : ℤ) :
    turnedEnds (turnedEnds (cornerRotatedEnds n (F.angles x y z v n))) =
      F.turned.turned.angles z v x y n := by
  rw [FramedQuadruple.angles_turned_turned]
  funext j i
  fin_cases j <;> simp [turnedEnds, cornerRotatedEnds, FramedQuadruple.angles, shiftEnd]
  all_goals split <;> simp
  all_goals ring

/-- **The structures of a gauge read through two turns** are the rotated structures of the gauge
at the doubly turned point. -/
theorem gaugedStructure_doubleTurned (J : RectangleFields S d) (hH : 0 < H) {p : ℝ × ℝ}
    (hp : p ∈ puncturedStrip ({0, H} : Finset ℝ)) (τ : ℝ)
    (hF : IsUnit (fibreDeriv Φ (holoMap (doubleTurn H) p, f (holoMap (doubleTurn H) p))))
    (hF' : IsUnit (fibreDeriv Φ' (p, f' p))) (hG : IsUnit (G (holoMap (doubleTurn H) p)))
    (he : Φ' (p, f' p) = Φ (holoMap (doubleTurn H) p, f (holoMap (doubleTurn H) p)))
    (hG' : fibreDeriv Φ' (p, f' p) * G' p =
      fibreDeriv Φ (holoMap (doubleTurn H) p, f (holoMap (doubleTurn H) p)) *
        (G (holoMap (doubleTurn H) p) * cornerRotation d n (holoMap (doubleTurn H) p))) :
    gaugedStructure (turnedFamily (turnedFamily J)) H Φ' f' G' (τ, p) =
      cornerRotatedStructure n (fun y => gaugedStructure J H Φ f G (τ, y))
        (holoMap (doubleTurn H) p) := by
  set y := holoMap (doubleTurn H) p
  set R := cornerRotation d n y
  have hR : IsUnit R := isUnit_zeroRotation _ _
  have hRi : cornerRotation d (-n) y = Ring.inverse R := (inverse_cornerRotation n y).symm
  have hy : y ∈ rectangleStrip H := rectangleStrip_eq H ▸ mapsTo_doubleTurn_puncturedStrip hH hp
  have hp' : p ∈ rectangleStrip H := rectangleStrip_eq H ▸ hp
  have hG'' : G' p = Ring.inverse (fibreDeriv Φ' (p, f' p)) *
      (fibreDeriv Φ (y, f y) * (G y * R)) := by
    rw [← hG', Ring.inverse_mul_cancel_left _ _ hF']
  obtain ⟨L, hL, hL'⟩ : ∃ L : RealLinearMaps d,
      chartA Φ (Scaling.scaledPath (fun _ _ => τ) fun _ => J (H, trianglePoint y))
          (y, f y) = Ring.inverse (fibreDeriv Φ (y, f y)) * (L * fibreDeriv Φ (y, f y)) ∧
      chartA Φ' (Scaling.scaledPath (fun _ _ => τ)
          fun _ => turnedFamily (turnedFamily J) (H, trianglePoint p))
          (p, f' p) = Ring.inverse (fibreDeriv Φ' (p, f' p)) * (L * fibreDeriv Φ' (p, f' p)) := by
    refine ⟨flatPath (Scaling.scaledPath (fun _ _ => τ) fun _ =>
      J (H, trianglePoint y)) y.1 (Φ (y, f y)), ?_, ?_⟩
    · rw [ContinuousLinearMap.ringInverse_eq_inverse]
      rfl
    · rw [ContinuousLinearMap.ringInverse_eq_inverse, ← he,
        turnedFamily_twice_trianglePoint hH hp]
      rfl
  simp only [gaugedStructure, cornerRotatedStructure, stripStructure_of_mem hy,
    stripStructure_of_mem hp', scaledFrame, hL, hL', hG'', hRi]
  rw [inverse_mul_change hF'.ringInverse (hF.mul (hG.mul hR)),
    inverse_mul_change hF (hG.mul hR), inverse_mul_change hG hR, Ring.inverse_inverse hF']
  simp only [mul_assoc, Ring.mul_inverse_cancel_left _ _ hF']
  rfl

variable {N A K : ℝ × ℝ → RealLinearMaps d} {hh : 1 / 5 ≤ H}

/-- **A change of the readings in the two frames is the double turn.**  Let the frame of the
turned reading be the field `N` after that of the reading and a rotation at the doubly turned
points, and let `K` be the coefficient `A` in that frame.  Then the changes by `N` are in the frames
the double turn of the sections and the change for `K`. -/
theorem exists_doubleTurnedConjugation (hG : IsInvertibleGauge H G) (hG' : IsInvertibleGauge H G')
    (he : ∀ x ∈ interior strip, G' x = N x *
      (G (holoMap (doubleTurn H) x) * cornerRotation d n (holoMap (doubleTurn H) x)))
    (hK : ∀ x ∈ interior strip,
      A x * (G (holoMap (doubleTurn H) x) * cornerRotation d n (holoMap (doubleTurn H) x)) =
        G (holoMap (doubleTurn H) x) * cornerRotation d n (holoMap (doubleTurn H) x) * K x)
    (P : RectangleW d hh ≃L[ℝ] RectangleW d hh) (Q : RectangleE d H ≃L[ℝ] RectangleE d H)
    (hP : ∀ η, ∀ x ∈ interior strip,
      Punctured.rep (P η) x = N x (Punctured.rep η (holoMap (doubleTurn H) x)))
    (hQ : ∀ w, ⇑(Q w) =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun x => N x
      (conjAction (A x)
        (changeFactor ({0, H} : Finset ℝ) {0, H} (doubleTurn H) (doubleDeriv H) x)
        (w (holoMap (doubleTurn H) x)))) :
    ∃ Q₁ : RectangleE d H ≃L[ℝ] RectangleE d H,
      (∀ w, ⇑(Q₁ w) =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun x => conjAction (K x)
        (changeFactor ({0, H} : Finset ℝ) {0, H} (doubleTurn H) (doubleDeriv H) x)
        (w (holoMap (doubleTurn H) x))) ∧
      (∀ η, P (gaugeSections hh hG
          (gaugeSections hh (isInvertibleGauge_cornerRotation hh d n) η)) =
        gaugeSections hh hG' (doubleSections hh η)) ∧
      ∀ w, Q (gaugeFields hh hG
          (gaugeFields hh (isInvertibleGauge_cornerRotation hh d n) w)) =
        gaugeFields hh hG' (Q₁ w) := by
  set hR := isInvertibleGauge_cornerRotation hh d n
  have hTc := (isEndShift_doubleTurn (pos_of_fifth_le hh)).mapsTo_interior
  refine ⟨(gaugeFields hh hR).trans ((gaugeFields hh hG).trans
    (Q.trans (gaugeFields hh hG').symm)), fun w => ?_, fun η => ?_, fun w => ?_⟩
  · set u := gaugeFields hh hG (gaugeFields hh hR w) with hu
    show ⇑((gaugeFields hh hG').symm (Q u)) =ᵐ[_] _
    filter_upwards [hQ u, coeFn_gaugeFields hh hG' ((gaugeFields hh hG').symm (Q u)),
      (isWeightChange_doubleTurn (pos_of_fifth_le hh)).ae_comp
        ((coeFn_gaugeFields hh hG (gaugeFields hh hR w)).trans
          ((coeFn_gaugeFields hh hR w).mono fun y hy => congrArg (⇑(G y)) hy)),
      Punctured.ae_mem_interior ({0, H} : Finset ℝ)] with x h₁ h₂ h₃ hx
    rw [ContinuousLinearEquiv.apply_symm_apply, h₁, h₃, he x hx] at h₂
    have hu' := hG'.isUnit x (Punctured.interior_strip_eq_openStrip ▸ hx)
    refine (ContinuousLinearMap.isUnit_iff_bijective.1 hu').1 ?_
    rw [he x hx, ← h₂, mul_apply_eq_comp]
    congr 1
    have e := fun v => DFunLike.congr_fun (hK x hx) v
    simp only [mul_apply_eq_comp] at e ⊢
    simp only [conjAction_apply, map_sub, map_smul, e]
  · refine eq_of_rep_eqOn_interior fun x hx => ?_
    rw [hP _ x hx, rep_gaugeSections hG' _ hx, rep_gaugeSections hG _ (hTc hx)]
    simp only [rep_gaugeSections hR _ (hTc hx),
      rep_doubleSections η (Punctured.interior_strip_subset hx), he x hx]
    rfl
  · exact ((gaugeFields hh hG').apply_symm_apply _).symm

end FloerTheory.RectangleSigns

end

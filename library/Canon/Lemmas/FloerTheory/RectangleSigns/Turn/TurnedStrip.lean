/-
The fields and conjugations of a gauge read through the turn.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.ChartSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.BandPath
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Points
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Rotation
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedFrame
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedPath

/-!
# A gauge read through the turn

A gauge followed by whole turns, read through the turn, makes the structures that the gauge makes
at the dual height, rotated and read at the turned points.  A change between the sections and
between the right-hand sides that is given by the field of the change of charts is in the two
frames the turn, so it carries borders and conjugated operators to their turns.

## Main results

* `FloerTheory.RectangleSigns.gaugedStructure_turned`: the structures at the turned points.
* `FloerTheory.RectangleSigns.exists_turnedConjugation`: **the conjugation in the two frames**.
* `FloerTheory.RectangleSigns.tendsto_scaledTerm_ends`: the limits along the scaling.
-/

open Complex (equivRealProdCLM)
open Set Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.GLUB
open FloerAnalysis.Punctured (puncturedStrip IsFramedStrip cornerPullTerm)
open scoped Real Topology ENNReal ContDiff Manifold

noncomputable section

namespace FloerTheory.RectangleSigns

/-- The ends of rotated angles read through the turn are the angles of the turned quadruple. -/
theorem turnedEnds_rotatedEnds_angles {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X}
    (F : FramedQuadruple (d := d) Ta Tb Tc Td) (x y z v : X) (n : ℤ) :
    turnedEnds (rotatedEnds n (F.angles x y z v n)) = F.turned.angles y z v x n := by
  rw [FramedQuadruple.angles_turned]
  funext j i
  fin_cases j <;> simp [turnedEnds, rotatedEnds, FramedQuadruple.angles, shiftEnd]
  all_goals split <;> simp
  all_goals ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {k : ℝ} {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {f f' : ℝ × ℝ → Fin d → ℂ} {G G' : ℝ × ℝ → RealLinearMaps d} {n : ℤ}

/-- **The structures of a gauge read through the turn** are the rotated structures of the gauge at
the turned point. -/
theorem gaugedStructure_turned (J : RectangleFields S d) (hk : 0 < k) {p : ℝ × ℝ}
    (hp : p ∈ puncturedStrip ({0, k} : Finset ℝ)) (τ : ℝ)
    (hF : IsUnit (fibreDeriv Φ (holoMap (turnStrip k) p, f (holoMap (turnStrip k) p))))
    (hF' : IsUnit (fibreDeriv Φ' (p, f' p))) (hG : IsUnit (G (holoMap (turnStrip k) p)))
    (he : Φ' (p, f' p) = Φ (holoMap (turnStrip k) p, f (holoMap (turnStrip k) p)))
    (hG' : fibreDeriv Φ' (p, f' p) * G' p =
      fibreDeriv Φ (holoMap (turnStrip k) p, f (holoMap (turnStrip k) p)) *
        (G (holoMap (turnStrip k) p) * rotationField d n (holoMap (turnStrip k) p))) :
    gaugedStructure (turnedFamily J) k Φ' f' G' (τ, p) =
      rotatedStructure n (fun y => gaugedStructure J (dualHeight k) Φ f G (τ, y))
        (holoMap (turnStrip k) p) := by
  set y := holoMap (turnStrip k) p
  set R := rotationField d n y
  have hR : IsUnit R := isUnit_zeroRotation n _
  have hRi : zeroRotation d (-n) y.1 = Ring.inverse R := (inverse_zeroRotation n _).symm
  have hy : y ∈ rectangleStrip (dualHeight k) :=
    rectangleStrip_eq (dualHeight k) ▸ mapsTo_turnStrip_puncturedStrip hk hp
  have hp' : p ∈ rectangleStrip k := rectangleStrip_eq k ▸ hp
  have hG'' : G' p = Ring.inverse (fibreDeriv Φ' (p, f' p)) *
      (fibreDeriv Φ (y, f y) * (G y * R)) := by
    rw [← hG', Ring.inverse_mul_cancel_left _ _ hF']
  obtain ⟨L, hL, hL'⟩ : ∃ L : RealLinearMaps d,
      chartA Φ (Scaling.scaledPath (fun _ _ => τ) fun _ => J (dualHeight k, trianglePoint y))
          (y, f y) = Ring.inverse (fibreDeriv Φ (y, f y)) * (L * fibreDeriv Φ (y, f y)) ∧
      chartA Φ' (Scaling.scaledPath (fun _ _ => τ) fun _ => turnedFamily J (k, trianglePoint p))
          (p, f' p) = Ring.inverse (fibreDeriv Φ' (p, f' p)) * (L * fibreDeriv Φ' (p, f' p)) := by
    refine ⟨flatPath (Scaling.scaledPath (fun _ _ => τ) fun _ =>
      J (dualHeight k, trianglePoint y)) y.1 (Φ (y, f y)), ?_, ?_⟩
    · rw [ContinuousLinearMap.ringInverse_eq_inverse]
      rfl
    · rw [ContinuousLinearMap.ringInverse_eq_inverse, ← he, turnedFamily_trianglePoint hk hp]
      rfl
  simp only [gaugedStructure, rotatedStructure, stripStructure_of_mem hy,
    stripStructure_of_mem hp', scaledFrame, hL, hL', hG'', hRi]
  rw [inverse_mul_change hF'.ringInverse (hF.mul (hG.mul hR)),
    inverse_mul_change hF (hG.mul hR), inverse_mul_change hG hR, Ring.inverse_inverse hF']
  simp only [mul_assoc, Ring.mul_inverse_cancel_left _ _ hF']
  rfl

variable {N A K : ℝ × ℝ → RealLinearMaps d} {hk : 1 / 5 ≤ k} {hk' : 1 / 5 ≤ dualHeight k}

/-- **A change of the readings in the two frames is the turn.**  Let the frame at the height be
the field `N` after that at the dual height and a rotation, and let `K` be the coefficient `A` in
that frame.  Then changes of the sections by `N` and of the right-hand sides by `N` after the
factor for `A` are in the frames the turn of the sections and the change for `K`. -/
theorem exists_turnedConjugation (hG : IsInvertibleGauge (dualHeight k) G)
    (hG' : IsInvertibleGauge k G')
    (he : ∀ x ∈ interior strip, G' x = N x *
      (G (holoMap (turnStrip k) x) * rotationField d n (holoMap (turnStrip k) x)))
    (hK : ∀ x ∈ interior strip,
      A x * (G (holoMap (turnStrip k) x) * rotationField d n (holoMap (turnStrip k) x)) =
        G (holoMap (turnStrip k) x) * rotationField d n (holoMap (turnStrip k) x) * K x)
    (P : RectangleW d hk' ≃L[ℝ] RectangleW d hk)
    (Q : RectangleE d (dualHeight k) ≃L[ℝ] RectangleE d k)
    (hP : ∀ η, ∀ x ∈ interior strip,
      Punctured.rep (P η) x = N x (Punctured.rep η (holoMap (turnStrip k) x)))
    (hQ : ∀ w, ⇑(Q w) =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)] fun x => N x
      (conjAction (A x)
        (changeFactor ({0, k} : Finset ℝ) {0, dualHeight k} (turnStrip k) (turnDeriv k) x)
        (w (holoMap (turnStrip k) x)))) :
    ∃ Q₁ : RectangleE d (dualHeight k) ≃L[ℝ] RectangleE d k,
      (∀ w, ⇑(Q₁ w) =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)] fun x => conjAction (K x)
        (changeFactor ({0, k} : Finset ℝ) {0, dualHeight k} (turnStrip k) (turnDeriv k) x)
        (w (holoMap (turnStrip k) x))) ∧
      (∀ η, P (gaugeSections hk' hG
          (gaugeSections hk' (isInvertibleGauge_rotationField (dualHeight k) d n) η)) =
        gaugeSections hk hG' (turnSections hk hk' η)) ∧
      ∀ w, Q (gaugeFields hk' hG
          (gaugeFields hk' (isInvertibleGauge_rotationField (dualHeight k) d n) w)) =
        gaugeFields hk hG' (Q₁ w) := by
  set hR := isInvertibleGauge_rotationField (dualHeight k) d n
  have hTc := fun x (hx : x ∈ interior strip) =>
    (Punctured.interior_strip_eq_openStrip ▸ holoMap_turnStrip_mem (k := k)
      (Punctured.interior_strip_eq_openStrip ▸ hx) : holoMap (turnStrip k) x ∈ interior strip)
  refine ⟨(gaugeFields hk' hR).trans ((gaugeFields hk' hG).trans
    (Q.trans (gaugeFields hk hG').symm)), fun w => ?_, fun η => ?_, fun w => ?_⟩
  · set u := gaugeFields hk' hG (gaugeFields hk' hR w) with hu
    show ⇑((gaugeFields hk hG').symm (Q u)) =ᵐ[_] _
    filter_upwards [hQ u, coeFn_gaugeFields hk hG' ((gaugeFields hk hG').symm (Q u)),
      (isWeightChange_turnStrip (pos_of_fifth_le hk)).ae_comp
        ((coeFn_gaugeFields hk' hG (gaugeFields hk' hR w)).trans
          ((coeFn_gaugeFields hk' hR w).mono fun y hy => congrArg (⇑(G y)) hy)),
      Punctured.ae_mem_interior ({0, k} : Finset ℝ)] with x h₁ h₂ h₃ hx
    rw [ContinuousLinearEquiv.apply_symm_apply, h₁, h₃, he x hx] at h₂
    have hu' := hG'.isUnit x (Punctured.interior_strip_eq_openStrip ▸ hx)
    refine (ContinuousLinearMap.isUnit_iff_bijective.1 hu').1 ?_
    rw [he x hx, ← h₂, mul_apply_eq_comp]
    congr 1
    have e := fun v => DFunLike.congr_fun (hK x hx) v
    simp only [mul_apply_eq_comp] at e ⊢
    simp only [conjAction_apply, map_sub, map_smul, e]
  · refine eq_of_rep_eqOn_interior fun x hx => ?_
    rw [hP _ x hx, rep_gaugeSections hG' _ hx, rep_gaugeSections hG _ (hTc x hx)]
    simp only [rep_gaugeSections hR _ (hTc x hx),
      rep_turnSections η (Punctured.interior_strip_subset hx), he x hx]
    rfl
  · exact ((gaugeFields hk hG').apply_symm_apply _).symm

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- **The limits along the scaling** of a framed strip, uniform in the abscissa. -/
theorem tendsto_scaledTerm_ends {h : ℝ} (hh : 1 / 5 ≤ h) {φ : Fin 4 → Fin d → ℝ}
    {K : ℝ × ℝ × ℝ → RealLinearMaps d} {B : ℝ × ℝ → RealLinearMaps d}
    (hK : IsFramedStrip ({0, h} : Finset ℝ) K B (φ 3) (φ 0) (cornerEnds h φ)) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (j : Fin 4) :
    Tendsto (rectangleEndTerm h (fun y => K (τ, y)) (scaledTerm ({0, h} : Finset ℝ) K B τ) j)
      (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j) (𝓝 (diagI (φ j))) := by
  have hS := isFramedStrip_scaled hK (isSpaced_pair hh) hτ
  obtain ⟨Jt, hJt⟩ := hS.top
  obtain ⟨Jb, hJb⟩ := hS.bot
  obtain ⟨J₀, hJ₀⟩ := hS.corner ⟨0, by simp⟩
  obtain ⟨J₁, hJ₁⟩ := hS.corner ⟨h, by simp⟩
  have hh0 : h ≠ 0 := by linarith
  have hpull : ∀ (c : ℝ) (B : ℝ × ℝ → RealLinearMaps d),
      cornerPullTerm c (scaledFamily K τ) B = cornerPullTerm c (fun q => K (τ, q.2)) B :=
    fun c B => funext fun w => by simp [cornerPullTerm, scaledFamily]
  have h₀ := hJ₀.tendsto_term
  have h₁ := hJ₁.tendsto_term
  rw [hpull] at h₀ h₁
  refine tendsto_principal_prod_of_forall fun s hs => ?_
  fin_cases j
  · simpa [rectangleEndTerm, rectangleEndFilter, diagI] using hJb.tendsto_term s hs
  · simpa [rectangleEndTerm, rectangleEndFilter, cornerEnds, diagI] using h₀ s hs
  · simpa [rectangleEndTerm, rectangleEndFilter, cornerEnds, hh0, diagI] using h₁ s hs
  · simpa [rectangleEndTerm, rectangleEndFilter, diagI] using hJt.tendsto_term s hs

end FloerTheory.RectangleSigns

end

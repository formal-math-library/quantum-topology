/-
The multiplicity of the triangle of the quarter disc at a point inside it.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.CLS.MovingPointDisk
import Canon.Lemmas.FloerAnalysis.Triangle.QuarterTriangle
import Canon.Lemmas.HeegaardFloer.BigonMultiplicity

/-!
# A point inside the quarter disc

Every holomorphic triangle on the quarter disc passes a point inside once, positively.

## Main results

* `FloerTheory.TriangleStepTests.isTriangleMultiplicity_inside`: the multiplicity is one.
-/

open Complex Metric Set Function
open HeegaardFloer HeegaardFloer.PlaneModel HeegaardFloer.ModelDisk
open FloerAnalysis FloerAnalysis.QuarterDisc FloerAnalysis.TriangleModel
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.TriangleStepTests

/-- A point inside the quarter is passed once, positively, by every holomorphic triangle. -/
theorem isTriangleMultiplicity_inside {w : ℂ} (hw : w ∈ openQuarter)
    {ψ : TriangleClass (torus (single realArc)) (torus (single imagArc))
      (torus (single roundArc)) (pt 0) (pt I) (pt 1)}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily ψ) (n : ℤ) :
    IsTriangleMultiplicity w ψ n ↔ n = 1 := by
  have huv := eq_quarterTriangle hu
  obtain ⟨h, rfl, -, -⟩ := hu
  have hq : w ∈ quarter := ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩
  have hlt : toDisc w ∈ ball (0 : ℂ) 1 := (mem_interior_iff hq).2 hw
  have hz : toDisc w ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hlt
  have hd := (differentiableAt_fromDisc hlt).hasDerivAt
  have hd0 : deriv fromDisc (toDisc w) ≠ 0 := by
    intro h0
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt hw.1 hw.2.1 hw.2.2
    rw [← fromDisc_toDisc hq] at hc
    have h1 := (hc.comp (toDisc w) hd).congr_of_eventuallyEq (f₁ := id) (by
      filter_upwards [isOpen_ball.mem_nhds hlt] with z hz
      exact ((fromDisc_mem (ball_subset_closedBall hz)).2).symm)
    rw [h0, mul_zero] at h1
    exact zero_ne_one (h1.unique (hasDerivAt_id _))
  have hM : MovingPoint.IsMovingPoint (id : ℂ → ℂ) univ fromDisc (fun _ : Fin 1 => (0 : ℂ)) 0 u :=
    { isDisc := {
        isOpen := isOpen_univ
        contMDiffOn := contMDiff_id.contMDiffOn
        det_pos := fun z _ => by
          simp [mfderiv_id, ContinuousLinearMap.det]
      }
      continuousOn := continuousOn_fromDisc
      mapsTo := mapsTo_univ _ _
      eq := fun z hz => by
        rw [diskExtension, dif_pos hz, huv, pt]
        congr 1
        funext k
        simp [Subsingleton.elim k 0]
      injective := fun _ _ i j _ => Subsingleton.elim i j }
  have hone := MovingPoint.hasMultiplicity_one hM (mem_ball_zero_iff.1 hlt)
    (fun z hz e => by
      have e' := congrArg toDisc (e : fromDisc z = fromDisc (toDisc w))
      rwa [id, id, (fromDisc_mem hz).2, fromDisc_toDisc hq] at e')
    (fun k hk => absurd (Subsingleton.elim k 0) hk)
    (hd.hasFDerivAt.restrictScalars ℝ) (by
      rw [ModelDisk.det_restrictScalars_toSpanSingleton]
      exact normSq_pos.2 hd0)
  rw [id, fromDisc_toDisc hq] at hone
  have h1 : IsTriangleMultiplicity w (Quot.mk _ ⟨u, h⟩ : TriangleClass (torus (single realArc))
      (torus (single imagArc)) (torus (single roundArc)) (pt 0) (pt I) (pt 1)) 1 :=
    ⟨u, h, rfl, hone⟩
  refine ⟨fun hn => isTriangleMultiplicity_unique ?_ hn h1, fun e => e ▸ h1⟩
  exact fun _ => ⟨fun e => hw.2.2.ne' e.1, fun e => hw.2.1.ne' e.1, fun e => hw.1.ne e.1⟩

end FloerTheory.TriangleStepTests

end

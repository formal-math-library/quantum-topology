/-
The double turn of a rectangle in the coordinates of its strip.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Change
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Points

/-!
# The double turn

The turn of the dual height after the turn of a height maps the strip of that height onto itself.
On the half plane it is `e ↦ a (e - 1) / (e - a)` with `a = e^{-π H}`, an involution that exchanges
the two punctures and the two infinite ends.  It needs no bound on the dual height.

## Main definitions

* `FloerTheory.RectangleSigns.doubleTurn`, `FloerTheory.RectangleSigns.doubleDeriv`: the double turn
  and its derivative.

## Main results

* `FloerTheory.RectangleSigns.doubleTurn_doubleTurn`: it is an involution.
* `FloerTheory.RectangleSigns.cornerExp_zero_doubleTurn`: the double turn on the half plane.
* `FloerTheory.RectangleSigns.isWeightChange_doubleTurn`: it keeps the weight.
* `FloerTheory.RectangleSigns.stripForm_turnPair_twice`: the rectangle turned twice at a point.
-/

open Complex Set Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Punctured
open scoped Real Manifold

noncomputable section

namespace FloerTheory.RectangleSigns

/-- The double turn of the strip of the height `H` onto itself. -/
def doubleTurn (H : ℝ) (z : ℂ) : ℂ :=
  turnStrip (dualHeight H) (turnStrip H z)

/-- The derivative of the double turn. -/
def doubleDeriv (H : ℝ) (z : ℂ) : ℂ :=
  turnDeriv (dualHeight H) (turnStrip H z) * turnDeriv H z

variable {H : ℝ} {z : ℂ}

/-- The double turn keeps the open strip. -/
theorem mapsTo_doubleTurn : MapsTo (doubleTurn H) complexStrip complexStrip := fun _ hz =>
  mapsTo_turnStrip (mapsTo_turnStrip hz)

/-- The derivative of the double turn. -/
theorem hasDerivAt_doubleTurn (hz : z ∈ complexStrip) :
    HasDerivAt (doubleTurn H) (doubleDeriv H z) z :=
  (hasDerivAt_turnStrip (mapsTo_turnStrip hz)).comp z (hasDerivAt_turnStrip hz)

/-- **The double turn is an involution.** -/
theorem doubleTurn_doubleTurn (hH : 0 < H) :
    LeftInvOn (doubleTurn H) (doubleTurn H) complexStrip := fun z hz => by
  have h := turnBack_eq_three hH (mapsTo_turnStrip (k := H) hz)
  rw [turnBack_turnStrip hz] at h
  exact h.symm

/-- It is a biholomorphism of the open strip, its own inverse. -/
theorem isStripAut_doubleTurn (hH : 0 < H) :
    IsStripAut (doubleTurn H) (doubleDeriv H) (doubleTurn H) :=
  ⟨fun _ => hasDerivAt_doubleTurn,
    fun _ hz => (hasDerivAt_doubleTurn hz).differentiableAt.differentiableWithinAt,
    mapsTo_doubleTurn, mapsTo_doubleTurn, doubleTurn_doubleTurn hH, doubleTurn_doubleTurn hH⟩

/-- **The double turn on the half plane.** -/
theorem cornerExp_zero_doubleTurn (hH : 0 < H) (hz : z ∈ complexStrip) :
    cornerExp 0 (doubleTurn H z) = (Real.exp (-(π * H)) : ℂ) * (cornerExp 0 z - 1) /
      (cornerExp 0 z - (Real.exp (-(π * H)) : ℂ)) := by
  have h₀ := cornerExp_zero_turnStrip_eq_div (k := H) hz
  rw [doubleTurn, cornerExp_zero_turnStrip_eq_div (mapsTo_turnStrip hz), h₀,
    exp_neg_dualHeight hH, ofReal_sub, ofReal_one]
  have he : cornerExp 0 z ≠ 0 := Complex.exp_ne_zero _
  have hd : (1 : ℂ) - (Real.exp (-(π * H)) : ℂ) / cornerExp 0 z ≠ 0 := by
    rw [← h₀]
    exact Complex.exp_ne_zero _
  have hd' : cornerExp 0 z - (Real.exp (-(π * H)) : ℂ) ≠ 0 := fun e => hd (by
    rw [← sub_eq_zero.1 e, div_self he, sub_self])
  generalize (Real.exp (-(π * H)) : ℂ) = a at hd hd' ⊢
  generalize cornerExp 0 z = e at he hd hd' ⊢
  rw [one_sub_div he, div_div_eq_mul_div, one_sub_div hd']
  ring

/-- The turn of the dual height, read back to the height. -/
theorem isWeightChange_turnStrip_dual (hH : 0 < H) :
    IsWeightChange ({0, dualHeight H} : Finset ℝ) {0, H} (turnStrip (dualHeight H))
      (turnDeriv (dualHeight H)) := by
  have h := isWeightChange_turnStrip (dualHeight_pos hH)
  rwa [dualHeight_dualHeight hH] at h

/-- **The double turn keeps the weight.** -/
theorem isWeightChange_doubleTurn (hH : 0 < H) :
    IsWeightChange ({0, H} : Finset ℝ) {0, H} (doubleTurn H) (doubleDeriv H) :=
  (isWeightChange_turnStrip hH).comp (isWeightChange_turnStrip_dual hH)

/-- On pairs the double turn is the turn of the dual height after the turn. -/
theorem holoMap_doubleTurn (H : ℝ) (x : ℝ × ℝ) :
    holoMap (doubleTurn H) x = holoMap (turnStrip (dualHeight H)) (holoMap (turnStrip H) x) := by
  simp only [holoMap, doubleTurn, ContinuousLinearEquiv.symm_apply_apply]

/-- **The double turn keeps the strip without the punctures.** -/
theorem mapsTo_doubleTurn_puncturedStrip (hH : 0 < H) :
    MapsTo (holoMap (doubleTurn H)) (puncturedStrip ({0, H} : Finset ℝ))
      (puncturedStrip ({0, H} : Finset ℝ)) := fun x hx => by
  have h := mapsTo_turnStrip_puncturedStrip (dualHeight_pos hH)
    (mapsTo_turnStrip_puncturedStrip hH hx)
  rw [dualHeight_dualHeight hH] at h
  rwa [holoMap_doubleTurn]

/-- It is continuous there. -/
theorem continuousOn_holoMap_doubleTurn (hH : 0 < H) :
    ContinuousOn (holoMap (doubleTurn H)) (puncturedStrip ({0, H} : Finset ℝ)) :=
  ((continuousOn_holoMap_turnStrip (dualHeight H)).comp (continuousOn_holoMap_turnStrip H)
    (mapsTo_turnStrip_puncturedStrip hH)).congr fun x _ => holoMap_doubleTurn H x

/-- It carries edge points to edge points. -/
theorem doubleTurn_edge (H : ℝ) {x : ℝ × ℝ} (he : x.1 = 0 ∨ x.1 = 1) :
    (holoMap (doubleTurn H) x).1 = 0 ∨ (holoMap (doubleTurn H) x).1 = 1 := by
  rw [holoMap_doubleTurn]
  exact turnStrip_edge _ (turnStrip_edge H he)

variable {x : ℝ × ℝ} {X : Type*} [TopologicalSpace X]

/-- Two turns keep the height. -/
theorem fst_turnPair_twice {q : ℝ × C(closedBall (0 : ℂ) 1, X)} (hH : 0 < q.1) :
    (turnPair (turnPair q)).1 = q.1 :=
  dualHeight_dualHeight hH

/-- **The rectangle turned twice at a point** is the rectangle at the doubly turned point. -/
theorem stripForm_turnPair_twice {q : ℝ × C(closedBall (0 : ℂ) 1, X)} (hH : 0 < H) (hq : q.1 = H)
    (hx : x ∈ puncturedStrip ({0, H} : Finset ℝ)) :
    stripForm (turnPair (turnPair q)).2 x = stripForm q.2 (holoMap (doubleTurn H) x) := by
  rw [stripForm_turnPair (q := turnPair q) hH (congrArg dualHeight hq) hx,
    stripForm_turnPair (dualHeight_pos hH) (hq.trans (dualHeight_dualHeight hH).symm)
      (mapsTo_turnStrip_puncturedStrip hH hx), holoMap_doubleTurn]

/-- **The family turned twice at a point** is the family at the doubly turned point. -/
theorem turnedFamily_twice_trianglePoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X]
    {J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, E) q →L[ℝ] TangentSpace 𝓘(ℝ, E) q} (hH : 0 < H)
    (hx : x ∈ puncturedStrip ({0, H} : Finset ℝ)) :
    turnedFamily (turnedFamily J) (H, trianglePoint x) =
      J (H, trianglePoint (holoMap (doubleTurn H) x)) := by
  rw [turnedFamily_trianglePoint (J := turnedFamily J) hH hx,
    turnedFamily_trianglePoint (dualHeight_pos hH) (mapsTo_turnStrip_puncturedStrip hH hx),
    dualHeight_dualHeight hH, holoMap_doubleTurn]

end FloerTheory.RectangleSigns

end

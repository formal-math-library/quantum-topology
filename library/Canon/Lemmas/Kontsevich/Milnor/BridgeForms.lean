/-
Signs, positions, slopes and chord forms of the points of a tangle on the edges of a string
picture.
-/
import Canon.Lemmas.Kontsevich.Milnor.BridgeArcs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Signs and forms of the chords of a tangle in terms of a string picture

Let the string picture `M` present the tangle `T` with the arcs `(a e, b e)`.  On the open arc of
an edge the height has no critical point, so by the inverse function theorem the parameter of
the point of the edge is a smooth function of the height, and so is the position of the edge.
At a height `t` of the edge `e`, the point of the tangle on the arc of `e` has the sign of the
direction of `e`, the position `M.pos e t` and the slope `deriv (M.pos e) t`.  Hence the signed
form of the chord of two edges at a common height is the product of the signs of the edges and
of the form of the pair of edges in the picture.

## Main statements

* `StringPicture.PresentsBy.contDiffAt_edgeParam`, `StringPicture.PresentsBy.contDiffOn_pos`: the
  parameter of the point of an edge and the position of an edge are smooth functions of the
  height.
* `StringPicture.PresentsBy.sign_edgePoint`, `StringPicture.PresentsBy.planar_edgePoint`,
  `StringPicture.PresentsBy.slope_edgePoint`: the sign, the position and the slope of the point
  of an edge.
* `StringPicture.PresentsBy.sign_mul_sign_mul_chordForm_edgePoint`: the signed form of the chord
  of two edges.
-/

open scoped ContDiff

open Set

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance

variable {m : ℕ}

namespace StringPicture.PresentsBy

variable {M : StringPicture m} {T : TangleB m 0} {a b : Fin M.c → ℝ}

/-! ### The point of an edge depends smoothly on the height -/

/-- The height along a string has a strict derivative at every parameter. -/
theorem hasStrictDerivAt_arcHeight (T : TangleB m 0) (i : Fin m) (x : ℝ) :
    HasStrictDerivAt (T.arcHeight i) (deriv (T.arcHeight i) x) x :=
  (TangleB.contDiff_arcHeight T i).contDiffAt.hasStrictDerivAt (by simp)

/-- Near the point of an edge at one of its heights, the parameter of the point of the edge is a
left inverse of the height. -/
theorem eventually_edgeParam_arcHeight (hP : M.PresentsBy T a b) {e : Fin M.c} {t : ℝ}
    (ht : M.Alive e t) :
    ∀ᶠ x in nhds (edgeParam M T a b e t),
      edgeParam M T a b e (T.arcHeight (M.strand e) x) = x := by
  have hx : edgeParam M T a b e t ∈ Ioo (a e) (b e) := hP.edgeParam_mem ht
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hP.edgeParam_arcHeight hy

/-- The parameter of the point of an edge is a smooth function of the height at every height of
the edge. -/
theorem contDiffAt_edgeParam (hP : M.PresentsBy T a b) {e : Fin M.c} {t : ℝ}
    (ht : M.Alive e t) : ContDiffAt ℝ ∞ (edgeParam M T a b e) t := by
  have h0 : deriv (T.arcHeight (M.strand e)) (edgeParam M T a b e t) ≠ 0 :=
    hP.deriv_ne e _ (hP.edgeParam_mem ht)
  have hcd : ContDiffAt ℝ ∞ (T.arcHeight (M.strand e)) (edgeParam M T a b e t) :=
    (TangleB.contDiff_arcHeight T (M.strand e)).contDiffAt
  have hfd : HasFDerivAt (T.arcHeight (M.strand e))
      ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h0) : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ)
      (edgeParam M T a b e t) :=
    ((hasStrictDerivAt_arcHeight T (M.strand e) (edgeParam M T a b e t)).hasStrictFDerivAt_equiv
      h0).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h := (hcd.to_localInverse hfd hn).congr_of_eventuallyEq
    ((hcd.hasStrictFDerivAt' hfd hn).localInverse_unique (hP.eventually_edgeParam_arcHeight ht))
  rwa [hP.arcHeight_edgeParam ht] at h

/-- The position of an edge of a string picture that presents a tangle is a smooth function of
the height. -/
theorem contDiffOn_pos (hP : M.PresentsBy T a b) (e : Fin M.c) :
    ContDiffOn ℝ ∞ (M.pos e) (Ioo (M.lo e) (M.hi e)) := by
  have h1 : ContDiffOn ℝ ∞ (edgeParam M T a b e) (Ioo (M.lo e) (M.hi e)) :=
    fun _ ht => (hP.contDiffAt_edgeParam ⟨ht.1, ht.2⟩).contDiffWithinAt
  refine ((TangleB.contDiff_planar T (M.strand e)).comp_contDiffOn h1).congr fun t ht => ?_
  have hta : M.Alive e t := ⟨ht.1, ht.2⟩
  have h := hP.pos e _ (hP.edgeParam_mem hta)
  rwa [hP.arcHeight_edgeParam hta] at h

/-! ### Sign, position and slope of the point of an edge -/

/-- The sign of the point of an edge at one of its heights is the direction of the edge. -/
theorem sign_edgePoint (hP : M.PresentsBy T a b) {e : Fin M.c} {t : ℝ} (ht : M.Alive e t) :
    stringLinkIntegral.sign T (edgePoint M T a b e t) = M.dir e := by
  rw [stringLinkIntegral.sign, StringPicture.dir]
  change (if deriv (T.arcHeight (M.strand e)) (edgeParam M T a b e t) < 0 then (-1 : ℂ) else 1) = _
  cases he : M.up e
  · simp [hP.deriv_arcHeight_neg he (hP.edgeParam_mem ht)]
  · simp [(hP.deriv_arcHeight_pos he (hP.edgeParam_mem ht)).le]

/-- The complex coordinate of the point of an edge at one of its heights is the position of the
edge at that height. -/
theorem planar_edgePoint (hP : M.PresentsBy T a b) {e : Fin M.c} {t : ℝ} (ht : M.Alive e t) :
    stringLinkIntegral.planar T (edgePoint M T a b e t).1 (edgePoint M T a b e t).2 =
      M.pos e t := by
  change stringLinkIntegral.planar T (M.strand e) (edgeParam M T a b e t) = _
  rw [← hP.pos e _ (hP.edgeParam_mem ht), hP.arcHeight_edgeParam ht]

/-- The slope of the tangle at the point of an edge at one of its heights is the derivative of
the position of the edge at that height. -/
theorem slope_edgePoint (hP : M.PresentsBy T a b) {e : Fin M.c} {t : ℝ} (ht : M.Alive e t) :
    stringLinkIntegral.slope T (edgePoint M T a b e t) = deriv (M.pos e) t := by
  have hx : edgeParam M T a b e t ∈ Ioo (a e) (b e) := hP.edgeParam_mem ht
  have hxt : T.arcHeight (M.strand e) (edgeParam M T a b e t) = t := hP.arcHeight_edgeParam ht
  have h0 : deriv (T.arcHeight (M.strand e)) (edgeParam M T a b e t) ≠ 0 := hP.deriv_ne e _ hx
  have hpos : DifferentiableAt ℝ (M.pos e) (T.arcHeight (M.strand e) (edgeParam M T a b e t)) := by
    rw [hxt]
    exact ((hP.contDiffOn_pos e).contDiffAt (Ioo_mem_nhds ht.1 ht.2)).differentiableAt (by simp)
  have hh : DifferentiableAt ℝ (T.arcHeight (M.strand e)) (edgeParam M T a b e t) :=
    ((TangleB.contDiff_arcHeight T (M.strand e)).differentiable (by simp)).differentiableAt
  have h2 : deriv (stringLinkIntegral.planar T (M.strand e)) (edgeParam M T a b e t) =
      deriv (T.arcHeight (M.strand e)) (edgeParam M T a b e t) • deriv (M.pos e) t := by
    have he : stringLinkIntegral.planar T (M.strand e) =ᶠ[nhds (edgeParam M T a b e t)]
        M.pos e ∘ T.arcHeight (M.strand e) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact (hP.pos e y hy).symm
    rw [he.deriv_eq, deriv.scomp _ hpos hh, hxt]
  change deriv (stringLinkIntegral.planar T (M.strand e)) (edgeParam M T a b e t) /
    deriv (T.arcHeight (M.strand e)) (edgeParam M T a b e t) = _
  rw [h2, Complex.real_smul, mul_div_cancel_left₀ _ (by exact_mod_cast h0)]

/-- The signed form of the chord joining the points of two edges is the signed form of the pair
of edges in the picture. -/
theorem sign_mul_sign_mul_chordForm_edgePoint (hP : M.PresentsBy T a b)
    {e f : Fin M.c} {t : ℝ} (he : M.Alive e t) (hf : M.Alive f t) :
    stringLinkIntegral.sign T (edgePoint M T a b e t) *
        stringLinkIntegral.sign T (edgePoint M T a b f t) *
        stringLinkIntegral.chordForm T (edgePoint M T a b e t, edgePoint M T a b f t) =
      (M.dir e * M.dir f) * M.form (e, f) t := by
  simp only [stringLinkIntegral.chordForm, Picture.form, hP.sign_edgePoint he,
    hP.sign_edgePoint hf, hP.planar_edgePoint he, hP.planar_edgePoint hf, hP.slope_edgePoint he,
    hP.slope_edgePoint hf]

end StringPicture.PresentsBy

end Milnor

end Kontsevich

end

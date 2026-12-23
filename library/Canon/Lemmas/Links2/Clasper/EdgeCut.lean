/-
The picture of two clasped leaves with their edges.
-/
import Canon.Lemmas.Clasper.HexLattice
import Canon.Lemmas.Clasper.PlaneShear

/-!
# Two clasped leaves

When an edge of a clasper is cut, its two halves end in leaves that are clasped like the components
of a Hopf link.  In the model `ℝ × ℂ`, whose points are a height and a point of the plane, both
leaves are copies of the standard leaf.  One of them has its edge on the right and is stretched to
the left, where it is tilted about the real axis; a half turn about the vertical axis carries it to
the other one.

## Main definitions

* `Published2.GraphClasper.clasped b`: the embeddings of the standard leaf and its edge.
* `Published2.GraphClasper.longBand`: the edge before it is cut.
* `Published2.GraphClasper.cutBox`, `Published2.GraphClasper.innerBox`: the box that contains the
  picture, and its part between the ends of the edge.

## Main results

* `Published2.GraphClasper.contDiff_clasped`, `Published2.GraphClasper.injective_clasped`,
  `Published2.GraphClasper.preserves_clasped`: the embeddings are smooth and preserve the
  orientation.
-/

open Clasper Real
open scoped Manifold ContDiff

noncomputable section

namespace Published2.GraphClasper

/-- The embedding of the standard leaf, with its edge, as one of **two clasped leaves**.  For `true`
the half plane `Re ζ ≥ 1 / 2` moves by `4` to the right, and the half plane `Re ζ ≤ -1 / 2` stays in
place and is tilted about the real axis, so that the points with positive imaginary part sink; the
strip between them is stretched.  For `false` the half turn about the vertical axis follows. -/
def clasped (b : Bool) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 - (1 - smoothTransition (p.2.re + 1 / 2)) * p.2.im,
    (if b then 1 else -1) * (p.2 + 4 * smoothTransition (p.2.re + 1 / 2)))

/-- The edge that is cut: the rectangle `|Re ζ| ≤ 36 / 5`, `|Im ζ| ≤ 21 / 10` in the plane of height
`0`. -/
def longBand : Set (ℝ × ℂ) := {p | p.1 = 0 ∧ |p.2.re| ≤ 36 / 5 ∧ |p.2.im| ≤ 21 / 10}

/-- The open box `|h| < 3`, `|Re ζ| < 8`, `|Im ζ| < 3` around the edge that is cut. -/
def cutBox : Set (ℝ × ℂ) := {p | |p.1| < 3 ∧ |p.2.re| < 8 ∧ |p.2.im| < 3}

/-- The part of the box `cutBox` between the two ends `|Re ζ| = 36 / 5` of the edge. -/
def innerBox : Set (ℝ × ℂ) := {p ∈ cutBox | |p.2.re| < 36 / 5}

/-- The change of the heights by a function of the point of the plane. -/
private def tilt (f : ℂ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ := (p.1 + f p.2, p.2)

/-- A change of the heights by a smooth function preserves the orientation. -/
private theorem preserves_tilt {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    stdOr.Preserves stdOr (tilt f) := fun p => by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => q + (f q.2) • ((1 : ℝ), (0 : ℂ)))
      (ContinuousLinearMap.id ℝ (ℝ × ℂ) + ((fderiv ℝ f p.2).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight ((1 : ℝ), (0 : ℂ))) p :=
    (hasFDerivAt_id p).add ((((hf.differentiable (by simp) p.2).hasFDerivAt).comp p
      hasFDerivAt_snd).smul_const _)
  have h2 : tilt f = fun q : ℝ × ℂ => q + (f q.2) • ((1 : ℝ), (0 : ℂ)) := by
    funext q
    refine Prod.ext ?_ ?_ <;> simp [tilt]
  rw [h2, h1.fderiv, det_id_add_smulRight]
  simp

/-- The map that moves every point of the plane in the real direction, by a function of its real
part. -/
def stretch (f : ℝ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ := (p.1, p.2 + f p.2.re)

section Stretch

variable {f : ℝ → ℝ}

private theorem stretch_eq_shearAlong (f : ℝ → ℝ) :
    stretch f = shearAlong (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
      fun x => ((0 : ℝ), (f x : ℂ)) := by
  funext p
  refine Prod.ext ?_ ?_ <;> simp [stretch, shearAlong]

private theorem contDiff_stretch_curve (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => ((0 : ℝ), (f x : ℂ)) :=
  contDiff_const.prodMk (Complex.ofRealCLM.contDiff.comp hf)

/-- A stretch by a smooth function is smooth. -/
theorem contDiff_stretch (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (stretch f) := by
  rw [stretch_eq_shearAlong]
  exact contDiff_shearAlong (contDiff_stretch_curve hf)

/-- A stretch by an increasing function is injective. -/
theorem injective_stretch (hf : Monotone f) : Function.Injective (stretch f) := fun p q h => by
  have h0 : p.1 = q.1 := (Prod.ext_iff.1 h).1
  have h1 : p.2 + f p.2.re = q.2 + f q.2.re := (Prod.ext_iff.1 h).2
  have h2 : p.2.re = q.2.re := by
    have h3 : p.2.re + f p.2.re = q.2.re + f q.2.re := by simpa using congrArg Complex.re h1
    rcases lt_trichotomy p.2.re q.2.re with h4 | h4 | h4
    · exact absurd h3 (add_lt_add_of_lt_of_le h4 (hf h4.le)).ne
    · exact h4
    · exact absurd h3 (add_lt_add_of_lt_of_le h4 (hf h4.le)).ne'
  rw [h2] at h1
  exact Prod.ext h0 (add_right_cancel h1)

/-- A stretch by an increasing smooth function preserves the orientation. -/
theorem preserves_stretch (hf : ContDiff ℝ ∞ f) (hm : Monotone f) :
    stdOr.Preserves stdOr (stretch f) := fun p => by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have h1 :
      HasDerivAt (fun x => ((0 : ℝ), (f x : ℂ))) ((0 : ℝ), ((deriv f p.2.re : ℝ) : ℂ)) p.2.re :=
    (hasDerivAt_const _ _).prodMk ((hf.differentiable (by simp) _).hasDerivAt.ofReal_comp)
  rw [stretch_eq_shearAlong, (hasFDerivAt_shearAlong (contDiff_stretch_curve hf) p).fderiv,
    det_id_add_smulRight]
  have h2 : (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p = p.2.re := rfl
  rw [h2, h1.deriv]
  exact add_pos_of_pos_of_nonneg one_pos hm.deriv_nonneg

end Stretch

private theorem contDiff_step : ContDiff ℝ ∞ fun x : ℝ => smoothTransition (x + 1 / 2) :=
  smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)

private theorem monotone_step : Monotone fun x : ℝ => 4 * smoothTransition (x + 1 / 2) :=
  fun _ _ h =>
    mul_le_mul_of_nonneg_left (smoothTransition.monotone (add_le_add_left h _)) (by norm_num)

private theorem contDiff_lift :
    ContDiff ℝ ∞ fun ζ : ℂ => -((1 - smoothTransition (ζ.re + 1 / 2)) * ζ.im) :=
  ((contDiff_const.sub (contDiff_step.comp Complex.reCLM.contDiff)).mul
    Complex.imCLM.contDiff).neg

/-- The embedding as a clasped leaf is a change of the heights, followed by a stretch and a
rotation. -/
private theorem clasped_eq (b : Bool) : clasped b = rigidChart (if b then 1 else -1) 0 ∘
    stretch (fun x => 4 * smoothTransition (x + 1 / 2)) ∘
      tilt fun ζ => -((1 - smoothTransition (ζ.re + 1 / 2)) * ζ.im) := by
  funext p
  refine Prod.ext ?_ ?_ <;> simp [clasped, rigidChart, stretch, tilt, sub_eq_add_neg]

private theorem sign_ne_zero (b : Bool) : (if b then 1 else -1 : ℂ) ≠ 0 := by
  cases b <;> simp

private theorem contDiff_tilt {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (tilt f) :=
  (contDiff_fst.add (hf.comp contDiff_snd)).prodMk contDiff_snd

/-- The embedding of the standard leaf as a clasped leaf is smooth. -/
theorem contDiff_clasped (b : Bool) : ContDiff ℝ ∞ (clasped b) := by
  rw [clasped_eq]
  exact (contDiff_rigidChart _ _).comp ((contDiff_stretch (contDiff_const.mul contDiff_step)).comp
    (contDiff_tilt contDiff_lift))

/-- The embedding of the standard leaf as a clasped leaf is injective. -/
theorem injective_clasped (b : Bool) : Function.Injective (clasped b) := by
  rw [clasped_eq]
  refine (rigidChart_injective (sign_ne_zero b) _).comp ((injective_stretch monotone_step).comp
    fun p q h => ?_)
  have h2 : p.2 = q.2 := (Prod.ext_iff.1 h).2
  have h1 := (Prod.ext_iff.1 h).1
  simp only [tilt, h2] at h1
  exact Prod.ext (add_right_cancel h1) h2

/-- The embedding of the standard leaf as a clasped leaf preserves the orientation. -/
theorem preserves_clasped (b : Bool) : stdOr.Preserves stdOr (clasped b) := fun p => by
  rw [clasped_eq]
  have h1 := contDiff_tilt contDiff_lift
  have h2 := contDiff_stretch (f := fun x => 4 * smoothTransition (x + 1 / 2))
    (contDiff_const.mul contDiff_step)
  exact (preservesAt_rigidChart (sign_ne_zero b) _ _).comp
    (((preserves_stretch (contDiff_const.mul contDiff_step) monotone_step) _).comp
      (preserves_tilt contDiff_lift p) (h2.contMDiff.mdifferentiableAt (by simp))
      (h1.contMDiff.mdifferentiableAt (by simp)))
    ((contDiff_rigidChart _ _).contMDiff.mdifferentiableAt (by simp))
    ((h2.comp h1).contMDiff.mdifferentiableAt (by simp))

end Published2.GraphClasper

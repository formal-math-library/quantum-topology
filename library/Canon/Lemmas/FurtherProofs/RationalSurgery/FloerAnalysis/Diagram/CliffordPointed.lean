/-
The standard diagram of genus one on the Clifford torus as an abstract pointed diagram.
-/
import Canon.Lemmas.HeegaardFloer.CliffordFrame
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diagram.GenusOneDiagrams
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.CliffordKnotDiagram

/-!
# The Clifford diagram of the three-sphere and of a round unknot

The torus of two angles `(x, y)` maps onto the Clifford torus by `(u, v) ↦ (u, v) / √2`.  Under
this map the meridian `y = π`, the longitude `x = π` and the points `w = (0, -π / 2)` and
`z = (π / 2, 0)` go to the standard doubly pointed diagram of the round unknot through the two
image points.

## Main results

* `FloerAnalysis.CliffordDiagram.diagram`: the pointed diagram on the torus of two angles.
* `FloerAnalysis.CliffordDiagram.isComplexHeegaardDiagram`: its image is a diagram of the sphere.
* `FloerAnalysis.CliffordDiagram.isKnotDiagram`: with `z` it is a diagram of the round unknot.
-/

open scoped Manifold ContDiff Real Topology
open Set Metric HeegaardFloer

namespace FurtherProofs.RationalSurgery.FloerAnalysis.CliffordDiagram

open _root_.FloerAnalysis
open TorusCircles

/-- The unit sphere of `ℝ⁴`. -/
@[reducible] def Sphere : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The torus of two angles as the Clifford torus. -/
noncomputable def inclusion (p : AngleTorus) : Sphere :=
  Manifold3.cliffordLower p.2 p.1

/-- The meridian and the longitude through the angle `π`, with the basepoint `(0, -π / 2)`. -/
@[reducible] noncomputable def diagram : PointedDiagram :=
  GenusOneDiagrams.crossDiagram π GenusOneDiagrams.exp_pi_ne_one

/-- The second basepoint, `(π / 2, 0)`. -/
@[reducible] noncomputable def zPoint : AngleTorus :=
  GenusOneDiagrams.secondPoint

/-- The real and imaginary part of the half turn. -/
theorem coe_exp_pi :
    ((Circle.exp π : Circle) : ℂ).re = -1 ∧ ((Circle.exp π : Circle) : ℂ).im = 0 :=
  ⟨by simp [Circle.coe_exp], by simp [Circle.coe_exp]⟩

/-- The image of the lower circle, in coordinates. -/
theorem coe_inclusion_lower (i : Fin 1) (u : Circle) :
    (inclusion (diagram.lower i u) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0] := by
  refine (Manifold3.coe_cliffordLower (Circle.exp π) u).trans ?_
  rw [coe_exp_pi.1, coe_exp_pi.2, zero_div]

/-- The image of the upper circle, in coordinates. -/
theorem coe_inclusion_upper (j : Fin 1) (u : Circle) :
    (inclusion (diagram.upper j u) : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2] := by
  refine (Manifold3.coe_cliffordLower u (Circle.exp π)).trans ?_
  rw [coe_exp_pi.1, coe_exp_pi.2, zero_div]

/-- The image of `w`, in coordinates. -/
theorem coe_inclusion_w (m : Fin 1) :
    (inclusion (diagram.w m) : EuclideanSpace ℝ (Fin 4)) = !₂[1 / √2, 0, 0, -1 / √2] := by
  refine (Manifold3.coe_cliffordLower (Circle.exp (-(π / 2))) 1).trans ?_
  simp [Circle.coe_exp]

/-- The image of `z`, in coordinates. -/
theorem coe_inclusion_zPoint :
    (inclusion zPoint : EuclideanSpace ℝ (Fin 4)) = !₂[0, 1 / √2, 1 / √2, 0] := by
  refine (Manifold3.coe_cliffordLower 1 (Circle.exp (π / 2))).trans ?_
  simp [Circle.coe_exp]

/-- The lower solid torus. -/
@[reducible] def lowerBody : Set Sphere :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
    (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}

/-- The upper solid torus. -/
@[reducible] def upperBody : Set Sphere :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
    (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}

/-- With `z` the image is a doubly pointed diagram of the round unknot, which leaves the lower
solid torus at `w`. -/
theorem isKnotDiagram :
    Manifold3.IsKnotDiagram 1 1 lowerBody upperBody (fun i => inclusion ∘ diagram.lower i)
      (fun i => inclusion ∘ diagram.upper i) (inclusion ∘ diagram.w)
      (inclusion ∘ fun _ : Fin 1 => zPoint) Knot.cliffordUnknot := by
  have e : ∀ p : AngleTorus, (inclusion ∘ fun _ : Fin 1 => p) = ![inclusion p] := fun p =>
    funext fun i => by rw [Subsingleton.elim i 0]; rfl
  rw [show diagram.w = fun _ : Fin 1 => diagram.w 0 from rfl, e, e]
  exact Manifold3.isKnotDiagram_cliffordUnknot coe_inclusion_lower coe_inclusion_upper
    (coe_inclusion_w 0) coe_inclusion_zPoint

/-- The image is a pointed diagram in general position of the three-sphere with a complex
structure. -/
theorem isComplexHeegaardDiagram :
    IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 lowerBody upperBody
      (fun i => inclusion ∘ diagram.lower i) (fun i => inclusion ∘ diagram.upper i)
      (inclusion ∘ diagram.w) inclusion := by
  have hι : ∀ u v : Circle, (inclusion (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (v : ℂ).re / √2, (v : ℂ).im / √2] := fun u v =>
    Manifold3.coe_cliffordLower v u
  obtain ⟨hemb, hrange⟩ := isEmbedding_and_range_of_coe_eq hι
  have hs := AngleTorus.contMDiff_and_injective_mfderiv_of_coe_eq hι
  have hd := isKnotDiagram.isPointed.1
  refine ⟨hd, ⟨hd.isHeegaardSplitting, hemb, hs.1, hs.2, hrange,
      fun c c' s t ε hv hv' hc => pos_of_isHeegaardCrossing_clifford hι hv hv' hc⟩,
    fun i => SmoothEmbedding.isSmoothEmbedding_comp_circle hs.1 hs.2
      (fun _ => rfl) (hd.lower_isEmbedding i).injective
      (AngleTorus.contMDiff_fst _) fun s => ?_,
    fun i => SmoothEmbedding.isSmoothEmbedding_comp_circle hs.1 hs.2
      (fun _ => rfl) (hd.upper_isEmbedding i).injective
      (AngleTorus.contMDiff_snd _) fun t => ?_,
    fun i j s t hst => ?_⟩
  · exact (AngleTorus.deriv_chartAt_fst _ s).trans_ne one_ne_zero
  · exact (AngleTorus.deriv_chartAt_snd _ t).trans_ne Complex.I_ne_zero
  · have hst' := hemb.injective hst
    obtain rfl : s = Circle.exp π := congrArg Prod.fst hst'
    obtain rfl : t = Circle.exp π := (congrArg Prod.snd hst').symm
    exact ⟨1, isHeegaardCrossing_clifford_exp_pi (coe_inclusion_lower i) (coe_inclusion_upper j)⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.CliffordDiagram

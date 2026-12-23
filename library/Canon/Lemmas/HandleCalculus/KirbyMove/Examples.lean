/-
Witnesses for the moves of the Kirby calculus.
-/
import Canon.Kirby.HandleSlide
import Canon.Lemmas.HandleCalculus.KirbyDiagram.Basic
import Canon.Lemmas.Kirby.FlatDisc
import Canon.Lemmas.Kirby.HopfLinking
import Canon.Lemmas.Kirby.HopfSlide
import Canon.Lemmas.Kirby.SplitUnknotSphere
import Canon.Lemmas.Knot.SphereCable

/-!
# Diagrams on which the moves are tried

The complex Hopf link with a dot on the first circle and the same link after the second circle
has been slid over the first; the Hopf link of space with a dot on the first circle, whose flat
disc the second circle meets once; the round unknot.

* `HandleCalculus.MoveWitness.dotHopf`, `HandleCalculus.MoveWitness.dotHopfSlide`,
  `HandleCalculus.MoveWitness.isHandleSlideAt_dotHopf`.
* `HandleCalculus.MoveWitness.hopf`, `HandleCalculus.MoveWitness.isSpanningDisc_flat`,
  `HandleCalculus.MoveWitness.hopf_meets`, `HandleCalculus.MoveWitness.hopf_transverse`.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace HandleCalculus.MoveWitness

/-- The diagram without components. -/
def empty : KirbyDiagram := KirbyDiagram.ofUndotted ⟨(Knot.unlink 0).toSphere, fun _ => 0⟩

/-- The round unknot with framing `f`. -/
def unknot (f : ℤ) : KirbyDiagram :=
  KirbyDiagram.ofUndotted ⟨Knot.SphereTube.greatCircle, fun _ => f⟩

/-- The flat unit disc of space, seen in the sphere. -/
def flat : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := Knot.stereoInv ∘ Kirby.flatDisc 0

/-- The flat disc is a smooth embedding with the great circle as its boundary. -/
theorem flat_disc : IsSpanningDisc Knot.SphereTube.greatCircle 0 flat := by
  refine ⟨Knot.contMDiff_stereoInv.comp (Kirby.contMDiff_flatDisc 0),
    (Knot.stereoInv_injective.comp (Kirby.flatDisc_injective 0)).injOn, fun w _ => ?_, fun t => ?_⟩
  · rw [flat, mfderiv_comp w (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
      ((Kirby.contMDiff_flatDisc 0).mdifferentiableAt (by simp))]
    exact (Knot.mfderiv_stereoInv_injective _).comp (Kirby.mfderiv_flatDisc_injective 0 w)
  · rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere, flat, Function.comp_apply,
      Kirby.flatDisc_exp]
    show Knot.stereoInv (Knot.xyCircle 0 t) = Knot.stereoInv (Knot.unknotCurve t)
    rw [Knot.unknotCurve_eq_xyCircle]

/-- The round unknot spans a disc that no other component meets. -/
theorem isSplitUnknot_greatCircle : Kirby.IsSplitUnknot Knot.SphereTube.greatCircle 0 :=
  ⟨flat, flat_disc.1, flat_disc.2.1, flat_disc.2.2.1, flat_disc.2.2.2,
    fun j hj => absurd (Subsingleton.elim j 0) hj⟩

/-- A two-component link whose first component is the great circle, with a dot on it. -/
def withDot (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h : ∀ t, L 0 t = Knot.SphereTube.greatCircle 0 t) (a : ℤ) : KirbyDiagram where
  numComponents := 2
  link := ⟨L, ![0, a]⟩
  dotted := {(0 : Fin 2)}
  framing_dotted := fun i (hi : i = 0) => hi ▸ rfl
  exists_discs := by
    obtain ⟨d, h1, h2, h3, h4, -⟩ := isSplitUnknot_greatCircle
    exact ⟨fun _ => d, fun i (hi : i = 0) => hi ▸ ⟨h1, h2, h3, fun t => (h4 t).trans (h t).symm⟩,
      fun i (hi : i = 0) j (hj : j = 0) hne => absurd (hi.trans hj.symm) hne⟩

/-- The complex Hopf link, a dot on the first circle, framing `a` on the second. -/
def dotHopf (a : ℤ) : KirbyDiagram := withDot Kirby.complexHopf Kirby.complexHopf_zero a

/-- The link after the slide of the second circle over the dotted one, with framing `b`. -/
def dotHopfSlide (b : ℤ) : KirbyDiagram :=
  withDot (Kirby.hopfSlide 0)
    (fun t => (congrFun (Kirby.hopfSlide_zero 0) t).trans (Kirby.complexHopf_zero t)) b

/-- The framed circle of `dotHopf a` slides over the dotted one and gets framing `a + 2`. -/
theorem isHandleSlideAt_dotHopf (a : ℤ) :
    Kirby.IsHandleSlideAt (Equiv.refl (Fin 2)) 1 0 (dotHopf a).link (dotHopfSlide (a + 2)).link := by
  refine ⟨by decide, fun l hl => ?_, fun _ => false, Kirby.hopfTube' 0, Kirby.hopfBand 0,
    Kirby.sphereLinkingNumber_corePair_hopfTube' 0,
    fun p _ l hl => Kirby.hopfBand_notMem_range_of_ne 0 p l hl,
    fun p hp => Kirby.hopfBand_notMem_openTube 0 hp, Kirby.isBandSum_hopfSlide 0,
    Kirby.hopfSlide_codirected_left 0, Kirby.hopfSlide_codirected_right 0, ?_⟩
  · obtain rfl : l = (0 : Fin 2) := by omega
    exact ⟨Kirby.hopfSlide_zero 0, rfl⟩
  · show a + 2 = a + 0 + 2 * (Kirby.complexHopf.reorient fun _ => false).sphereLinkingNumber 1 0
    rw [Kirby.sphereLinkingNumber_reorient_false_complexHopf]
    ring

/-- The flat disc spans the first circle of the Hopf link. -/
theorem isSpanningDisc_flat : IsSpanningDisc Knot.hopfLink.toSphere 0 flat := by
  obtain ⟨h1, h2, h3, h4⟩ := flat_disc
  refine ⟨h1, h2, h3, fun t => (h4 t).trans ?_⟩
  rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere]
  show Knot.stereoInv (Knot.unknotCurve t) = Knot.stereoInv (Knot.hopfCurve 0 t)
  rw [Knot.hopfCurve_zero]

/-- The Hopf link of space in the sphere, a dot on the first circle, framing `a` on the second. -/
def hopf (a : ℤ) : KirbyDiagram where
  numComponents := 2
  link := ⟨Knot.hopfLink.toSphere, ![0, a]⟩
  dotted := {(0 : Fin 2)}
  framing_dotted := fun i (hi : i = 0) => hi ▸ rfl
  exists_discs := ⟨fun _ => flat, fun i (hi : i = 0) => hi ▸ isSpanningDisc_flat,
    fun i (hi : i = 0) j (hj : j = 0) hne => absurd (hi.trans hj.symm) hne⟩

/-- The second circle meets the flat disc only at its centre, which it passes at the angle `π`. -/
theorem hopf_meets :
    Knot.hopfLink.toSphere 1 Real.pi = flat 0 ∧
      ∀ w ∈ closedBall (0 : ℂ) 1, ∀ t, Knot.hopfLink.toSphere 1 t = flat w → w = 0 := by
  constructor
  · show Knot.stereoInv (Knot.hopfCurve 1 Real.pi) = Knot.stereoInv (Kirby.flatDisc 0 0)
    congr 1
    rw [Knot.hopfCurve_one, Kirby.flatDisc_apply]
    ext i
    fin_cases i <;> simp [Knot.xzCircle]
  · intro w hw t h
    have h' : Knot.hopfCurve 1 t = Kirby.flatDisc 0 w := Knot.stereoInv_injective h
    rw [Knot.hopfCurve_one, Kirby.flatDisc_apply] at h'
    have h0 := congrFun (congrArg WithLp.ofLp h') 0
    have h1 := congrFun (congrArg WithLp.ofLp h') 1
    have h2 := congrFun (congrArg WithLp.ofLp h') 2
    simp [Knot.xzCircle] at h0 h1 h2
    have hw' : w.re ≤ 1 := (le_abs_self _).trans
      ((Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw))
    have hc : Real.cos t = -1 := by
      rcases sq_eq_one_iff.1 (show Real.cos t ^ 2 = 1 by
        nlinarith [Real.sin_sq_add_cos_sq t]) with hc | hc
      · linarith
      · exact hc
    exact Complex.ext (by rw [← h0, hc]; simp) (by simpa using h1.symm)

/-- The second circle crosses the flat disc transversally. -/
theorem hopf_transverse :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.hopfLink.toSphere 1) Real.pi (1 : ℝ) ∉
      Set.range (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) flat 0) := by
  rintro ⟨v, hv⟩
  have hd : HasDerivAt (Knot.hopfCurve 1) !₂[(0 : ℝ), 0, -1] Real.pi := by
    rw [Knot.hopfCurve_one]
    simpa using Knot.hasDerivAt_xzCircle 1 Real.pi
  have hc : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.hopfLink.toSphere 1) Real.pi (1 : ℝ) =
      mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (Knot.hopfCurve 1 Real.pi) !₂[(0 : ℝ), 0, -1] := by
    rw [show Knot.hopfLink.toSphere 1 = Knot.stereoInv ∘ Knot.hopfCurve 1 from rfl,
      mfderiv_comp Real.pi (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
        ((Knot.contDiff_hopfCurve 1).contMDiff.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    have e : fderiv ℝ (Knot.hopfCurve 1) Real.pi (1 : ℝ) = !₂[(0 : ℝ), 0, -1] := by
      rw [fderiv_apply_one_eq_deriv, hd.deriv]
    exact congrArg _ e
  rw [hc, flat, mfderiv_comp (0 : ℂ) (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
    ((Kirby.contMDiff_flatDisc 0).mdifferentiableAt (by simp))] at hv
  have hp : Knot.hopfCurve 1 Real.pi = Kirby.flatDisc 0 0 :=
    Knot.stereoInv_injective hopf_meets.1
  rw [hp] at hv
  have h2 : (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (Kirby.flatDisc 0) 0 v : EuclideanSpace ℝ (Fin 3)) =
      !₂[(0 : ℝ), 0, -1] := Knot.mfderiv_stereoInv_injective _ hv
  rw [mfderiv_eq_fderiv, Kirby.fderiv_flatDisc] at h2
  have h3 := congrFun (congrArg WithLp.ofLp h2) 2
  erw [Kirby.flatPlane_apply] at h3
  simp at h3

end HandleCalculus.MoveWitness

/-
Cables along ribbon tubes.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Lemmas.Diagram.VerticalSelfLinking
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.RibbonTube
import Canon.Lemmas.Knot.TubeCurvePair

/-!
# Cables along ribbon tubes

The alternating cables of a link along a ribbon tube lie beside the link in the plane of projection.
Their framing vectors are vertical, so they stand for the blackboard framing of their diagrams, and
the framing of the tube is that of the diagram of the link.

## Main results

* `Knot.Tube.IsRibbon.isVerticalLink_framedCable`: the framed cable is a vertically framed link.
* `Knot.Tube.IsRibbon.eventually_linkingNumber_corePair`: the framing of a narrow ribbon tube.
-/

open scoped Manifold ContDiff Topology
open Metric Filter FoamCat.KirbyColour
open Lasagna.CableBraid.Winding (tubeOffset)
open Lasagna (copyRadius)

noncomputable section

namespace Knot.Tube.IsRibbon

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {ε : ℝ} {T : Tube L}

/-- The vector `I` at a real point of a ribbon tube is the vertical unit vector. -/
theorem parallelField_eq (hT : T.IsRibbon ε) {p : ℂ} (hp : p.im = 0) (i : Fin n) (t : ℝ) :
    T.toSphere.parallelField p Complex.I i t = tangentMap (𝓡 3) (𝓡 3) stereoInv
      ⟨T i (t, p), EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟩ := by
  have hf : T i = fun p : ℝ × ℂ => besidePoint L i (p.1, tubeOffset ε p.2) :=
    funext fun p => hT.2 i p.1 p.2
  have hs : ContDiff ℝ ∞ (T i) := by
    rw [hf]
    exact (contDiff_besidePoint i).comp
      (contDiff_fst.prodMk ((contDiff_tubeOffset ε).comp contDiff_snd))
  have hd : HasFDerivAt (T i) (fderiv ℝ (T i) (t, p)) (t, p) :=
    (hs.differentiable (by simp) _).hasFDerivAt
  have hm : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, p) (fderiv ℝ (T i) (t, p)) := by
    have := hd.hasMFDerivAt
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact this
  have hs := (contMDiff_stereoInv.mdifferentiable (by simp) (T i (t, p))).hasMFDerivAt
  have he : fderiv ℝ (T i) (t, p) ((0 : ℝ), Complex.I) = EuclideanSpace.single 2 1 := by
    have hline : HasDerivAt (fun y : ℝ => ((t, ⟨p.re, y⟩) : ℝ × ℂ)) (((0 : ℝ), Complex.I)) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).const_add (p.re : ℂ)
      have e : (fun y : ℝ => ((t, ⟨p.re, y⟩) : ℝ × ℂ)) =
          fun y : ℝ => (t, (p.re : ℂ) + (y : ℂ) * Complex.I) :=
        funext fun y => Prod.ext rfl (Complex.ext (by simp) (by simp))
      rw [e]
      simpa using (hasDerivAt_const (0 : ℝ) t).prodMk h
    have hp' : ((t, ⟨p.re, 0⟩) : ℝ × ℂ) = (t, p) :=
      Prod.ext rfl (Complex.ext rfl hp.symm)
    refine (HasFDerivAt.comp_hasDerivAt (l := T i) (0 : ℝ) (hp'.symm ▸ hd) hline).unique ?_
    have h1 : HasDerivAt (fun y : ℝ => ε * Real.arctan (y / ε)) 1 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).div_const ε).arctan).const_mul ε
      simpa [hT.1.ne'] using h
    have h2 := (h1.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add
      (L i t - (ε * Real.arctan p.re) • Diagram.leftNormal (deriv (L i) t))
    rw [one_smul] at h2
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp [hf, besidePoint, tubeOffset])
  unfold parallelField
  rw [show T.toSphere i = stereoInv ∘ T i from rfl]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  refine (DFunLike.congr_fun (hs.comp (t, p) hm).mfderiv _).trans ?_
  exact congrArg (mfderiv (𝓡 3) (𝓡 3) stereoInv (T i (t, p))) he

/-- **A framed cable along a ribbon tube is vertically framed.** -/
theorem isVerticalLink_framedCable (hT : T.IsRibbon ε) (m : Fin n → ℕ) :
    Lasagna.IsVerticalLink (framedCable T m) (alternatingCable T m) := by
  refine ⟨rfl, Set.ext fun v => exists_congr fun i => ?_⟩
  set a := (Fintype.equivFin (Parallel m)).symm i with ha
  have key : ∀ t, T.toSphere.parallelField (copyRadius a.2) Complex.I a.1 (parallelSign a.2 * t) =
      tangentMap (𝓡 3) (𝓡 3) stereoInv
        ⟨alternatingCable T m i t, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟩ := fun t =>
    hT.parallelField_eq (Complex.ofReal_im _) _ _
  exact exists_congr fun t => by rw [key]

/-- **The framing of a narrow ribbon tube** is the signed number of the self-crossings of each
component in the plane of projection. -/
theorem eventually_linkingNumber_corePair {D : Diagram.PlaneDiagram n} (hD : D.IsProjectionOf L) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ T : Tube L, T.IsRibbon ε → ∀ i,
      (T.corePair i).linkingNumber 0 1 = ∑ᶠ p ∈ D.overCrossings i i, D.localWrithe p := by
  choose u₀ hu₀ hu using fun i => hD.exists_pos_linkingIntegral_self_add_vertical i
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, 2 * ε < u₀ i := eventually_all.2 fun i =>
    ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero _) |>.mono_left
      nhdsWithin_le_nhds).eventually (eventually_lt_nhds (hu₀ i))
  filter_upwards [hsmall] with ε hε T hT i
  have hne : (0 : ℂ) ≠ Complex.I := Complex.I_ne_zero.symm
  have hpos : 0 < Real.arctan (1 / ε) := Real.arctan_pos.2 (one_div_pos.2 hT.1)
  have hlt : ε * Real.arctan (1 / ε) < u₀ i := by
    refine lt_trans ?_ (hε i)
    rw [mul_comm]
    refine mul_lt_mul_of_pos_right ((Real.arctan_lt_pi_div_two _).trans_le ?_) hT.1
    linarith [Real.pi_le_four]
  rw [← (T.curvePair_isotopic_corePair i hne).linkingNumber_eq 0 1]
  refine Link.linkingNumber_eq_of_linkingIntegral_eq _ (by decide) ?_
  rw [← hu i _ (mul_pos hT.1 hpos) hlt]
  congr 1
  · funext t
    exact T.core i t
  · funext t
    show T i (t, Complex.I) = _
    rw [hT.2]
    simp [besidePoint, tubeOffset, Diagram.vertical]

end Knot.Tube.IsRibbon

end

/-
Surgery along trivial knots of the 3-sphere, and the closures of the simplest bottom tangles.
-/
import Canon.Diagram.BottomClosure
import Canon.Kirby.Surgery
import Canon.Lemmas.Diagram.BottomWords
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryIsotopy
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.Knot.SphereCable

/-!
# Surgery along trivial knots and closures of bottom tangles with one component

* `Kirby.isSurgery_sphere_of_isotopic_unknot`: surgery along a trivial knot of the 3-sphere
  whose framing is a sign gives the 3-sphere.
* `Kirby.not_isSurgery_sphere_of_isotopic_unknot_zero`: surgery along a trivial knot with
  framing `0` does not.
* `Diagram.Sliced.IsClosureLink.isotopic_unknot`: the closure of a bottom tangle with one
  component drawn with at most two crossings is a trivial knot.
* `Diagram.Sliced.isClosureLink_kink`: the trivial knot with framing `1` is the closure of the
  arc with a positive curl.
-/

open scoped Manifold ContDiff
open Metric

namespace Kirby

/-- Two framed knots with the same framing whose knots are isotopic are isotopic as framed
links. -/
theorem isotopicB_of_isotopicB_toLink
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : K.IsotopicB K')
    (f : ℤ) :
    (⟨K, fun _ => f⟩ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      1).IsotopicB ⟨K', fun _ => f⟩ := by
  refine ⟨Equiv.refl _, fun _ => false, ?_, fun _ => rfl⟩
  have h1 : ((K.sublink (Equiv.refl (Fin 1)).toEmbedding).reorient fun _ => false) = K := by
    ext i t
    rfl
  change ((K.sublink (Equiv.refl (Fin 1)).toEmbedding).reorient fun _ => false).IsotopicB K'
  rw [h1]
  exact h

/-- Surgery along a trivial knot of the 3-sphere whose framing is a sign gives the 3-sphere, with
its orientation as the boundary of the 4-ball. -/
theorem isSurgery_sphere_of_isotopic_unknot
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB Knot.unknot.toSphere) (s : ℤˣ) :
    IsSurgery (⟨K, fun _ => (s : ℤ)⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) := by
  have h0 : IsSurgery (⟨Knot.SphereTube.greatCircle, fun _ => (s : ℤ)⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) := by
    refine isSurgery_greatCircle ?_
    rcases Int.units_eq_one_or s with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr (by rw [h]; rfl)
  refine h0.of_isotopicB (isotopicB_of_isotopicB_toLink ?_ _)
  rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere]
  exact hK.symm

/-- Surgery along a trivial knot of the 3-sphere with framing `0` does not give the 3-sphere,
whatever the orientation. -/
theorem not_isSurgery_sphere_of_isotopic_unknot_zero
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB Knot.unknot.toSphere)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsSurgery (⟨K, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o := by
  intro hs
  refine not_isSurgery_greatCircle_zero_sphere o
    (hs.of_isotopicB (isotopicB_of_isotopicB_toLink ?_ _))
  rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere]
  exact hK

end Kirby

namespace Diagram

namespace Sliced

open BottomWord

/-- The closure of a one-component bottom tangle drawn with at most two crossings is a trivial
knot. -/
theorem IsClosureLink.isotopic_unknot {w : List (List Elementary)}
    {K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsClosureLink w 1 K) (hc : (toPD (closure w 1)).numCrossings ≤ 2) :
    K.toLink.IsotopicB Knot.unknot.toSphere := by
  obtain ⟨-, -, o, D, comp, par, L', hm, hD, hiso, -⟩ := h
  have hp : (toPD (closure w 1)).Presents o D := ⟨comp, par, hm⟩
  exact hiso.trans (hD.isotopic_unknot_of_crossingNumber_le_two (hp.numCrossings_eq ▸ hc)).toSphere

/-- The closure of the trivial bottom tangle with one component is a trivial knot with framing
`0`. -/
theorem IsClosureLink.trivial_one
    {K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsClosureLink (trivial 1) 1 K) :
    K.toLink.IsotopicB Knot.unknot.toSphere ∧ K.framing 0 = 0 :=
  ⟨h.isotopic_unknot (by decide), (h.2.1 0).trans (by decide)⟩

/-- The code of the positive kink is the code of the figure-eight diagram whose branch through
the parameter `0` passes over: the darts `0`, `2` sit at the parameter `π` and the darts `1`, `3`
at the parameter `0`. -/
theorem presents_kinkCode_kinkPlane :
    (Example.kinkCode true).Presents (Example.kinkCodeOrientation true) Example.kinkPlane :=
  ⟨fun _ => 0, Example.kinkPar Real.pi 0, fun d => ⟨rfl, Example.kinkPar_opp Real.pi 0 d⟩,
    fun _ => ⟨(Example.kinkPlane_zero_eq_pi 0 0).symm, Example.not_sameParam_pi_zero 0 0⟩,
    fun _ => ⟨fun _ => Example.kinkPlane_isOver_zero 0, fun _ => rfl⟩,
    fun _ => ⟨fun h => absurd h (show ¬ (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 2) =
        decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 2)) by decide), fun h => absurd h (by
      show ¬ 0 < planeDet (deriv (Example.kinkPlane 0) Real.pi) (deriv (Example.kinkPlane 0) 0)
      rw [Example.planeDet_deriv_kinkPlane_pi_zero]
      norm_num)⟩,
    Example.bijOn_kinkPlane 0 Real.sin_pi,
    fun d hd => Example.kinkPlane_arcs Real.sin_pi Real.sin_zero Example.sameParam_pi_zero_add_pi
      Example.sameParam_zero_pi_add_pi d hd,
    Example.card_kinkPlane_free.symm⟩

/-- The code of the closed positive curl is the code `Diagram.Example.kinkCode true` of the
figure-eight curve with the labels of the darts rotated by one step. -/
theorem isIsoVia_kinkCode_closure_kink :
    (Example.kinkCode true).IsIsoVia (toPD (closure kink 1)) (finCongr (by decide))
      (fun _ => 1) := by
  unfold PD.IsIsoVia
  decide

/-- The trivial knot with framing `1` is the closure of the arc with a positive curl: the closed
curl is the figure-eight curve `Diagram.Example.kinkPlane`, run in the direction of the tangle,
and its writhe is `1`. -/
theorem isClosureLink_kink :
    IsClosureLink kink 1
      (⟨Knot.unknot.toSphere, fun _ => 1⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) := by
  obtain ⟨comp, par, hm⟩ := presents_kinkCode_kinkPlane
  have hp : (Example.kinkCode true).Presents (Example.kinkCodeOrientation true)
      Example.kinkPlane := ⟨comp, par, hm⟩
  refine ⟨by decide, fun i => ?_,
    isIsoVia_kinkCode_closure_kink.mapOrientation (Example.kinkCodeOrientation true),
    Example.kinkPlane, _, _, Knot.unknot, isIsoVia_kinkCode_closure_kink.isMarking hm,
    Example.kinkPlane.isDiagramOf_unknot_of_crossingNumber_le_two ?_,
    Knot.Link.IsotopicB.refl _, ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    decide
  · rw [← hp.numCrossings_eq]
    decide
  · intro d
    refine ⟨fun i _ => Subsingleton.elim _ _, ?_⟩
    revert d
    decide

end Sliced

end Diagram

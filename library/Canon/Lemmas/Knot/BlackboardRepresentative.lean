/-
Every framed link in three-space is isotopic to one with the blackboard framing.
-/
import Canon.Lemmas.Braid.UprightTwist
import Canon.Lemmas.Diagram.BlackboardWrithe
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.FramedReidemeister
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Knot.FramedTwistLinking

/-!
# Representatives with the blackboard framing

The blackboard framing is enough for all framed links: every framed link in `ℝ³` is isotopic, as
a framed link, to a link framed by the constant vertical field.

## Main results

* `Knot.FramedLink.exists_isBlackboard_isotopic`: every framed link, with any number of
  components, is isotopic to a framed link with the blackboard framing.  The link is braided
  about the vertical axis and the twists of the given field against the vertical one are traded
  for kinks around the axis.
* `Knot.FramedLink.exists_isProjectionOf_isBlackboard_isotopic`: every framed knot is isotopic to
  a framed knot with the blackboard framing whose knot is projected onto a plane diagram, so that
  the framed knot is drawn by this diagram.  Kinks are added to a diagram of the knot until its
  writhe is the self-linking number of the given field.
-/

open scoped Manifold

namespace Knot

namespace FramedLink

/-- **Every framed link is isotopic to one with the blackboard framing.**  Every framed link in
`ℝ³`, with any number of components, is isotopic, as a framed link, to a framed link whose field
is the constant vertical field. -/
theorem exists_isBlackboard_isotopic {m : ℕ} (L : FramedLink (EuclideanSpace ℝ (Fin 3)) m) :
    ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) m, K.IsBlackboard ∧ L.IsotopicB K := by
  -- a braided link isotopic to the given one, and the field carried to it
  obtain ⟨L₁, h01, hbr⟩ := L.toLink.exists_isotopic_braided
  obtain ⟨K₁, rfl, hiso₁⟩ := L.exists_isotopic_of_link_isotopic h01
  have hbr₁ : Braid.IsBraided K₁.toLink := hbr
  -- the carried field is the vertical field with some twists, which are traded for kinks
  obtain ⟨k, hk⟩ := K₁.exists_isotopic_twist (Braid.upright K₁.toLink hbr₁) fun _ _ => rfl
  obtain ⟨K₂, h₂, hiso₂⟩ := hbr₁.exists_upright_isotopic_twist k
  exact ⟨Braid.upright K₂ h₂, Braid.isBlackboard_upright K₂ h₂,
    hiso₁.trans (hk.trans hiso₂.symm)⟩

/-- **Every framed knot is drawn by a plane diagram with the blackboard framing.**  Every framed
knot in `ℝ³` is isotopic, as a framed knot, to a framed knot with the constant vertical field
whose knot is projected onto a plane diagram. -/
theorem exists_isProjectionOf_isBlackboard_isotopic
    (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (D : Diagram.PlaneDiagram 1) (K' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1),
      D.IsProjectionOf K'.toLink ∧ K'.IsBlackboard ∧ K.IsotopicB K' := by
  -- a knot isotopic to the given one with a diagram, and the field carried to it
  obtain ⟨L₀, D₀, hiso, hD₀⟩ := K.toLink.exists_isProjectionOf_isotopic
  obtain ⟨K₀, hK₀, hKK₀⟩ := K.exists_isotopic_of_link_isotopic hiso
  -- the carried field is the vertical field with some twists
  obtain ⟨k, hk⟩ := K₀.exists_isotopic_twist
    (blackboard L₀ Diagram.vertical hD₀.vertical_ne_smul_deriv)
    (fun i t => congrArg (fun M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1 => M i t) hK₀)
  -- a diagram of the same knot with as many more kinks
  obtain ⟨D, hw, hlink⟩ := Diagram.PlaneDiagram.exists_writhe_eq_add D₀ (k 0)
  obtain ⟨L, hL⟩ := D.exists_isProjectionOf
  have hLL₀ : L₀.IsotopicB L := hL.isDiagramOf_iff_isotopic.1 ((hlink L₀).1 hD₀.isDiagramOf)
  refine ⟨D, blackboard L Diagram.vertical hL.vertical_ne_smul_deriv, hL,
    isBlackboard_blackboard L hL.vertical_ne_smul_deriv, hKK₀.trans (hk.trans ?_)⟩
  -- the two framed knots have isotopic knots and the same self-linking number
  obtain ⟨ε₁, hε₁, e1⟩ := (blackboard L₀ Diagram.vertical
    hD₀.vertical_ne_smul_deriv).exists_pos_forall_linkingIntegral_pushoff_twist k
  obtain ⟨ε₂, hε₂, e2⟩ := hD₀.exists_pos_linkingIntegral_add_vertical
  obtain ⟨ε₃, hε₃, e3⟩ := hL.exists_pos_linkingIntegral_add_vertical
  refine isotopic_of_isotopic_toLink_of_linkingIntegral_eq hLL₀
    ⟨min ε₁ (min (ε₂ / 2) (ε₃ / 2)),
      lt_min hε₁ (lt_min (half_pos hε₂) (half_pos hε₃)), fun ε hε hle i => ?_⟩
  have h1 := e1 ε hε (hle.trans (min_le_left _ _)) 0
  have h2 := e2 ε hε (lt_of_le_of_lt
    (hle.trans ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self hε₂))
  have h3 := e3 ε hε (lt_of_le_of_lt
    (hle.trans ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self hε₃))
  rw [Subsingleton.elim i 0]
  have h3' : linkingIntegral ((blackboard L Diagram.vertical hL.vertical_ne_smul_deriv).toFun 0)
      ((blackboard L Diagram.vertical hL.vertical_ne_smul_deriv).pushoff 0 ε)
        = 4 * Real.pi * (D.writhe : ℝ) := h3
  have h2' : linkingIntegral ((blackboard L₀ Diagram.vertical hD₀.vertical_ne_smul_deriv).toFun 0)
      ((blackboard L₀ Diagram.vertical hD₀.vertical_ne_smul_deriv).pushoff 0 ε)
        = 4 * Real.pi * (D₀.writhe : ℝ) := h2
  rw [h3', hw]
  show linkingIntegral ((blackboard L₀ Diagram.vertical hD₀.vertical_ne_smul_deriv).toFun 0) _ = _
  rw [h1, h2']
  push_cast
  ring

end FramedLink

end Knot

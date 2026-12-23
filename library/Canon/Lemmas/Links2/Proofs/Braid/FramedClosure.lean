import Canon.Bridge.Proofs.Braid.Pure
import Canon.Bridge.Proofs.Export.Invariant.ClosureCode
import Canon.Bridge.Proofs.Surgery.Blackboard
import Canon.Lemmas.Braid.BlackboardClosure
import Canon.Other.Proofs.Braid.FramedClosure
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Conjugation

/-!
# The closure of a braid as a framed link in two versions

`Braid.IsBlackboardClosure` frames the closed braid of a word by the constant vertical field,
`Canon.BraidGroup.IsFramedClosure` by the horizontal normal field of its vertical projection. A
framed link `K` of period `2π` and the framed link `K.toPeriodOneFramed` of period one that the
change of parameter `t ↦ 2πt` makes of it are closures of corresponding braids at the same time.

## Main results

* `Published2.Links.Braid.isFramedClosure_iff`: the two notions agree.
-/

open scoped Manifold
open Knot.FramedLink

namespace Published2.Links.Braid

variable {n m : ℕ}

/-- Every framed link of period one comes from one of period `2π` by the change of parameter
`t ↦ 2πt`, so the comparison below speaks of all framed links of the second version. -/
theorem exists_toPeriodOneFramed_eq (F : Canon.SpatialFramedLink) :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) F.numComponents, K.toPeriodOneFramed = F := by
  refine ⟨ofPeriodOneFramed F (Equiv.refl _), ?_⟩
  have key : ∀ {m : ℕ} {c c' v v' : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)} (_ : c = c')
      (_ : v = v') h₁ h₂ h₃ h₄ h h₁' h₂' h₃' h₄' h',
      (⟨⟨m, c, h₁, h₂, h₃, h₄⟩, v, h⟩ : Canon.SpatialFramedLink) =
        ⟨⟨m, c', h₁', h₂', h₃', h₄'⟩, v', h'⟩ := by
    intro m c c' v v' hc hv
    subst hc hv
    intros
    rfl
  have hπ : ∀ t : ℝ, (2 * Real.pi)⁻¹ * (2 * Real.pi * t) = t := fun t =>
    inv_mul_cancel_left₀ (by positivity) t
  exact key (funext fun i => funext fun t => congrArg (F.curve i) (hπ t))
    (funext fun i => funext fun t => congrArg (F.framing i) (hπ t)) ..

/-- A closed braid of a word, framed by the vertical field, is a framed closure of the braid of
the word in the second version. -/
theorem isFramedClosure_of_isClosedBraid {w : List (Fin (n - 1) × Bool)}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} (h : _root_.Braid.IsClosedBraid w K.toLink)
    (hK : K.IsBlackboard) :
    Canon.BraidGroup.IsFramedClosure (Canon.BraidGroup.ofWord w) K.toPeriodOneFramed := by
  obtain ⟨f, hf⟩ := h
  have hP := Diagram.PD.Presents.isProjectionOf_toLinkDiagram
    ⟨_, _, hf.isMarking hf.isProjectionOf_planeDiagram⟩ hf.isProjectionOf_planeDiagram
  rw [Export.toLinkDiagram_closureDiagram] at hP
  refine ⟨w, rfl, K.toLink.toPeriodOne, hP, Equiv.refl _, ?_⟩
  exact Canon.SpatialFramedLink.isIsotopicVia_of_framingNumber_eq
    (F := K.toLink.toPeriodOne.blackboard hP.1.immersed) (G := K.toPeriodOneFramed)
    (Equiv.refl (Fin m)) .refl (fun _ => .id) (fun _ _ => rfl) hK.framingNumber_eq

/-- A closure of a braid with the blackboard framing is a framed closure of the corresponding braid
in the second version. -/
theorem isFramedClosure_of_isBlackboardClosure {β : _root_.Braid.BraidGroup n}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m}
    (h : _root_.Braid.IsBlackboardClosure β K) :
    Canon.BraidGroup.IsFramedClosure (Bridge.Braid.groupEquiv n β) K.toPeriodOneFramed := by
  obtain ⟨w, K₀, rfl, hK₀, hb, hiso⟩ := h
  rw [_root_.Braid.groupEquiv_mk]
  obtain ⟨v, hv, M, hM, hMK⟩ := isFramedClosure_of_isClosedBraid hK₀ hb
  exact ⟨v, hv, M, hM, hMK.trans ⟨_, hiso.isIsotopicVia_toPeriodOneFramed⟩⟩

/-- **The framed closures agree.** For every braid `β` and every framed link `K` in `ℝ³`, with any
number of components, `K` is a closure of `β` with the blackboard framing in the sense of
`Braid.IsBlackboardClosure` exactly when the same framed link, with its components run through in
the time one, is a closure of the corresponding braid in the sense of
`Canon.BraidGroup.IsFramedClosure`. -/
theorem isFramedClosure_iff (β : _root_.Braid.BraidGroup n)
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m) :
    Canon.BraidGroup.IsFramedClosure (Bridge.Braid.groupEquiv n β) K.toPeriodOneFramed ↔
      _root_.Braid.IsBlackboardClosure β K := by
  refine ⟨fun h => ?_, isFramedClosure_of_isBlackboardClosure⟩
  obtain ⟨m', K', hK'⟩ := _root_.Braid.exists_framedLink_isBlackboardClosure β
  have hiso := (isFramedClosure_of_isBlackboardClosure hK').isIsotopic h
  obtain ⟨e, -⟩ := id hiso
  obtain rfl : m' = m := Fin.equiv_iff_eq.1 ⟨e⟩
  exact hK'.of_equivalent (equivalent_iff_isIsotopic_toPeriodOneFramed.2 hiso)

end Published2.Links.Braid

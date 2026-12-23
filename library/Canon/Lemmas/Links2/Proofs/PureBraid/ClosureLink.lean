/-
The closure of a pure braid by parallel return paths and the official closed braid.
-/
import Canon.Braid.LabelledClosure
import Canon.Bridge.Proofs.Braid.Closure
import Canon.Lemmas.Diagram.CrossinglessDisc
import Canon.Lemmas.Links2.Proofs.PureBraid.PageCurve
import Canon.Lemmas.Links2.Proofs.PureBraid.SpaceLinks

/-!
# The closure of a pure braid with return paths

The proofs on pure braids close the box of a braid word by parallel paths behind it
(`Canon.PureBraidClosure.closureLink`). The official closure of a braid turns about an axis. Up to
the orientation of all circles the two closures of a pure braid word are isotopic, with the same
numbering of the components.

## Main results

* `Published2.Links.PureBraidClosure.isLabelledClosure_iff`: the official closures of the word are
  the links isotopic to the closure with return paths, its circles run backwards.
-/

noncomputable section

open Set Function
open scoped Real ContDiff Manifold

namespace Published2.Links.PureBraidClosure

open Canon Canon.BraidWord Canon.BraidWord.PureLoop Canon.StrandSystem Canon.PureBraidClosure
open Canon.BraidWord.StrandLoop (step)
open Canon.BraidGroup (toPerm ofWord)
open ProperLinkLinking

variable {n : ℕ} {w : BraidWord n}

/-- The curves at a stage of the way to a closed braid, as a link. -/
def pageLink (hw : toPerm (ofWord w) = 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n :=
  Knot.Link.ofContDiff (pageCurve w u)
    (fun p => ContDiff.comp (g := fun x : ℝ × ℝ => pageCurve w x.1 p x.2)
      (f := fun s : ℝ => (u, s)) (contDiff_pageCurve w p) (by fun_prop))
    (pageCurve_periodic w u) (deriv_pageCurve_ne_zero hw hu) fun _ _ _ _ => pageCurve_eq hw hu

/-- The first stage is the closure with return paths, its circles run backwards. -/
theorem reverse_linkEquiv_closureLink_isotopic (hw : toPerm (ofWord w) = 1) :
    (linkEquiv (closureLink w hw)).reverse.IsotopicB (pageLink hw ⟨le_rfl, zero_le_one⟩) := by
  refine Knot.Link.isotopic_shift (fun _ => -π) fun p θ => ?_
  show pageCurve w 0 p θ = loop w p ((2 * π)⁻¹ * -(θ + -π))
  have e : (2 * π)⁻¹ * -(θ + -π) = 1 / 2 - (2 * π)⁻¹ * θ := by
    field_simp
    ring
  have e' : 2 * π * ((2 * π)⁻¹ * θ) = θ := mul_inv_cancel_left₀ (by positivity) θ
  rw [e, loop_half_sub, e']
  ext j
  fin_cases j
  · rfl
  · show (5 - 4 * 0) * pageX 0 (pageDepth w p θ) (Real.cos θ) + 5 * (1 - 0) =
      depth w p ((2 * π)⁻¹ * θ) + 5 * (1 + step (Real.cos θ))
    rw [pageX, pageDepth]
    ring
  · show (2 - 0) * ((1 - 0 * pageDepth w p θ) * Real.sin θ) + (1 - 0) / 2 =
      1 / 2 + 2 * Real.sin θ
    ring

/-- The first and the last stage are isotopic. -/
theorem pageLink_isotopic (hw : toPerm (ofWord w) = 1) :
    (pageLink hw ⟨le_rfl, zero_le_one⟩).IsotopicB (pageLink hw ⟨zero_le_one, le_rfl⟩) :=
  Knot.Link.isotopic_of_curveFamily _ _ (pageCurve w) (contDiff_pageCurve w)
    (fun u _ => pageCurve_periodic w u) (fun _ => deriv_pageCurve_ne_zero hw)
    (fun _ hu _ _ _ _ => pageCurve_eq hw hu) (fun _ _ => rfl) fun _ _ => rfl

/-- The last stage, with its coordinates permuted, turns about the vertical axis. -/
theorem mapEquiv_pageLink_apply (hw : toPerm (ofWord w) = 1) (p : Fin n) (t : ℝ) :
    ((pageLink hw ⟨zero_le_one, le_rfl⟩).mapEquiv (Knot.coordShift 2)).toPeriodOne.curve p t =
      sweep t ((loopSystem w hw).point p t) := by
  have e : (2 * π)⁻¹ * (2 * π * t) = t := inv_mul_cancel_left₀ (by positivity) t
  have hpos : 0 < 1 - depth w p t / 5 := by linarith [(abs_le.1 (abs_depth_le w p t)).2]
  have hexp : Real.exp (- -Real.log (1 - depth w p t / 5)) = 1 - depth w p t / 5 := by
    rw [neg_neg, Real.exp_log hpos]
  show Knot.coordShift 2 (pageCurve w 1 p (2 * π * t)) =
    !₂[Real.exp (- -Real.log (1 - depth w p t / 5)) * Real.cos (2 * π * t),
      Real.exp (- -Real.log (1 - depth w p t / 5)) * Real.sin (2 * π * t), slotPos w p t]
  rw [hexp]
  ext j
  rw [Knot.coordShift_apply]
  fin_cases j
  · show (5 - 4 * 1) * pageX 1 (depth w p ((2 * π)⁻¹ * (2 * π * t)) / 5) (Real.cos (2 * π * t)) +
      5 * (1 - 1) = (1 - depth w p t / 5) * Real.cos (2 * π * t)
    rw [e, pageX]
    ring
  · show (2 - 1) * ((1 - 1 * (depth w p ((2 * π)⁻¹ * (2 * π * t)) / 5)) * Real.sin (2 * π * t)) +
      (1 - 1) / 2 = (1 - depth w p t / 5) * Real.sin (2 * π * t)
    rw [e]
    ring
  · show slotPos w p ((2 * π)⁻¹ * (2 * π * t)) = slotPos w p t
    rw [e]

/-- The last stage is the link of the loops turning about the axis, the component of every place
kept. -/
theorem isIsotopicMatching_mapEquiv_pageLink (hw : toPerm (ofWord w) = 1) :
    ((pageLink hw ⟨zero_le_one, le_rfl⟩).mapEquiv
      (Knot.coordShift 2)).toPeriodOne.IsIsotopicMatching (loopSystem w hw).toLink id
        (loopSystem w hw).componentOf := by
  set P := loopSystem w hw with hP
  have hout : ∀ p : Fin n, (Quotient.mk (Equiv.Perm.SameCycle.setoid P.perm) p).out = p := fun p =>
    Equiv.Perm.sameCycle_one.1 (Quotient.exact (s := Equiv.Perm.SameCycle.setoid P.perm)
      (Quotient.out_eq _))
  let e : P.Component ≃ Fin n :=
    ⟨Quotient.out, Quotient.mk _, fun c => Quotient.out_eq c, hout⟩
  have hturn : ∀ c : P.Component, P.turnCount c = 1 := fun c => minimalPeriod_id
  have key := (P.isIsotopicMatching_toLink (L := ((pageLink hw ⟨zero_le_one, le_rfl⟩).mapEquiv
    (Knot.coordShift 2)).toPeriodOne) e Quotient.out (fun c => .refl _ _) fun c t => by
      rw [hturn, Nat.cast_one, one_mul]
      exact mapEquiv_pageLink_apply hw c.out t).comp (Quotient.mk _)
  have he : e ∘ Quotient.mk (Equiv.Perm.SameCycle.setoid P.perm) = id := funext hout
  exact he ▸ key

/-- **The closure with return paths is the closed braid.** The links that are closures of a pure
braid word, the component `p` through the place `p`, are those isotopic to the link that closes
the word by parallel return paths, all its circles run backwards. -/
theorem isLabelledClosure_iff (hw : toPerm (ofWord w) = 1)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    Braid.IsLabelledClosure w id L ↔ (linkEquiv (closureLink w hw)).reverse.IsotopicB L := by
  have hperm : Braid.strandPerm w = 1 := by
    rw [← Braid.track_perm_eq_strandPerm]
    show (toPerm (ofWord w))⁻¹ = 1
    rw [hw, inv_one]
  have key : ∀ C, Braid.IsClosedBraidFrom w id C →
      C.IsotopicB (linkEquiv (closureLink w hw)).reverse := fun C hC => by
    have h := ((hC.isIsotopicMatching_closedLink id fun k => .refl _ _).trans
      (isIsotopicMatching_closedLink w hw)).trans (isIsotopicMatching_mapEquiv_pageLink hw).symm
    obtain ⟨e, ψ, r, H, he⟩ := h
    obtain rfl : e = Equiv.refl _ := Equiv.ext he
    set M := (pageLink hw ⟨zero_le_one, le_rfl⟩).mapEquiv (Knot.coordShift 2)
    have h' : C.IsotopicB M := (congrArg C.IsotopicB (Knot.Link.ofPeriodOne_toPeriodOne M)).mp
      (Knot.Link.isotopicB_ofPeriodOne _ ψ r H)
    exact ((h'.trans (Knot.Link.isotopic_mapEquiv_of_det_pos _ _ (Knot.det_coordShift_pos 2))).trans
      (pageLink_isotopic hw).symm).trans (reverse_linkEquiv_closureLink_isotopic hw).symm
  refine ⟨fun ⟨C, hC, h⟩ => (key C hC).symm.trans h, fun h => ?_⟩
  have hf : ∀ k : Fin n, ∃! c : Fin n, (Braid.strandPerm w).SameCycle (id c) k := fun k => by
    rw [hperm]
    exact ⟨k, .refl _ _, fun c hc => Equiv.Perm.sameCycle_one.1 hc⟩
  have hC := Braid.ClosedBraid.isClosedBraidFrom_closedBraid w id hf
  exact ⟨_, hC, (key _ hC).trans h⟩

end Published2.Links.PureBraidClosure

end

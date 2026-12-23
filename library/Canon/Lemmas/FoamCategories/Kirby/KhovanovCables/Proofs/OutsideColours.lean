/-
Winding colours of drawn links that agree outside a disc.
-/
import Canon.Bridge.Proofs.KhRTwo.RestingValue
import Canon.Bridge.Proofs.Knot.Movie.CircleMovie

/-!
# Winding colours outside a disc

The winding colour of an arc of a drawn link does not change when the link changes over a disc that
does not meet the arc at the point in question.

## Main results

* `KhRTwo.windingColour_eq_of_agreesOn`.
-/

noncomputable section

open Canon Canon.LinkHomology

namespace KhRTwo

variable {Z W : DrawnDiagram} {c y : ℝ × ℝ} {r : ℝ} {q : MarkedPoint Z.diagram.toUnorientedDiagram}
  {q' : MarkedPoint W.diagram.toUnorientedDiagram}

/-- **Drawn links that agree outside a disc** have the same winding colours there. -/
theorem windingColour_eq_of_agreesOn (hr : 0 ≤ r) (h : Z.link.AgreesOn W.link (openRoundDisc c r)ᶜ)
    (hy : y ∉ roundDisc c r) (hq : IsOver Z q y) (hq' : IsOver W q' y) :
    windingColour W q' = windingColour Z q := by
  obtain ⟨i, s, rfl, hd, hcol⟩ := hq
  obtain ⟨j, t, ht, -, hcol'⟩ := hq'
  have hsub : openRoundDisc c r ⊆ roundDisc c r := fun x hx => le_of_lt (α := ℝ) hx
  have e : W.link.curve j t = Z.link.curve i s := by
    by_contra hne
    obtain ⟨m, u, hu⟩ : ∃ m u, Z.link.curve m u = W.link.curve j t := by
      simpa using Set.mem_iUnion.1 ((h.mem_iff _ fun hlt => hy (ht ▸ hsub hlt)).1
        (Set.mem_iUnion.2 ⟨j, t, rfl⟩))
    exact hd (Canon.Link.isDoublePoint_iff_curve_ne.2 ⟨m, u, hu ▸ hne,
      (congrArg (fun x => ((x 0, x 1) : ℝ × ℝ)) hu).trans ht⟩)
  have h₁ := hcol _ _ (isEndColouring_endColour Z)
  have h₂ := hcol' _ _ (isEndColouring_endColour W)
  rw [e] at h₂
  have hcont : Filter.Tendsto (fun a : ℝ => Z.link.shadow i (s + a)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Z.link.shadow i s)) := by
    have hc : Continuous fun a : ℝ => Z.link.shadow i (s + a) :=
      (Z.link.contDiff_shadow_infty i).continuous.comp (by fun_prop)
    exact (hc.tendsto' 0 _ (by rw [add_zero])).mono_left nhdsWithin_le_nhds
  have key := h.endColour_eq (fl := true) Z.drawing.generic W.drawing.generic hr
    (fun hlt => hy (hsub hlt)) (hcont.eventually
      ((Canon.isClosed_roundDisc c r).isOpen_compl.mem_nhds hy))
  refine Eq.trans ?_ (h₂.trans (key.trans (h₁.symm.trans ?_)))
  · cases q' <;> rfl
  · cases q <;> rfl

end KhRTwo

end

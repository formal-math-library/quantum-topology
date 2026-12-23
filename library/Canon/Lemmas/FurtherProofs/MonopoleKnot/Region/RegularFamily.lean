/-
The family of a regular datum.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.Regular

/-!
# The family of a regular datum

A regular datum is regular as a family over a point.
-/

namespace FurtherProofs.MonopoleKnot

open SliceDatum

/-- **Trajectories are regular** solutions on the cylinder. -/
theorem SliceDatum.IsRegular.isRegularTo_family {D : SliceDatum} (hD : D.IsRegular)
    (s : ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => D) (fun _ => D) k).CriticalClass) (k : ℤ) :
    ((D.family Unit).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ withLimits D.cylinder.toEnd s} k := by
  intro u ⟨hu, hs⟩ L hL _ _
  obtain ⟨x, y, z, hx, hy, hz, huz⟩ := hD.exists_isFlowLine_of_mem_withLimits hu hs
  have hx' := hD.isNondegenerate hx.1
  have hy' := hD.isNondegenerate hy.1
  refine surjective_of_isGaugeEquivalent ((D.family Unit).isGaugeInvariant_problem
    (D.spinc.theory.isCondition_of_contDiff contDiff_const)) hu.isField
      (isField_flowLine hz hx' hy') huz hL fun L' hL' f => ?_
  exact (surjective_operator hz hx hy hD.hasRegularLines f.1).elim fun J hJ => ⟨((), J), Prod.ext
    ((fst_linearization_apply hx' hy' (isAsymptotic_flowLine hz hx' hy') hL' J).trans hJ) rfl⟩

end FurtherProofs.MonopoleKnot

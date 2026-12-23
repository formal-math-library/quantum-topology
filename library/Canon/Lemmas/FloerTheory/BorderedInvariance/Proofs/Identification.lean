/-
Invariance of the type A module under an identification of bordered diagrams.
-/
import Canon.Lemmas.BorderedFloer.Invariance.DiagramEquiv.Generic
import Canon.Lemmas.BorderedFloer.Transport.Proofs.Invariance

/-!
# Identified diagrams have equivalent modules

An identification of bordered diagrams carries the type A module of a structure to that of the
structure carried along and generic structures to generic ones, so the modules of identified
diagrams are equivalent for generic structures as soon as those of one of them are.

## Main results

* `FloerTheory.BorderedInvariance.typeAGenericEquivalent_of_diagramEquiv`: identified diagrams.
* `FloerTheory.BorderedInvariance.typeAGenericEquivalent_self_of_diagramEquiv`: independence of the
  generic structure is carried along.
-/

open scoped Manifold ContDiff

namespace FloerTheory.BorderedInvariance

open BorderedFloer BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}

/-- **Identified diagrams.** If the modules of the second diagram do not depend on the generic
structure, generic structures of the two identified diagrams give homotopy equivalent modules. -/
theorem typeAGenericEquivalent_of_diagramEquiv (e : DiagramEquiv H H')
    (hs' : TypeAGenericEquivalent H' H') : TypeAGenericEquivalent H H' := fun V h₁ h₂ h₃ =>
  let ⟨G, hG, hGd, hP⟩ := e.holdsForGenericStructure hs' V h₁ h₂ h₃
  ⟨G, hG, hGd, fun J hJ W k₁ k₂ k₃ =>
    let ⟨G', hG', hGd', hP'⟩ := hP J hJ W k₁ k₂ k₃
    ⟨G', hG', hGd', fun J' hJ' M M' hM hM' =>
      hP' J' hJ' M M' (e.isTypeAModule_pushStructure hM) hM'⟩⟩

/-- **Independence of the structure is carried along** an identification of diagrams. -/
theorem typeAGenericEquivalent_self_of_diagramEquiv (e : DiagramEquiv H H')
    (hs' : TypeAGenericEquivalent H' H') : TypeAGenericEquivalent H H := fun V h₁ h₂ h₃ =>
  let ⟨G, hG, hGd, hP⟩ := e.holdsForGenericStructure hs' V h₁ h₂ h₃
  ⟨G, hG, hGd, fun J hJ W k₁ k₂ k₃ =>
    let ⟨G', hG', hGd', hP'⟩ := e.holdsForGenericStructure (hP J hJ) W k₁ k₂ k₃
    ⟨G', hG', hGd', fun J' hJ' M M' hM hM' =>
      hP' J' hJ' M M' (e.isTypeAModule_pushStructure hM) (e.isTypeAModule_pushStructure hM')⟩⟩

end FloerTheory.BorderedInvariance

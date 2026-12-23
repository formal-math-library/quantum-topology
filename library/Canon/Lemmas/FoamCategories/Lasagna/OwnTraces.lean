/-
The map of an isotopy of the plane is made of the traces of the isotopy itself.
-/
import Canon.Lemmas.FloerLinks.Sweep.Components
import Canon.Lemmas.FloerLinks.TraceMatching.MarkedEnds
import Canon.Lemmas.FoamCategories.Lasagna.TracingEvent

/-!
# The map of an isotopy and its own traces

`FoamCat.IsIsotopyMap` takes the traces of an isotopy followed by a second one that leaves the
resolutions of the second diagram in place at the end.  The map does not depend on the second
isotopy, and if the traces of the isotopy itself are foams, it is made of them.

## Main results

* `FoamCat.IsIsotopyMap.toFun_eq`: an isotopy has at most one map.
* `FoamCat.isIsotopyMap_iff_isTracingMap`: if the traces of an isotopy are foams, its map is the one
  made of these traces.
-/

open GlFoam

namespace FoamCat

variable {N : ℕ} {D D' : DrawnDiagram} {ψ : PlaneIsotopy}
  {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {f g : GradedChainMap N D D' 0}

/-- On matched resolutions the map of an isotopy is that of any foam that is the trace of an isotopy
with the same end. -/
theorem IsIsotopyMap.component_eq (h : IsIsotopyMap ψ σ f) {φ : PlaneIsotopy} {r : D.State}
    {r' : D'.State} (hr : ∀ c, (r c : ℕ) = r' (σ c))
    (hφ : Set.EqOn (φ.toFun 1) (ψ.toFun 1) (webSupport (D.resolution r)))
    {W : FoamBetween (D.resolution r) (D'.resolution r')} (hW : IsTraceFoam φ W) :
    f.component r r' = renumberSign σ r • StateSpace.foamMap N ℤ W := by
  obtain ⟨χ, hχ, hu, -, -, hf⟩ := Supplements.IsIsotopyMap.exists_isTracingMap h
  obtain ⟨V, hV, e⟩ := (hf r r').2 hr
  rw [e, FloerLinks.TraceMatching.foamMap_eq_of_eqOn N hu (fun x hx =>
    have hx := Supplements.markedSupport_subset_webSupport hu r hx
    (hχ r hx).trans (hφ hx).symm) hV hW]

/-- **An isotopy has at most one map**: it does not depend on the second isotopy, whose end leaves
the resolutions in place, nor on the foams. -/
theorem IsIsotopyMap.toFun_eq (hf : IsIsotopyMap ψ σ f) (hg : IsIsotopyMap ψ σ g) (i : ℤ) :
    f.toFun i = g.toFun i := by
  obtain ⟨φ, hφ, -, -, -, hg⟩ := Supplements.IsIsotopyMap.exists_isTracingMap hg
  refine FloerLinks.Sweep.component_ext (fun r r' => ?_) i
  by_cases hr : ∀ c, (r c : ℕ) = r' (σ c)
  · obtain ⟨W, hW, e⟩ := (hg r r').2 hr
    rw [e, hf.component_eq hr (hφ r) hW]
  · obtain ⟨χ, -, -, -, -, hf⟩ := Supplements.IsIsotopyMap.exists_isTracingMap hf
    push Not at hr
    rw [(hf r r').1 hr, (hg r r').1 hr]

/-- **The map of an isotopy is made of its own traces**, if these are foams. -/
theorem isIsotopyMap_iff_isTracingMap
    (hψ : ∀ r r', (∀ c, (r c : ℕ) = r' (σ c)) →
      ∃ W : FoamBetween (D.resolution r) (D'.resolution r'), IsTraceFoam ψ W) :
    IsIsotopyMap ψ σ f ↔ IsTracingMap ψ σ f := by
  refine ⟨fun h => ?_, IsTracingMap.isIsotopyMap⟩
  obtain ⟨φ, -, hD, hD', -, hf⟩ := Supplements.IsIsotopyMap.exists_isTracingMap h
  refine ⟨hD, hD', h.1, fun r r' => ⟨(hf r r').1, fun hr => ?_⟩⟩
  obtain ⟨W, hW⟩ := hψ r r' hr
  exact ⟨W, hW, h.component_eq hr (fun _ _ => rfl) hW⟩

end FoamCat

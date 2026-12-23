/-
The isotopy classes of curve diagrams of the proofs are the official isotopy classes.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.IsotopyIff
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Basic
import Canon.Published2.MarkedSurface.IsotopyClass

/-!
# Isotopy classes of curve diagrams

Every official transverse multicurve is officially isotopic to one whose curves are inner curves,
and two diagrams of the proofs are isotopic exactly if they are officially isotopic.  So the isotopy
classes of the diagrams of the proofs are the official isotopy classes of transverse multicurves.

## Main results

* `Published2.Links.MarkedSurface.classEquiv`: the bijection.
-/

noncomputable section

open Set Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

open Canon.MarkedSurface (CurveDiagram DiagramClass)

variable {S : Canon.MarkedSurface} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- The curves of an official multicurve, numbered. -/
theorem exists_map_eq (X : TransverseMulticurve (𝓡∂ 2) (S.marked : Set S.carrier)) :
    ∃ (n : ℕ) (c : Fin n → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)) (h : _),
      X = ⟨Finset.univ.val.map c, h⟩ := by
  obtain ⟨X, hX⟩ := X
  obtain ⟨n, c, rfl⟩ : ∃ (n : ℕ) (c : Fin n → _), Finset.univ.val.map c = X :=
    ⟨X.toList.length, X.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  exact ⟨n, c, hX, rfl⟩

/-- **Isotopy classes.**  The isotopy class of a diagram of the proofs, as an official isotopy class
of transverse multicurves.  This is a bijection. -/
def classEquiv : DiagramClass S ≃
    TransverseMulticurve.IsotopyClass (𝓡∂ 2) (S.marked : Set S.carrier) :=
  .ofBijective (Quot.map toTransverseMulticurve
      fun _ _ => isIsotopic_iff_toTransverseMulticurve.1) <| by
    obtain ⟨P, hP⟩ := exists_isPush_boundary S
    refine ⟨?_, ?_⟩
    · choose n c h hc using exists_map_eq (S := S)
      let f : TransverseMulticurve.IsotopyClass (𝓡∂ 2) (S.marked : Set S.carrier) →
          DiagramClass S := Quot.lift (fun X => Quot.mk _ (hP.diagram (h X))) fun X Y hXY =>
        Quot.sound (hP.isIsotopic_diagram (by rwa [← hc, ← hc]))
      refine Function.LeftInverse.injective (g := f) ?_
      rintro ⟨D⟩
      have h1 := hP.isIsotopic_diagram (h := h (toTransverseMulticurve D))
        (h' := (toTransverseMulticurve D).transverse)
        (by rw [← hc]; exact isIsotopic_iff_toTransverseMulticurve.1 (.refl D))
      exact Quot.sound (h1.trans _ _ _ (hP.isIsotopic_diagram_toMarkedCurve D).symm)
    · rintro ⟨X⟩
      obtain ⟨n, c, h, rfl⟩ := exists_map_eq X
      exact ⟨Quot.mk _ (hP.diagram h), (Quot.sound (hP.isIsotopic_toTransverseMulticurve h)).symm⟩

/-- The official class of a diagram of the proofs is that of its official multicurve. -/
theorem classEquiv_mk (D : CurveDiagram S) :
    classEquiv (Quot.mk _ D) = .mk (toTransverseMulticurve D) :=
  rfl

end Published2.Links.MarkedSurface

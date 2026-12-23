/-
Distinguished generators span the homology on windows that single them out.
-/
import Canon.Lemmas.FloerTheory.ContactClass.Proofs.GeneratorClass
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.SignedClasses
import Canon.Lemmas.FurtherProofs.ContactClass.PageAdmissible
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook

/-!
# Distinguished generators and windows

The distinguished generator of a contact diagram is a cycle for all orientations.  So it spans the
homology on windows in which no other generator has points, and moves that join such windows keep
its classes over the integers.

## Main results

* `FurtherProofs.ContactClass.IsBookGenerator.isContactDiagram`: diagrams of an open book are
  contact diagrams.
* `FurtherProofs.ContactClass.spansWindows_of_isContactDiagram`: the generator spans.
* `FurtherProofs.ContactClass.JoinsWindows.keepsClasses_of_isContactDiagram`: it has the same
  classes as the generator that the other windows single out.
-/

open Set FloerAnalysis HeegaardFloer Manifold3 OrderDual
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (IsPageTurn)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

section Book

variable {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {π : M → ℂ} {δ c : ℝ}
  {F : Fin d → ℝ × ℝ → M} {H : ℝ → M ≃ₜ M} {D : AnalyticDiagram (-o)} {x : D.Generator}

/-- The genus of a diagram of an open book is the number of strips. -/
theorem IsBookGenerator.genus_eq (h : IsBookGenerator T π δ F H c D x) : D.genus = d := by
  obtain ⟨e, -⟩ := h
  simpa using Fintype.card_congr e

/-- The distinguished generator of a diagram of an open book is that of a contact diagram. -/
theorem IsBookGenerator.isContactDiagram (h : IsBookGenerator T π δ F H c D x)
    (hα : IsSupportingOpenBook o α L π) (hH : IsPageTurn L π H) : IsContactDiagram o α D x := by
  obtain ⟨e, p, hD, hx, hp⟩ := h
  obtain ⟨y, q, hy, hqy, hq⟩ := hD.exists_isContactDiagram hα hH
  have h1 : p = q := funext fun i =>
    D.isDiagram.complexStructure.isEmbedding.injective ((hp i).trans (hq i).symm)
  rwa [show x = y from Subtype.ext (hx.symm.trans (h1 ▸ hqy))]

end Book

variable [CompactSpace M] [ConnectedSpace M] {w : M} {s : Manifold.VectorFieldClass (𝓡 3) M}
  {v v' : FloerVertex (reversedBased o w) Flavour.hat s} {x : v.diagram.Generator}
  {x' : v'.diagram.Generator} {κ : Type*} {W W' : κ → Set M}

/-- **The distinguished generator** of a contact diagram spans the homology on windows that single it
out. -/
theorem spansWindows_of_isContactDiagram (hx : IsContactDiagram o α v.diagram x)
    (hs : x ∈ v.diagram.spinGenerators s) (hW : meeting v.diagram W = {x}) : SpansWindows W v x := by
  refine ⟨hs, fun or => ?_⟩
  obtain ⟨e, he, -⟩ := FloerTheory.ContactClass.existsUnique_isGeneratorClass_integral v x hx
    (isAdmissible_of_isContactDiagram hx) hs or
  have h1 : windows W v (toDual univ) = {⟨x, hs⟩} := by
    refine Subset.antisymm (fun y hy => Subtype.ext (hW.subset fun k => hy ⟨k, trivial⟩)) ?_
    rintro _ rfl
    exact fun k => hW.superset rfl k
  rw [h1]
  exact spans_hatChain (HasClass.cycle he)

/-- **Distinguished generators** that joined windows single out have the same classes. -/
theorem JoinsWindows.keepsClasses_of_isContactDiagram
    (h : JoinsWindows (windows W v) (windows W' v')) (hx : IsContactDiagram o α v.diagram x)
    (hW : meeting v.diagram W = {x}) (hW' : meeting v'.diagram W' = {x'}) :
    KeepsClasses v x v' x' := fun hs => by
  have h1 := spansWindows_of_isContactDiagram hx hs hW
  exact h.keepsClasses h1 (h.spansWindows (j := id) h1 (hW.superset rfl) hW'.subset) hs

end FurtherProofs.ContactClass

end

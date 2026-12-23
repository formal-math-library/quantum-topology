import Canon.FloerAnalysis.Diagram
import Canon.Other.Proofs.Floer.Heegaard.Domain

/-!
# Generators of Heegaard diagrams

For the proofs a generator of a system of curves is a choice of one point on every alpha curve such
that these points lie on the beta curves, one on each. The official generators of a diagram are the
common points of the two tori in the symmetric product of its surface. Forgetting the order of the
points identifies the two notions.

## Main definitions

* `Published2.Links.HeegaardDiagram.curves`: the curves and base points of an official diagram, as a
  system of curves of the proofs.

## Main results

* `Published2.Links.HeegaardDiagram.generatorEquiv`: for every system of curves with disjoint alpha
  curves the generators correspond to the common points of the two tori.
* `Published2.Links.HeegaardDiagram.diagramGeneratorEquiv`: the generators of an official diagram.
-/

open Set Function
open Canon.Floer.Heegaard

noncomputable section

namespace Published2.Links.HeegaardDiagram

/-- **Generators.** For a system of curves with pairwise disjoint alpha curves, the generators of
the proofs correspond to the common points of the tori of the alpha and of the beta curves in the
symmetric product: a generator goes to the unordered tuple of its points. -/
def generatorEquiv {S : Type*} [TopologicalSpace S] {m k : ℕ} (H : CurveSystem S m k)
    (hα : Pairwise (Disjoint on H.alpha)) :
    H.Generator ≃ ↥(HeegaardFloer.torus H.alpha ∩ HeegaardFloer.torus H.beta) :=
  Equiv.ofBijective
    (fun x => ⟨SymmetricProductSpace.mk x.point, ⟨x.point, fun i => by
        obtain ⟨σ, hσ⟩ := x.exists_perm
        exact (hσ i).1, rfl⟩, by
        obtain ⟨σ, hσ⟩ := x.exists_perm
        exact ⟨x.point ∘ σ.symm, fun j => by simpa using (hσ (σ.symm j)).2,
          ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ.symm, rfl⟩).symm⟩⟩)
    ⟨fun x y h => by
      obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (congrArg Subtype.val h)
      obtain ⟨τ, hτ⟩ := x.exists_perm
      obtain ⟨ρ, hρ⟩ := y.exists_perm
      refine CurveSystem.Generator.ext (funext fun i => ?_)
      have hi : σ i = i := by
        by_contra hne
        have h1 := (hρ i).1
        rw [hσ] at h1
        exact disjoint_left.1 (hα hne) (hτ (σ i)).1 h1
      rw [hσ, comp_apply, hi],
    fun ⟨t, ⟨p, hp, hpt⟩, q, hq, hqt⟩ => by
      obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 (hqt.trans hpt.symm)
      exact ⟨⟨p, σ, fun i => ⟨hp i, hσ ▸ hq (σ i)⟩⟩, Subtype.ext hpt⟩⟩

/-- The point of the symmetric product of a generator is the unordered tuple of its points. -/
theorem coe_generatorEquiv {S : Type*} [TopologicalSpace S] {m k : ℕ} (H : CurveSystem S m k)
    (hα : Pairwise (Disjoint on H.alpha)) (x : H.Generator) :
    (generatorEquiv H hα x : SymmetricProductSpace S m) = SymmetricProductSpace.mk x.point :=
  rfl

/-- The circles and the base points of a diagram on a Riemann surface, as a system of curves of the
proofs. -/
def curves (D : FloerAnalysis.PointedDiagram) : CurveSystem D.Surface D.d D.k :=
  ⟨range ∘ D.lower, range ∘ D.upper, D.w⟩

/-- **The generators of a diagram.** The generators of the proofs for the circles of a diagram on a
Riemann surface are the official generators of the diagram. -/
def diagramGeneratorEquiv (D : FloerAnalysis.PointedDiagram) :
    (curves D).Generator ≃ D.Generator :=
  generatorEquiv (curves D) D.lower_disjoint

end Published2.Links.HeegaardDiagram

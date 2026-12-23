/-
Graphs in the product of two lasagna algebras.
-/
import Canon.Lemmas.KhovanovStudies.SurvivingClass.ProductTheory
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Many.Keeps

/-!
# Graphs in the product of two lasagna algebras

Linear maps between the modules of two lasagna algebras commute with the maps of a diagram if and
only if the diagram keeps the graphs of these linear maps, which are submodules of the modules of
the product.

## Main results

* `Lasagna.Theory.keeps_graph`: a diagram with which the linear maps commute keeps their graphs.
* `Lasagna.Theory.Keeps.evaluate_comm`: linear maps commute with a diagram that keeps their graphs.
-/

open KhovanovStudies.ProductTheory

noncomputable section

namespace Lasagna.Theory

variable {k : Type} [CommRing k] {N : ℕ} {A B : Theory.{0} k N}
  {θ : ∀ K p, A.space K p →ₗ[k] B.space K p} {ι : Type} [Fintype ι] {L : ι → SphereLink}
  {T : SphereLink} {D : Diagram L T}

/-- Linear maps that commute with the map of a diagram, for one order of its balls, have graphs that
the diagram keeps. -/
theorem keeps_graph (o : LinearOrder ι)
    (h : ∀ (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
      θ T _ (A.evaluate D d v) = B.evaluate D d fun i => θ (L i) (d i) (v i)) :
    (prodTheory A B).Keeps (fun K p => (θ K p).graph) D := by
  apply keeps_of_order o
  exact fun d v hv => (congrArg (B.evaluate D d) (funext hv)).trans (h d fun i => (v i).1).symm

/-- Linear maps commute with the maps of a diagram that keeps their graphs. -/
theorem Keeps.evaluate_comm (h : (prodTheory A B).Keeps (fun K p => (θ K p).graph) D)
    [LinearOrder ι] (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)) :
    θ T _ (A.evaluate D d v) = B.evaluate D d fun i => θ (L i) (d i) (v i) :=
  Eq.symm (h d (fun i => (v i, θ _ _ (v i))) fun _ => rfl)

end Lasagna.Theory

end

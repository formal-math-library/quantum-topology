/-
Triples of families of circles with a product of Floer classes that is not zero.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.Triples

/-!
# Products that are not zero

For three families of circles of a multi-diagram and a set of generators of the first two we ask
whether a cycle of such generators and some cycle of the last two families have a product that is
no boundary.

## Main definitions

* `FurtherProofs.ContactClass.IsNonzeroProduct`: for given paths and a family over the triangle.
* `FurtherProofs.ContactClass.HasNonzeroProduct D i j l S`: for some of them.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherProofs.FloerNaturality
open scoped ENNReal TensorProduct

noncomputable section

namespace FurtherProofs.ContactClass

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- For the paths `P`, `Q`, `R` at the vertices of the triangle of the families `i`, `j`, `l` and
the family `K` over it a cycle of generators in `S` and a cycle of the last two families have a
product that is no boundary. -/
def IsNonzeroProduct (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (P Q R : D.PathOn) (K : D.FamilyOn)
    (S : Set (D.Generator i j)) : Prop :=
  ∃ (x : D.Generator i j →₀ ZMod 2) (z : D.Generator j l →₀ ZMod 2), (x.support : Set _) ⊆ S ∧
    (D.pair i j hij).hatDifferential P x = 0 ∧ (D.pair j l hjl).hatDifferential Q z = 0 ∧
      triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K (x ⊗ₜ z) ∉
        LinearMap.range ((D.pair i l hil).hatDifferential R)

/-- For some data, regular paths at the vertices of the triangle of the families `i`, `j`, `l` and a
regular family over it a cycle of generators in `S` and a cycle of the last two families have a
product that is no boundary. -/
def HasNonzeroProduct [Fact (1 ≤ (3 : ℝ≥0∞))] (D : MultiDiagram N) (i j l : Fin N)
    (S : Set (D.Generator i j)) : Prop :=
  ∃ (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (Δ : MultiAnalyticData D) (P Q R : D.PathOn)
    (K : D.FamilyOn), Δ.IsRegularPath 3 i j hij P ∧ Δ.IsRegularPath 3 j l hjl Q ∧
      Δ.IsRegularPath 3 i l hil R ∧ IsFamilyOver Δ i j l P Q R K ∧
        IsNonzeroProduct hij hjl hil P Q R K S

end FurtherProofs.ContactClass

end

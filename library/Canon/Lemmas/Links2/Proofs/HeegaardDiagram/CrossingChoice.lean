/-
Choices of crossings and the generators of a pointed Heegaard diagram.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerAnalysis.SURG.LabelParity

/-!
# Generators as choices of crossings

For a count of generators the proofs describe them by a permutation and, on each circle of the
second family, a crossing with the circle of the first family that the permutation gives.  The
official generators are the common points of the two tori in the symmetric product of the surface.
Forgetting the order of the crossings identifies the two notions.

## Main definitions

* `Published2.Links.HeegaardDiagram.crossingChoiceEquiv`: the generators of two families of curves.
* `Published2.Links.HeegaardDiagram.diagramChoiceEquiv`: the generators of an official diagram.
-/

open Set Function
open FloerAnalysis.Surgery (CrossingChoice)

noncomputable section

namespace Published2.Links.HeegaardDiagram

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {A B : Fin d → Set S}

/-- **Choices of crossings.**  Let the sets of the family `A` be disjoint, and those of the family
`B`, and let `row` and `col` say which two sets meet in a crossing.  The choices of crossings of the
proofs correspond to the common points of the two tori: a choice goes to the unordered tuple of its
crossings. -/
def crossingChoiceEquiv (hA : Pairwise (Disjoint on A)) (hB : Pairwise (Disjoint on B))
    {row col : ↥((⋃ i, A i) ∩ ⋃ j, B j) → Fin d} (hrow : ∀ q, (q : S) ∈ A (row q))
    (hcol : ∀ q, (q : S) ∈ B (col q)) :
    CrossingChoice row col ≃ ↥(HeegaardFloer.torus A ∩ HeegaardFloer.torus B) :=
  have hA' : ∀ x : CrossingChoice row col, ∀ j, ((x.2 j).1 : S) ∈ A (x.1 j) := fun x j =>
    (congrArg A (x.2 j).2.1).subset (hrow _)
  have hB' : ∀ x : CrossingChoice row col, ∀ j, ((x.2 j).1 : S) ∈ B j := fun x j =>
    (congrArg B (x.2 j).2.2).subset (hcol _)
  Equiv.ofBijective
    (fun x => ⟨SymmetricProductSpace.mk fun j => ((x.2 j).1 : S),
      ⟨fun i => ((x.2 (x.1.symm i)).1 : S), fun i => by simpa using hA' x (x.1.symm i),
        ((SymmetricProductSpace.mk_eq_mk_iff (fun j => ((x.2 j).1 : S)) _).2
          ⟨x.1.symm, rfl⟩).symm⟩,
      ⟨fun j => ((x.2 j).1 : S), hB' x, rfl⟩⟩)
    ⟨fun x y h => by
      obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (congrArg Subtype.val h)
      have hxy : ∀ j, ((y.2 j).1 : S) = (x.2 j).1 := fun j => by
        have h1 : ((y.2 j).1 : S) = (x.2 (σ j)).1 := congrFun hσ j
        have h2 : σ j = j := by
          by_contra hne
          exact disjoint_left.1 (hB hne) (hB' x (σ j)) (h1 ▸ hB' y j)
        rw [h1, h2]
      obtain ⟨p, x⟩ := x
      obtain ⟨p', y⟩ := y
      obtain rfl : p = p' := Equiv.ext fun j => by
        rw [← (x j).2.1, ← (y j).2.1, Subtype.ext (hxy j)]
      exact congrArg _ (funext fun j => Subtype.ext (Subtype.ext (hxy j).symm)),
    fun ⟨t, ⟨p, hp, hpt⟩, q, hq, hqt⟩ => by
      obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 (hpt.trans hqt.symm)
      have hmem : ∀ j, p (σ j) ∈ (⋃ i, A i) ∩ ⋃ j, B j := fun j =>
        ⟨mem_iUnion.2 ⟨_, hp (σ j)⟩, mem_iUnion.2 ⟨j, hq j⟩⟩
      refine ⟨⟨σ, fun j => ⟨⟨_, hmem j⟩, ?_, ?_⟩⟩, Subtype.ext hqt⟩
      · by_contra hne
        exact disjoint_left.1 (hA hne) (hrow ⟨_, hmem j⟩) (hp (σ j))
      · by_contra hne
        exact disjoint_left.1 (hB hne) (hcol ⟨_, hmem j⟩) (hq j)⟩

/-- The generator of a choice of crossings is the unordered tuple of the crossings. -/
theorem coe_crossingChoiceEquiv (hA : Pairwise (Disjoint on A)) (hB : Pairwise (Disjoint on B))
    {row col : ↥((⋃ i, A i) ∩ ⋃ j, B j) → Fin d} (hrow : ∀ q, (q : S) ∈ A (row q))
    (hcol : ∀ q, (q : S) ∈ B (col q)) (x : CrossingChoice row col) :
    (crossingChoiceEquiv hA hB hrow hcol x : SymmetricProductSpace S d) =
      SymmetricProductSpace.mk fun j => ((x.2 j).1 : S) :=
  rfl

/-- **The generators of a diagram.**  For the circles of a pointed Heegaard diagram on a Riemann
surface the choices of crossings of the proofs are the official generators. -/
def diagramChoiceEquiv (D : FloerAnalysis.PointedDiagram)
    {row col : ↥((⋃ i, range (D.lower i)) ∩ ⋃ j, range (D.upper j)) → Fin D.d}
    (hrow : ∀ q, (q : D.Surface) ∈ range (D.lower (row q)))
    (hcol : ∀ q, (q : D.Surface) ∈ range (D.upper (col q))) :
    CrossingChoice row col ≃ D.Generator :=
  crossingChoiceEquiv D.lower_disjoint D.upper_disjoint hrow hcol

end Published2.Links.HeegaardDiagram

/-
The choices of a complex structure and a path for one embedded diagram, read on the diagram.
-/
import Canon.Lemmas.FurtherNotions.JoinedChoices.Agreement

/-!
# The choices of one embedded diagram

A complex structure and a nearly symmetric path for an embedded diagram `D` are read on `D` as a
field of endomorphisms on its surface and a path of such fields on the unordered tuples of distinct
points.  Close choices are close for the `C^∞` topology on these pairs.

## Main definitions

* `FurtherNotions.StructurePair D`: the pairs of a field and a path.
* `FurtherNotions.IsChoice D p E K`: the pair `p` is the choice `(E, K)`.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherNotions

variable {X : BasedThreeManifold} {D E : AnalyticDiagram X.orientation}

/-- The open set of the unordered tuples of distinct points of the surface. -/
def distinctTuples (D : AnalyticDiagram X.orientation) : TopologicalSpace.Opens D.SymProduct :=
  ⟨interior (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ, isOpen_interior⟩

/-- The pairs of a field of endomorphisms on the surface of the diagram `D` and a path of such
fields on the unordered tuples of distinct points, with the `C^∞` topology: in a convergent sequence
both converge with all derivatives, uniformly on compact sets. -/
abbrev StructurePair (D : AnalyticDiagram X.orientation) : Type _ :=
  EndomorphismField 𝓘(ℝ, ℂ) D.Surface ×
    EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) (distinctTuples D)

/-- The pair `p` is *the choice* `(E, K)` of a complex structure and a path of nearly symmetric
almost complex structures for the embedded diagram `D`, read on `D`. -/
def IsChoice (D : AnalyticDiagram X.orientation) (p : StructurePair D)
    (E : AnalyticDiagram X.orientation) (K : E.StructurePath) : Prop :=
  IsNearlySymmetricPathFor SymmetricProductSpace.mk E.nearDiagonal E.metric K ∧
    ∃ (h : D.Surface ≃ₜ E.Surface) (F : D.SymProduct → E.SymProduct), AgreeUpToStructure D E h F ∧
      (∀ x v, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x (p.1 x v) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x v)) ∧
      ∀ (r : ℝ) (x : distinctTuples D) v,
        mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) F x (p.2 r x v) =
          K r (F x) (mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) F x v)

/-- The tuples of distinct points are those without a repeated point. -/
theorem coe_distinctTuples (D : AnalyticDiagram X.orientation) :
    (distinctTuples D : Set D.SymProduct) = (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ := by
  refine IsOpen.interior_eq ?_
  have h1 : (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ =
      SymmetricProductSpace.mk '' {p | Function.Injective p} := by
    refine Set.ext fun x => ⟨fun hx => ?_, ?_⟩
    · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
      exact ⟨p, not_not.1 fun h => hx ⟨p, h, rfl⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩ ⟨r, hr, hrq⟩
      obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hrq
      exact hr ((σ.injective_comp r).1 hq)
  have h2 : {p : Fin (D.genus + 1 - 1) → D.Surface | Function.Injective p} =
      ⋂ i, ⋂ j, {p | i ≠ j → p i ≠ p j} := Set.ext fun p => by
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i j hij => h.ne hij, fun h i j hij => by_contra fun hne => h i j hne hij⟩
  rw [h1, h2]
  refine SymmetricProductSpace.isOpenMap_mk _
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_)
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)

end FurtherNotions

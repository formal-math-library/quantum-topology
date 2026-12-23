/-
Lemmas only: the parts of the non-vanishing theorem for Stein fillable structures.
-/
import Canon.HeegaardFloer.ContactClass.Cobordism
import Canon.Lemmas.FloerTheory.TriangleEdges.Reduction
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.Basic
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.TurnedTriple

/-!
# The parts of the non-vanishing theorem

The class of an open book is the value of the map of its turned two-handle at the generator of the
plus group of the fibred manifold.  So it is enough that this group is as stated and that the
triples of the two-handle have products that are not zero.  Both are properties of one surgery on
the binding.

## Main definitions

* `FurtherProofs.ContactClass.HasCyclicPlusGroup S`: the plus group of the fibred manifold.
* `FurtherProofs.ContactClass.HasNonzeroProducts S`: the triples have products that are not zero.
* `FurtherProofs.ContactClass.HasIntegralValues S`: the values of maps are reductions.

## Main results

* `FurtherProofs.ContactClass.isMap_unique_turned`: a triple has at most one map.
-/

open Set Manifold3 HeegaardFloer FloerAnalysis
open FloerTheory.TriangleEdges (triple)
open scoped Manifold ContDiff Polynomial ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

section Unique

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}

/-- **A turned two-handle triple has at most one map** for each `Spin^c` structure on the triangles,
and at most one for all of them together. -/
theorem isMap_unique_turned (σ : TurnedTwoHandleTriple h D₀ J₀ D J) {G₀ : Set D₀.Generator}
    {G : Set D.Generator}
    {m m' : D₀.homology J₀ Flavour.hat G₀ →ₗ[(ZMod 2)[X]] D.homology J Flavour.hat G}
    {s : Option (TriangleSpinClass (range ∘ D₀.lower) (range ∘ D₀.upper) (range ∘ σ.third))}
    (hm : σ.IsMap G₀ G m s) (hm' : σ.IsMap G₀ G m' s) : m = m' := by
  have := INV.compactSpace_surface D₀.isDiagram
  obtain ⟨J₂, ⟨⟨θ, hθ⟩, h₁⟩, -, h₂⟩ := (hm.and_of_compactSpace hm').exists_path
  obtain ⟨L, hL, hL'⟩ := FloerTheory.TriangleEdges.exists_family_and
    (σ.exists_isNearlySymmetric.imp fun _ h => h.1)
    (σ.exists_isNearlySymmetric.imp fun _ h => h.2.1) (h₁ θ hθ) (h₂ θ hθ)
  exact hL.unique hL'

end Unique

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {π : X.carrier → ℂ}

/-- The plus group over the integers of the fibred manifold of the surgery, turned around, in the
canonical structure: it is infinite cyclic, and a homogeneous hat class that goes to a generator
exists and is unique up to sign. -/
def HasCyclicPlusGroup (S : BindingSurgery X K π) : Prop :=
  ∀ D₀ : AnalyticDiagram (-S.result.orientation), 0 < D₀.genus → D₀.HoldsForGenericPath fun J₀ =>
    IsAdmissibleDiagram univ D₀.lower D₀.upper {D₀.basepoint} → ∀ or₀ : D₀.Orientations,
      Nonempty (D₀.integralHomology or₀ J₀ Flavour.plus
        (D₀.spinGenerators S.canonicalClass) ≃+ ℤ) ∧
      (∃ a, D₀.IsHomogeneousGenerator or₀ J₀ (D₀.spinGenerators S.canonicalClass) a) ∧
      ∀ a b, D₀.IsHomogeneousGenerator or₀ J₀ (D₀.spinGenerators S.canonicalClass) a →
        D₀.IsHomogeneousGenerator or₀ J₀ (D₀.spinGenerators S.canonicalClass) b → a = b ∨ a = -b

/-- Every triple of the two-handle has a product that is not zero on the generators of the canonical
structure. -/
def HasNonzeroProducts [Fact (1 ≤ (3 : ℝ≥0∞))] (S : BindingSurgery X K π) : Prop :=
  ∀ (D₀ : AnalyticDiagram (-S.result.orientation)) (J₀ : D₀.StructurePath)
    (D : AnalyticDiagram (-X.orientation)) (J : D.StructurePath)
    (σ : TurnedTwoHandleTriple S.isTwoHandle D₀ J₀ D J),
    HasNonzeroProduct (triple σ.toTripleData (pos_of_turnedTwoHandle σ)) 0 1 2
      (D₀.spinGenerators S.canonicalClass)

/-- For generic paths and some orientations of the two diagrams the map of a triple carries
reductions of classes over the integers to such reductions. -/
def HasIntegralValues (S : BindingSurgery X K π) : Prop :=
  ∀ (D₀ : AnalyticDiagram (-S.result.orientation)) (D : AnalyticDiagram (-X.orientation)),
    D₀.HoldsForGenericPath fun J₀ => D.HoldsForGenericPath fun J =>
      ∀ (σ : TurnedTwoHandleTriple S.isTwoHandle D₀ J₀ D J)
        (m : D₀.homology J₀ Flavour.hat (D₀.spinGenerators S.canonicalClass) →ₗ[(ZMod 2)[X]]
          D.homology J Flavour.hat univ),
        σ.IsMap (D₀.spinGenerators S.canonicalClass) univ m →
          ∃ (or₀ : D₀.Orientations) (or : D.Orientations),
            ∀ (a : D₀.integralHomology or₀ J₀ Flavour.hat (D₀.spinGenerators S.canonicalClass))
              (g : D₀.homology J₀ Flavour.hat (D₀.spinGenerators S.canonicalClass)),
              IsModTwoReduction a g → ∃ c : D.integralHomology or J Flavour.hat univ,
                AnalyticDiagram.ReducesModTwo c (m g)

end FurtherProofs.ContactClass

end

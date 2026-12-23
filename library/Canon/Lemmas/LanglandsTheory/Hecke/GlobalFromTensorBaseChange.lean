import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.LanglandsTheory.Family.GlobalFromUniversalValues
import Canon.Lemmas.LanglandsTheory.Hecke.UniversalMiddle

/-!
# The automorphic family from base change of tensor products

The automorphic family is a coCartesian fibration when half-twisted objects have edges with
universal values and half-twisted ends over all operators, these edges are initial, and, over a
generating class of first operators, the changes of spaces under the positions of the middle
level satisfy base change of tensor products.

## Main results

* `LanglandsTheory.isCoCartesianFibration_globalAutomorphicFamily_of_tensorBaseChange`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  [Quasicategory (DGAlgebra k)] [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- **The automorphic family is a coCartesian fibration** when half-twisted objects have edges
with universal values and half-twisted ends over all operators, these edges are initial, and over
a generating class of first operators the changes under the positions of the middle level satisfy
base change of tensor products. -/
theorem isCoCartesianFibration_globalAutomorphicFamily_of_tensorBaseChange
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (lift : ∀ x : (globalHeckeSheaves χ hχ) _⦋0⦌,
      IsHalfTwistedOnCurve χ hχ x ∧
          IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ x) →
        ∀ f : (nerve HeckeActionOperad.{u + 1}) _⦋1⦌,
          (nerve HeckeActionOperad.{u + 1}).δ 1 f = (globalProjection χ hχ).app _ x →
            ∃ e, (globalHeckeSheaves χ hχ).δ 1 e = x ∧
              (IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 0 e) ∧
                IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _
                  ((globalHeckeSheaves χ hχ).δ 0 e))) ∧
              (globalProjection χ hχ).app _ e = f ∧ IsUniversalGlobalEdge χ hχ e)
    (initial : ∀ e, IsUniversalGlobalEdge χ hχ e → IsInitialGlobalEdge χ hχ e)
    (G : MorphismProperty HeckeActionOperad.{u + 1})
    (gen : ∀ ⦃a b : HeckeActionOperad.{u + 1}⦄ (f : a ⟶ b), G.multiplicativeClosure f)
    (change : ∀ (t : (globalHeckeSheaves χ hχ) _⦋2⦌) ⦃a b : HeckeActionOperad.{u + 1}⦄
      (f : a ⟶ b), G f →
        (globalProjection χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 2 t) = ComposableArrows.mk₁ f →
          ∀ c, ∃ (T : PartTransport (globalOperations χ hχ)
              (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
              (initialPush (σ := t.1) c))
            (S : Fin (middlePart (σ := t.1) c).leaves.card → Hecke.PartSquare T),
              (∀ i, (S i).left = Hecke.leafStart i) ∧ (∀ i, (S i).right = Hecke.leafEnd i) ∧
                (Hecke.partsChange T S).IsTensorBaseChange
                  (isCoCartesianFamily_moduleFamilyProj (k := k))) :
    IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ) :=
  isCoCartesianFibration_globalAutomorphicFamily_of_universalValues χ hχ hG lift initial G gen
    fun t _ _ f hf ht h₂ c =>
      have ⟨_, S, hl, hr, hS⟩ := change t f hf ht c
      Hecke.isUniversalValue_initialPush_of_edge _ (leftFibrations_globalOperations χ hχ hG) t h₂
        c S hl hr hS

end LanglandsTheory

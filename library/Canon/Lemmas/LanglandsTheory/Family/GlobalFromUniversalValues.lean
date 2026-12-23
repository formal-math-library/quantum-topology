import Canon.Lemmas.LanglandsTheory.Family.GlobalFromLifts
import Canon.Lemmas.LanglandsTheory.Family.UniversalComposites
import Canon.Lemmas.LanglandsTheory.Hecke.CompositeLifts

/-!
# The automorphic family from universal values

The automorphic family is a coCartesian fibration when every half-twisted object has over every
operator an edge with universal values and a half-twisted end, such edges are initial, and, for
the operators of a class that generates all operators, their values at the start of a further
operator are universal over the maps to its outputs.

## Main results

* `LanglandsTheory.isCoCartesianFibration_globalAutomorphicFamily_of_universalValues`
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
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- An edge of the sheaves on the global spaces with universal values at its outputs. -/
abbrev IsUniversalGlobalEdge (e : (globalHeckeSheaves χ hχ) _⦋1⦌) : Prop :=
  IsUniversalEdge (globalOperations χ hχ)
    (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k) e

/-- **The automorphic family is a coCartesian fibration** when half-twisted objects have edges
with universal values and half-twisted ends over all operators, these edges are initial, and over
a generating class of first operators the values at the middle level are universal over the maps
to the outputs. -/
theorem isCoCartesianFibration_globalAutomorphicFamily_of_universalValues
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
    (merge : ∀ (t : (globalHeckeSheaves χ hχ) _⦋2⦌) ⦃a b : HeckeActionOperad.{u + 1}⦄
      (f : a ⟶ b), G f →
        (globalProjection χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 2 t) = ComposableArrows.mk₁ f →
          IsUniversalGlobalEdge χ hχ ((globalHeckeSheaves χ hχ).δ 2 t) →
            ∀ c, IsUniversalValue t.2.2 (initialPush c)
              ((SubOperation.toFinPtd t.1).map (finalPush c))) :
    IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ) := by
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have hp : IsCoCartesianFibration (moduleFamilyProj k) := isCoCartesianFibration_moduleFamilyProj k
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have hW := leftFibrations_globalOperations χ hχ hG
  have hinner := innerFibration_proj_of_leftFibration _ _ hW hp hpart
  refine CompositeLifts.isCoCartesianFibration_of_generators
    ⟨innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι _).mem hinner.mem⟩
    (L := fun e => IsUniversalGlobalEdge χ hχ e.1)
    (fun e he => fillsHornsOverEdge_fullSubcomplex
      (fillsHornsOverEdge_of_isInitialEdge (e := e.1) hp
        (extendsFromSpines_of_leftFibration hW hp hpart) (initial _ he)))
    (fun x f hf => ?_) G gen
    fun t a b f hf ht h₂ h₀ =>
      isUniversalEdge_composite hW t.1 h₀ (merge t.1 f hf ht h₂)
  obtain ⟨e, he₁, he₀, hef, he⟩ := lift x.1 ((vertex_mem_fullSubcomplex_iff _).1 x.2) f hf
  have hx := he₁ ▸ (vertex_mem_fullSubcomplex_iff _).1 x.2
  exact ⟨⟨e, mem_fullSubcomplex_of_edge (Edge.mk' e) hx he₀⟩, Subtype.ext he₁, hef, he⟩

end LanglandsTheory

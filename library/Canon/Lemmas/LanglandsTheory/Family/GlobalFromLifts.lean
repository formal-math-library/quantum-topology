import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.LocallyCoCartesian
import Canon.Lemmas.LanglandsSpectral.HK.Family.InitialEdgeTriangle
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursLeft
import Canon.Lemmas.LanglandsSpectral.HK.Family.SpineExtends

/-!
# The automorphic family from initial edges

A full subfamily of an inner fibration is a coCartesian fibration as soon as it has lifts that fill
horns over their images among all objects and these lifts are closed under composition.  For the
automorphic family such lifts are the initial edges of all sheaves with a half-twisted end: their
horns fill as sections extend from spines.

## Main results

* `LanglandsTheory.isCoCartesianFibration_fullSubcomplex_of_locally`: for full subfamilies.
* `LanglandsTheory.isCoCartesianFibration_globalAutomorphicFamily_of_initialEdges`: for the
  automorphic family.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral

noncomputable section

namespace LanglandsTheory

section Full

variable {X S : SSet.{u}} {p : X ⟶ S} {P : Set (X _⦋0⦌)}

/-- An edge between objects of a full subfamily fills horns over its image there when it does
among all objects. -/
theorem fillsHornsOverEdge_fullSubcomplex {e : (InfinityCat.fullSubcomplex X P : SSet.{u}) _⦋1⦌}
    (h : FillsHornsOverEdge p e.1) : FillsHornsOverEdge ((InfinityCat.fullSubcomplex X P).ι ≫ p) e := by
  intro n σ₀ hσ₀ hd
  obtain ⟨τ, h₁, h₂⟩ := h n (σ₀ ≫ (InfinityCat.fullSubcomplex X P).ι) (by rw [Category.assoc, hσ₀]; rfl)
    (congrArg Subtype.val hd)
  obtain ⟨σ, h₃, h₄⟩ := isCoCartesianEdge_fullSubcomplex_ι _ _ n σ₀ τ h₁.symm hd
  exact ⟨σ, h₃, (Category.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ p) h₄).trans h₂)⟩

/-- **A full subfamily is a coCartesian fibration** when it has lifts that fill horns over their
images among all objects, closed under composition. -/
theorem isCoCartesianFibration_fullSubcomplex_of_locally (hp : InnerFibration p)
    {L : X _⦋1⦌ → Prop} (hloc : ∀ e, L e → FillsHornsOverEdge p e)
    (lift : ∀ x ∈ P, ∀ f : S _⦋1⦌, S.δ 1 f = p.app _ x →
      ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ X.δ 0 e ∈ P ∧ p.app _ e = f ∧ L e)
    (comp : ∀ t : X _⦋2⦌, L (X.δ 2 t) → L (X.δ 0 t) → L (X.δ 1 t)) :
    IsCoCartesianFibration ((InfinityCat.fullSubcomplex X P).ι ≫ p) := by
  refine isCoCartesianFibration_of_locally (L := fun e => L e.1)
    ⟨innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι P).mem hp.mem⟩
    (fun e he => fillsHornsOverEdge_fullSubcomplex (hloc _ he)) (fun x f hf => ?_)
    fun t h₂ h₀ => comp t.1 h₂ h₀
  obtain ⟨e, he₁, he₀, hef, he⟩ := lift x.1 ((vertex_mem_fullSubcomplex_iff _).1 x.2) f hf
  have hx : X.δ 1 e ∈ P := he₁ ▸ (vertex_mem_fullSubcomplex_iff _).1 x.2
  exact ⟨⟨e, mem_fullSubcomplex_of_edge (Edge.mk' e) hx he₀⟩, Subtype.ext he₁, hef, he⟩

end Full

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- An initial edge of the sheaves on the global spaces. -/
abbrev IsInitialGlobalEdge (e : (globalHeckeSheaves χ hχ) _⦋1⦌) : Prop :=
  IsInitialEdge (globalOperations χ hχ)
    (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k) e

/-- **The automorphic family is a coCartesian fibration** when every half-twisted object has, over
every operator, an initial edge of sheaves with a half-twisted end, and composites of initial
edges are initial. -/
theorem isCoCartesianFibration_globalAutomorphicFamily_of_initialEdges
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (lift : ∀ x : (globalHeckeSheaves χ hχ) _⦋0⦌,
      IsHalfTwistedOnCurve χ hχ x ∧
          IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ x) →
        ∀ f : (nerve HeckeActionOperad.{u + 1}) _⦋1⦌,
          (nerve HeckeActionOperad.{u + 1}).δ 1 f =
              (globalProjection χ hχ).app _ x →
            ∃ e, (globalHeckeSheaves χ hχ).δ 1 e = x ∧
              (IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 0 e) ∧
                IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _
                  ((globalHeckeSheaves χ hχ).δ 0 e))) ∧
              (globalProjection χ hχ).app _ e = f ∧
              IsInitialGlobalEdge χ hχ e)
    (comp : ∀ t : (globalHeckeSheaves χ hχ) _⦋2⦌,
      IsInitialGlobalEdge χ hχ ((globalHeckeSheaves χ hχ).δ 2 t) →
        IsInitialGlobalEdge χ hχ ((globalHeckeSheaves χ hχ).δ 0 t) →
          IsInitialGlobalEdge χ hχ ((globalHeckeSheaves χ hχ).δ 1 t)) :
    IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ) := by
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have hp : IsCoCartesianFibration (moduleFamilyProj k) := isCoCartesianFibration_moduleFamilyProj k
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have hW := leftFibrations_globalOperations χ hχ hG
  exact isCoCartesianFibration_fullSubcomplex_of_locally
    (innerFibration_proj_of_leftFibration _ _ hW hp hpart)
    (fun e he => fillsHornsOverEdge_of_isInitialEdge (e := e) hp
      (extendsFromSpines_of_leftFibration hW hp hpart) he)
    lift comp

end LanglandsTheory

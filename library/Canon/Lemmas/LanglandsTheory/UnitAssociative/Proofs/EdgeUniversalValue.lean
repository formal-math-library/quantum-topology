import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily
import Canon.Lemmas.LanglandsTheory.Family.Proofs.InitialFromUniversalValues
import Canon.Lemmas.LanglandsTheory.Family.UniversalComparison
import Canon.Lemmas.LanglandsTheory.Family.UniversalEdge

/-!
# LocallyCoCartesian edges of half-twisted crystals have universal values

When the chains with roots form a left fibration and tuples of crystals at the start of an
operator have universal arrows to pullbacks, an edge with universal values leads from the start of
a locally coCartesian edge of the half-twisted crystals over that operator.  It is initial, so
with a half-twisted end it is locally coCartesian too, and the given edge has universal values.

## Main results

* `LanglandsTheory.isUniversalEdge_of_isLocallyCoCartesianEdge`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry Limits DerivedGeometry InfinityCat ClassicalLanglands LanglandsStatement
  LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

variable (k H X) in
/-- An edge of crystals on the local spaces has at each output a value universal over the identity
of its position. -/
abbrev IsUniversalLocalEdge (e : (localHeckeSheaves k H X) _⦋1⦌) : Prop :=
  IsUniversalEdge
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k) e

/-- **A locally coCartesian edge of half-twisted crystals has universal values**, from universal
arrows to pullbacks over its operator, when the edges with universal values from its start have
half-twisted ends. -/
theorem isUniversalEdge_of_isLocallyCoCartesianEdge
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    {e : (automorphicFamily k H X : SSet.{u + 1}) _⦋1⦌}
    (he : IsLocallyCoCartesianEdge (automorphicFamily.proj k H X) e)
    (hU : HasUniversalPushes
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      e.1.1)
    (hend : ∀ e' : (localHeckeSheaves k H X) _⦋1⦌,
      (localHeckeSheaves k H X).δ 1 e' = (localHeckeSheaves k H X).δ 1 e.1 →
      e'.1 = e.1.1 → IsUniversalLocalEdge k H X e' →
        IsHalfTwisted ((localHeckeSheaves k H X).δ 0 e')) :
    IsUniversalLocalEdge k H X e.1 := by
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have hp : IsCoCartesianFibration (moduleFamilyProj k) := isCoCartesianFibration_moduleFamilyProj k
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have hW := leftFibrations_localOperations hL
  obtain ⟨s, hs, h₁, hu⟩ := exists_edge_isUniversalValue (σ := e.1.1) hp hW hpart hU
    ((localHeckeSheaves k H X).δ 1 e.1) rfl
  let e' : (localHeckeSheaves k H X) _⦋1⦌ := ⟨e.1.1, s, hs⟩
  have hu' : IsUniversalLocalEdge k H X e' := fun c => hu c (𝟙 _) fun i => ⟨i, rfl⟩
  have hfill : FillsHornsOverEdge (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) e' :=
    fillsHornsOverEdge_of_isInitialEdge hp (extendsFromSpines_of_leftFibration hW hp hpart)
      (isInitialEdge_of_isBoxInitial hW hp hpart e' fun c =>
        isBoxInitial_of_isUniversalValue hW hs c (hu' c))
  have hstart : (localHeckeSheaves k H X).δ 1 e' ∈ {x | IsHalfTwisted x} :=
    h₁.symm ▸ (vertex_mem_fullSubcomplex_iff _).1
      ((automorphicFamily k H X : SSet.{u + 1}).δ 1 e).2
  have hmem : e' ∈ (automorphicFamily k H X).obj (op ⦋1⦌) :=
    mem_fullSubcomplex_of_edge (Edge.mk' e') hstart (hend e' h₁ rfl hu')
  have : InnerFibration (correspondenceFamily.proj
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)) :=
    innerFibration_proj_of_leftFibration _ _ hW hp hpart
  exact isUniversalEdge_of_locallyCoCartesian hp.1
    ⟨innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι _).mem InnerFibration.mem⟩
    (e' := ⟨e', hmem⟩) he (fillsHornsOverEdge_fullSubcomplex hfill) rfl (Subtype.ext h₁) hu'

end LanglandsTheory

end

import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.GroundRestrictionLift

/-!
# Connective algebras over the ground ring are algebras over themselves

When restriction of algebras over themselves to the ground ring gives an equivalence onto the
algebra objects of connective complexes, it is fully faithful as a map to the algebras over the
ground ring, and every connective one of these receives an invertible edge to a restriction.

## Main results

* `LanglandsSpectral.isFullyFaithful_groundRestriction_of_isEquivalence`
* `LanglandsSpectral.exists_isInvertibleEdge_groundRestriction`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]
  {U : (algebraFamily k : SSet.{u + 1}) ⟶ (groundAlgebras k : SSet.{u + 1})}
  {G : DGAlgebra k ⟶ (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})}
  (hG : G ≫ connectiveAlgebrasMap k =
    (unitAlgebras k ≫ U) ≫ (algebraFamilyFibreIso (algebraVertex (groundSemifree k))).hom)
  (hGe : IsEquivalence G)

include hG hGe

/-- **Restriction of algebras over themselves to the ground ring is fully faithful.** -/
theorem isFullyFaithful_groundRestriction_of_isEquivalence :
    InfinityCat.IsFullyFaithful (unitAlgebras k ≫ U) := by
  have := quasicategory_groundAlgebras k
  have := quasicategory_dgAlgebra k
  have := (isSymmetricMonoidal_connectiveVectProj k).isCoCartesianFibration.1
  have : Quasicategory (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) :=
    quasicategory_commutativeAlgebras (q := connectiveVectProj k)
  let Φ := algebraFamilyFibreIso (algebraVertex (groundSemifree k))
  have : Quasicategory (commutativeAlgebras (vectProj k) : SSet.{u + 1}) :=
    quasicategory_of_iso Φ
  rw [← Category.comp_id (unitAlgebras k ≫ U), ← Φ.hom_inv_id, ← Category.assoc, ← hG]
  exact isFullyFaithful_comp_of_quasicategory
    (isFullyFaithful_comp_of_quasicategory hGe.isFullyFaithful
      (isFullyFaithful_of_isFullInclusion (isFullInclusion_connectiveAlgebrasMap k)))
    (isEquivalence_of_isIso Φ.inv).isFullyFaithful

/-- **Every connective algebra over the ground ring is the restriction of an algebra over
itself.** -/
theorem exists_isInvertibleEdge_groundRestriction (b : (groundAlgebras k : SSet.{u + 1}) _⦋0⦌)
    (hb : (groundAlgebras k).ι.app _ b ∈ connectiveAlgebras k) :
    ∃ (A : (DGAlgebra k) _⦋0⦌) (e : Edge b ((unitAlgebras k ≫ U).app _ A)),
      InfinityCat.IsInvertibleEdge e := by
  have := quasicategory_groundAlgebras k
  have := (isSymmetricMonoidal_connectiveVectProj k).isCoCartesianFibration.1
  have : Quasicategory (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) :=
    quasicategory_commutativeAlgebras (q := connectiveVectProj k)
  let Φ := algebraFamilyFibreIso (algebraVertex (groundSemifree k))
  let x := Φ.hom.app _ b
  have hx : ((commutativeAlgebraForget (vectProj k)).app _ x).1 ∈ connectiveTuples k := by
    have h : ((commutativeAlgebraForget (vectProj k)).app _ x).1.1 =
        (algebraFamilyForget k).app _ b.1 :=
      congrArg (fun φ => φ.app (op ⦋0⦌) b)
        (algebraFamilyFibreIso_forget (algebraVertex (groundSemifree k)))
    show ∀ a, ∀ i : ℤ, i < 0 → ((tupleOf ((commutativeAlgebraForget
      (vectProj k)).app _ x).1.1).obj a).toDGModule.HomologyVanishes i
    rw [h]
    exact hb
  obtain ⟨g, hg⟩ := exists_lift_connectiveAlgebras k
    (SSet.const (X := (Δ[0] : SSet.{u + 1})) x) fun v => by rwa [SSet.const_app_vertex]
  let z := g.app _ (stdSimplex.obj₀Equiv.symm 0)
  have hz : (connectiveAlgebrasMap k).app _ z = x :=
    (congrArg (fun φ => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hg).trans
      (SSet.const_app_vertex _ _)
  obtain ⟨-, -, Ψ, -, hΨ⟩ := hGe
  obtain ⟨j⟩ := vertexIso_app_of_areNaturallyEquivalent hΨ z
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso j.symm
  let A := Ψ.app _ z
  let e' := (e.map (connectiveAlgebrasMap k)).map Φ.inv
  have h₁ : Φ.inv.app _ ((connectiveAlgebrasMap k).app _ z) = b :=
    (congrArg (Φ.inv.app _) hz).trans (Φ.hom_inv_id_app_apply _ _)
  have h₂ : Φ.inv.app _ ((connectiveAlgebrasMap k).app _ (G.app _ A)) =
      (unitAlgebras k ≫ U).app _ A :=
    (congrArg (fun φ => Φ.inv.app (op ⦋0⦌) (φ.app (op ⦋0⦌) A)) hG).trans
      (Φ.hom_inv_id_app_apply _ _)
  exact ⟨A, e'.ofEq h₁ h₂, InfinityCat.isInvertibleEdge_of_edge_eq (f := e') rfl
    (IsInvertibleEdge.map (IsInvertibleEdge.map he _) _)⟩

end LanglandsSpectral

end

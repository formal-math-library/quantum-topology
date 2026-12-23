import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableSquares
import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.DGTransports
import Canon.Lemmas.LanglandsTheory.Hecke.UniversalMiddle

/-!
# Squares of the positions of a middle level

Over a triangle of operators there are squares of transports from transport of objects at all
positions of the middle level under an output, on one transport, such that at each position whose
square of operations is a pullback of objects over reduced algebras the map to the fibre product
with the cylinder as path is a pointwise equivalence.

## Main results

* `LanglandsTheory.Hecke.exists_leafSquares`: the squares.
* `LanglandsTheory.Hecke.IsObjectTransport.isUniversallyLeftAdjointable`: their adjointability.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a))

/-- Transports from transport of objects are universally left adjointable with transport of
objects. -/
theorem IsObjectTransport.isUniversallyLeftAdjointable [Algebra ℚ k]
    [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] {n : ℕ}
    {σ : ComposableArrows O n} {x y : SubOperation π σ} {f : x ⟶ y} {T : PartTransport ω a f}
    (hT : IsObjectTransport hlift hfac hc hW T)
    (hU : Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (operationTransport p hlift hfac ((SubOperation.toOperation σ).map f)))) :
    Prestack.IsUniversallyLeftAdjointable (targetMap hW T) := by
  have hiso : ∀ {A B : Prestack k} (e : A ≅ B), Prestack.IsPointwiseEquivalence e.hom := by
    intro A B e
    have : IsIso (Prestack.Hom.points e.hom) :=
      ⟨Prestack.Hom.points e.inv, congrArg (fun m => Prestack.Hom.points m) e.hom_inv_id,
        congrArg (fun m => Prestack.Hom.points m) e.inv_hom_id⟩
    exact Prestack.isPointwiseEquivalence_of_rlp fun _ _ _ _ => inferInstance
  refine hU.of_square (hiso (operationFibreIso hlift hfac hc hW _).symm)
    (hiso (operationFibreIso hlift hfac hc hW _).symm) ?_
  rw [hT.1]
  simp [transportPoints]

include hc hW in
/-- **Squares at all positions of the middle level**, on one transport, with comparisons to the
fibre products where the operations form a pullback of objects. -/
theorem exists_leafSquares {σ : ComposableArrows O 2} (d : Fin (π.obj (σ.obj 2)).card) :
    ∃ (T : PartTransport ω a (initialPush (σ := σ) d))
      (S : Fin (middlePart (σ := σ) d).leaves.card → PartSquare T),
      (∀ i, (S i).left = leafStart i) ∧ (∀ i, (S i).right = leafEnd i) ∧
      IsObjectTransport hlift hfac hc hW T ∧
      ∀ i, IsObjectPullback p ((SubOperation.toOperation σ).map (initialPush d))
          ((SubOperation.toOperation σ).map (toLeafStart i))
          ((SubOperation.toOperation σ).map (leafPush i))
          ((SubOperation.toOperation σ).map (toLeafEnd i)) →
        IsObjectTransport hlift hfac hc hW (S i).leftTransport ∧
        IsObjectTransport hlift hfac hc hW (S i).pushTransport ∧
        IsObjectTransport hlift hfac hc hW (S i).rightTransport ∧
        ∃ φ : operationPrestack ω a hW ((SubOperation.toOperation σ).obj (initialPart d)) ⟶
            Prestack.fibreProduct (targetMap hW (S i).pushTransport)
              (targetMap hW (S i).rightTransport),
          φ ≫ Prestack.fibreProduct.fst _ _ = targetMap hW (S i).leftTransport ∧
          φ ≫ Prestack.fibreProduct.snd _ _ = targetMap hW T ∧
          Prestack.Hom.points φ ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy
            (targetMap hW (S i).pushTransport).hom (targetMap hW (S i).rightTransport).hom =
              (S i).cylinder ∧
          Prestack.IsPointwiseEquivalence φ := by
  obtain ⟨T, hT⟩ := exists_isObjectTransport hlift hfac hc hW (initialPush (σ := σ) d)
  have hsq : ∀ i : Fin (middlePart (σ := σ) d).leaves.card,
      toLeafStart i ≫ leafPush i = initialPush d ≫ toLeafEnd i := fun i =>
    Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  have key : ∀ i : Fin (middlePart (σ := σ) d).leaves.card, ∃ S : PartSquare T,
      S.left = leafStart i ∧ S.right = leafEnd i ∧
      (IsObjectPullback p ((SubOperation.toOperation σ).map (initialPush d))
          ((SubOperation.toOperation σ).map (toLeafStart i))
          ((SubOperation.toOperation σ).map (leafPush i))
          ((SubOperation.toOperation σ).map (toLeafEnd i)) →
        IsObjectTransport hlift hfac hc hW S.leftTransport ∧
        IsObjectTransport hlift hfac hc hW S.pushTransport ∧
        IsObjectTransport hlift hfac hc hW S.rightTransport ∧
        ∃ φ : operationPrestack ω a hW ((SubOperation.toOperation σ).obj (initialPart d)) ⟶
            Prestack.fibreProduct (targetMap hW S.pushTransport)
              (targetMap hW S.rightTransport),
          φ ≫ Prestack.fibreProduct.fst _ _ = targetMap hW S.leftTransport ∧
          φ ≫ Prestack.fibreProduct.snd _ _ = targetMap hW T ∧
          Prestack.Hom.points φ ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy
            (targetMap hW S.pushTransport).hom (targetMap hW S.rightTransport).hom =
              S.cylinder ∧
          Prestack.IsPointwiseEquivalence φ) := by
    intro i
    by_cases hP : IsObjectPullback p ((SubOperation.toOperation σ).map (initialPush d))
        ((SubOperation.toOperation σ).map (toLeafStart i))
        ((SubOperation.toOperation σ).map (leafPush i))
        ((SubOperation.toOperation σ).map (toLeafEnd i))
    · obtain ⟨S, hl, hr, h₁, h₂, h₃, h⟩ :=
        exists_transportSquare hlift hfac hc hW (toLeafStart i) (leafPush i) (toLeafEnd i)
          (hsq i) hP hT
      exact ⟨S, hl, hr, fun _ => ⟨h₁, h₂, h₃, h⟩⟩
    · exact ⟨partSquare hW T (toLeafStart i) (leafPush i) (toLeafEnd i) (hsq i), rfl, rfl,
        fun h => absurd h hP⟩
  choose S hl hr h using key
  exact ⟨T, S, hl, hr, hT, h⟩

end LanglandsTheory.Hecke

end

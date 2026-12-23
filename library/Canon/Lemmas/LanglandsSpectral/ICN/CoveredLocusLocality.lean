import Canon.Lemmas.DerivedGeometry.Postnikov.AtlasLocality
import Canon.Lemmas.DerivedGeometry.Postnikov.SchemeLocality.UnionLocality
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitSelf
import Canon.Lemmas.LanglandsSpectral.ICN.CoveredLocus

/-!
# Postnikov locality of parts seen on spectra

Along the Postnikov towers and squares and the squares of split extensions all spectra are those
of the algebra.  So a part of a Postnikov local left fibration that contains the targets of edges
out of it and is local for joint surjectivity on spectra is Postnikov local, in particular the
part covered by a family of points.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* II.1, 7.2.

## Main results

* `LanglandsSpectral.isPostnikovLocal_of_isCoverDetected`
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat InfinityCat.LeftLocalization
open SSet (leftFibrations Edge)

noncomputable section

namespace LanglandsSpectral

open DerivedGeometry DerivedGeometry.DGQuotient DerivedGeometry.SquareZeroIdeals

variable {k : Type u} [CommRing k] [Algebra ℚ k] {W : Over (animatedAlgebras k : SSet.{u + 1})}

/-- Locality of a detected part along a member of a family of cones. -/
private theorem isLocalAlong_member_of_detected {J : Type} [SmallCategory J] [IsPreconnected J]
    (c : J) {S₀ : StrictSemifree k} {C : Under S₀ ⥤ (WithInitial J ⥤ CommDGAlgCat.{u} k)}
    {η : underInclusion S₀ ⟶ C.flip.obj WithInitial.star}
    (hl : HasNilpotentRetractions C η)
    (hconn : ∀ l (a : Under S₀), ∀ i < 0, ((C.flip.obj l).obj a).obj.deg i = ⊥)
    (hW : leftFibrations W.hom) {Q : Set (W.left _⦋0⦌)} (hfwd : ∀ x y, Edge x y → x ∈ Q → y ∈ Q)
    (hQ : IsDetectedBySpectra W Q) {S : Under S₀}
    (hloc : SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶
          Over.mk (resolvedDiagram (C.obj S))) W) :
    SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶
          Over.mk (resolvedDiagram (C.obj S)))
      (Over.mk ((InfinityCat.fullSubcomplex W.left Q).ι ≫ W.hom)) := by
  let i : Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶
      Over.mk (resolvedDiagram (C.obj S)) := Over.homMk (nerveMap (shapeIncl.{u} J)) rfl
  have : Mono i.left := mono_nerveMap_shapeIncl.{u} J
  exact SSet.isLocalAlong_of_restricts
    (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (leftFibrations_fullSubcomplex_ι Q hfwd) hW)
    (SSet.restricts_fullSubcomplex i Q ((SSet.isLocalAlong_iff_restricts _ hW).1 hloc)
      fun b hb ↦ forall_mem_cone_of_forall_mem hl hconn hQ c b hb)

/-- Locality of a detected part along the squares of split extensions. -/
private theorem split_isLocalAlong_of_detected (hW : leftFibrations W.hom)
    (hl : IsPostnikovLocal W) {Q : Set (W.left _⦋0⦌)}
    (hfwd : ∀ x y, Edge x y → x ∈ Q → y ∈ Q) (hd : IsDetectedBySpectra W Q) (T : Type u)
    [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N] [Module T N]
    [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (m : ℕ) :
    SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N (m : ℤ)).squareCone)
      (Over.mk ((InfinityCat.fullSubcomplex W.left Q).ι ≫ W.hom)) := by
  obtain ⟨S₀, e, α, hα⟩ := exists_splitFamily_comparison (k := k) T N m
  have hT₀ := squareZeroShift_connective k T N (Int.natCast_nonneg m)
  have hc₁ : ∀ l, ∀ i < 0,
      ((coneFunctor (splitSquareZero k T N (m : ℤ)).squareCone).obj l).obj.deg i = ⊥ := fun l ↦ by
    match l with
    | WithInitial.star => exact hT₀
    | WithInitial.of WalkingCospan.left => exact cover_connective _ hT₀
    | WithInitial.of WalkingCospan.right => exact commQuotient_connective _ hT₀
    | WithInitial.of WalkingCospan.one =>
      exact commQuotient_connective _ (cover_connective _ hT₀)
  have hc₂ := fun l ↦ splitFamily_connective e N m l (Under.mk (𝟙 S₀))
  have hr : HasNilpotentRetractions (splitFamily e N m) (splitUnit e N m) := fun S l ↦
    match l with
    | WithInitial.star => exists_retraction_splitUnit_star e N m S
    | WithInitial.of o =>
      exists_nilpotent_retraction_of_bijective (bijective_splitUnit e N m o S)
  exact (isLocalAlong_resolvedDiagram_iff α hc₁ hc₂ hα
      (W := Over.mk ((InfinityCat.fullSubcomplex W.left Q).ι ≫ W.hom))
      (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
        (leftFibrations_fullSubcomplex_ι Q hfwd) hW)).2
    (isLocalAlong_member_of_detected (S := Under.mk (𝟙 S₀)) WalkingCospan.left hr
      (splitFamily_connective e N m) hW hfwd hd
      ((isLocalAlong_resolvedDiagram_iff α hc₁ hc₂ hα hW).1 (hl.split T N m)))

/-- **Parts seen on spectra of Postnikov local left fibrations are Postnikov local.** -/
theorem isPostnikovLocal_of_isCoverDetected (hW : leftFibrations W.hom) (hl : IsPostnikovLocal W)
    {Q : Set (W.left _⦋0⦌)} (hfwd : ∀ x y, Edge x y → x ∈ Q → y ∈ Q)
    (hQ : IsCoverDetected (animatedAlgebras.piZero k) W.hom Q) :
    IsPostnikovLocal (Over.mk ((InfinityCat.fullSubcomplex W.left Q).ι ≫ W.hom)) where
  tower A hA hs := by
    have hd : IsDetectedBySpectra W Q := fun x y e he ↦
      ⟨hfwd x y e, hQ.mem_of_surjective e he.surjective⟩
    let S₀ : StrictSemifree k := ⟨A, hs⟩
    refine ⟨isLocalAlong_member_of_detected (op 0)
      (fun S l ↦ exists_nilpotent_retraction_of_bijective (bijective_towerUnit S₀ l S))
      (towerFamily_connective S₀) hW hfwd hd (S := Under.mk (𝟙 S₀)) (hl.tower A hA hs).1,
      fun n ↦ isLocalAlong_member_of_detected WalkingCospan.left
      (fun S l ↦ exists_nilpotent_retraction_of_bijective (bijective_squareUnit S₀ n l S))
      (squareFamily_connective S₀ n) hW hfwd hd (S := Under.mk (𝟙 S₀))
        ((hl.tower A hA hs).2 n)⟩
  split T _ _ N _ _ _ _ _ _ m := split_isLocalAlong_of_detected hW hl hfwd
    (fun x y e he ↦ ⟨hfwd x y e, hQ.mem_of_surjective e he.surjective⟩) T N m

end LanglandsSpectral

end

import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SubschemeWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.CommonEmbedding

/-!
# Two closed embeddings of a chart

Let a scheme with a smooth map to a quotient stack be a closed subscheme of two smooth affine
schemes. The duals of the direct images of a complex have the same bounds for their weights on both.

## Main results

* `RefinedNotions.hasPointwiseWeights_dualHomology_embeddedPoint_iff`: a smooth closed subscheme.
* `RefinedNotions.hasPointwiseWeights_dualHomology_of_algEquiv`: two embeddings.
-/

open CategoryTheory DerivedCategory Opposite WebsterWilliamson Weil QuotientStack
open FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace RefinedNotions

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O] [CharZero O] {ℓ : ℕ} [Fact ℓ.Prime]
  [NeZero (ℓ : k)] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O]
  [HasFrobeniusForm ℤ_[ℓ] O] {v : ℤ} {B C : Type} [CommRing B] [CommRing C] [Algebra k B]
  [Algebra k C] [Algebra.Smooth k B] [Algebra.Smooth k C]

/-- The bounds for the weights of the dual on a smooth closed subscheme are those for the dual of
the direct image. -/
theorem hasPointwiseWeights_dualHomology_embeddedPoint_iff {I : Ideal B} {a : C ≃ₐ[k] B ⧸ I}
    {K : Plus (WeilSystem (affineStack k C) F O)}
    (hK : cohomologyProperty (cartesianSystem _ F O) K) :
    (∀ j, HasPointwiseWeights ((dualHomology (affineStack k B) F O ℓ j).obj
      (op ((chartImage F (isSmooth_embeddedPoint (a := a)) O).mapDerivedPlus.obj K)) :)
        (Set.Iic (-v + j))) ↔
    ∀ j, HasPointwiseWeights ((dualHomology (affineStack k C) F O ℓ j).obj (op K) :)
      (Set.Iic (-v + j)) := by
  have : Algebra.Smooth k (B ⧸ I) := .of_equiv a
  have ha : (a : C →ₐ[k] B ⧸ I).toRingHom.FormallySmooth := .of_bijective a.bijective
  have hK' := cohomologyProperty_cartesianSystem_inverseImage (isSmooth_affineMap ha) hK
  let e := (NatIso.mapDerivedPlus (ofPointIso F (isSmooth_embeddedPoint (a := a)) O) ≪≫
    Functor.mapDerivedPlusComp _ _).app K
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · obtain ⟨i⟩ := nonempty_dualHomology_obj_iso (ℓ := ℓ) (isSmooth_affineMap ha) hK j
    exact hasPointwiseWeights_of_inverseImage ha (e := a.symm)
      (AlgHom.ext fun x ↦ a.symm_apply_apply x) ((hasPointwiseWeights_dualHomology_of_chartImage hK'
        (fun j ↦ (h j).of_iso ((dualHomology (affineStack k B) F O ℓ j).mapIso e.op)) j).of_iso i)
  · exact (hasPointwiseWeights_dualHomology_chartImage hK'
      (fun j ↦ hasPointwiseWeights_dualHomology_inverseImage (isSmooth_affineMap ha) hK (h j))
        j).of_iso ((dualHomology (affineStack k B) F O ℓ j).mapIso e.symm.op)

/-- **Two embeddings of a chart**: the bounds for the weights of the duals of the direct images do
not depend on the smooth affine scheme. -/
theorem hasPointwiseWeights_dualHomology_of_algEquiv {I : Ideal B} {J : Ideal C}
    {x : S.Points (B ⧸ I)} (hx : IsSmooth x) {y : S.Points (C ⧸ J)} (hy : IsSmooth y)
    {e : (B ⧸ I) ≃ₐ[k] C ⧸ J} (he : mapPoint (e : B ⧸ I →ₐ[k] C ⧸ J) x = y)
    {K : Plus (WeilSystem S F O)} (hK : cohomologyProperty (cartesianSystem S F O) K)
    (h : ∀ j, HasPointwiseWeights ((dualHomology (affineStack k B) F O ℓ j).obj
      (op ((chartImage F hx O).mapDerivedPlus.obj K)) :) (Set.Iic (-v + j))) (j : ℤ) :
    HasPointwiseWeights ((dualHomology (affineStack k C) F O ℓ j).obj
      (op ((chartImage F hy O).mapDerivedPlus.obj K)) :) (Set.Iic (-v + j)) := by
  obtain ⟨m, n, p, q, hp, hq, hpq⟩ := exists_common_embedding (k := k)
    (f := (e : B ⧸ I →ₐ[k] C ⧸ J).comp (Ideal.Quotient.mkₐ k I)) (g := Ideal.Quotient.mkₐ k J)
    (e.surjective.comp Ideal.Quotient.mk_surjective) Ideal.Quotient.mk_surjective
  let P := MvPolynomial (Fin m ⊕ Fin n) k
  have : Algebra.Smooth k P := ⟨inferInstance, inferInstance⟩
  let a : B ≃ₐ[k] P ⧸ RingHom.ker p := (Ideal.quotientKerAlgEquivOfSurjective hp).symm
  let a' : C ≃ₐ[k] P ⧸ RingHom.ker q := (Ideal.quotientKerAlgEquivOfSurjective hq).symm
  let r : P →ₐ[k] C ⧸ J := (Ideal.Quotient.mkₐ k J).comp q
  let b' : (P ⧸ RingHom.ker r) ≃ₐ[k] C ⧸ J :=
    Ideal.quotientKerAlgEquivOfSurjective (Ideal.Quotient.mk_surjective.comp hq)
  let z : S.Points (P ⧸ RingHom.ker r) := mapPoint (b'.symm : C ⧸ J →ₐ[k] P ⧸ RingHom.ker r) y
  have hz : IsSmooth z := hy.mapPoint _
    (Algebra.Etale.formallyEtale (self := RingHom.Etale.of_bijective b'.symm.bijective))
  have hz' : mapPoint (b' : P ⧸ RingHom.ker r →ₐ[k] C ⧸ J) z = y := by
    rw [← mapPoint_comp]
    exact (congrArg (mapPoint · y) (AlgHom.ext b'.apply_symm_apply)).trans (mapPoint_id y)
  let b : (P ⧸ RingHom.ker r) ≃ₐ[k] B ⧸ I := b'.trans e.symm
  have hz'' : mapPoint (b : P ⧸ RingHom.ker r →ₐ[k] B ⧸ I) z = x := by
    have hb : (b : P ⧸ RingHom.ker r →ₐ[k] B ⧸ I) = (e.symm : C ⧸ J →ₐ[k] B ⧸ I).comp b' := rfl
    rw [hb, mapPoint_comp, hz', ← he, ← mapPoint_comp]
    exact (congrArg (mapPoint · x) (AlgHom.ext e.symm_apply_apply)).trans (mapPoint_id x)
  let i := NatIso.mapDerivedPlus (chartImageComp (F := F) (isSmooth_embeddedPoint (a := a))
    (b := b) (fun c ↦ (AlgEquiv.symm_apply_eq e).2 congr($hpq c).symm) hx hz hz'' O) ≪≫
      Functor.mapDerivedPlusComp _ _
  let i' := NatIso.mapDerivedPlus (chartImageComp (F := F) (isSmooth_embeddedPoint (a := a'))
    (b := b') (fun _ ↦ rfl) hy hz hz' O) ≪≫ Functor.mapDerivedPlusComp _ _
  refine (hasPointwiseWeights_dualHomology_embeddedPoint_iff (a := a')
    (cohomologyProperty_cartesianSystem_chartImage hy hK)).1 (fun j ↦ ?_) j
  exact ((hasPointwiseWeights_dualHomology_embeddedPoint_iff (a := a)
    (cohomologyProperty_cartesianSystem_chartImage hx hK)).2 h j).of_iso
      ((dualHomology (affineStack k P) F O ℓ j).mapIso ((i.app K).symm ≪≫ i'.app K).op)

end RefinedNotions

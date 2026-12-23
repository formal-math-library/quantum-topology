import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FamilyTransposition
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedFamilies
import Canon.InfinityCat.TensoredMappingObject
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.FurtherNotions.MappingSpectrum.RelativeInnerHom
import Canon.Lemmas.SatakeTheory.IndCompletion.TwistedArrowSlice

/-!
# The values of a relative inner Hom are mapping objects

Let `m` be the relative inner Hom of `a : U × C ⟶ C`.  For objects `x` and `y` of `C` the identity
of `m (x, y)` corresponds to a morphism `a (m (x, y), x) ⟶ y`, the evaluation, and this morphism
exhibits `m (x, y)` as the mapping object from `x` to `y`.

See more: Gaitsgory–Rozenblyum, Chapter 1, Section 3.6.1.

## Main results

* `FurtherNotions.exists_isUniversalArrow_of_isEquivalenceOver`: representing arrows.
* `FurtherNotions.IsRelativeInnerHom.exists_isMappingObject`: the values are mapping objects.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits SSet Simplicial Opposite
open InfinityCat InfinityFoundations
open SSet.TwistedArrow SSet.edgewiseSubdivision

noncomputable section

namespace FurtherNotions

/-- If the arrows out of `a` are equivalent over `A` to the arrows from `x` to the values of `G`,
the identity of `a` corresponds to a universal arrow from `x` to `G a`. -/
theorem exists_isUniversalArrow_of_isEquivalenceOver {A X : SSet.{u}} [Quasicategory A]
    [Quasicategory X] {G : A ⟶ X} {a : A _⦋0⦌} {x : X _⦋0⦌} {Z₁ Z₂ : SSet.{u}}
    {i₁ : Z₁ ⟶ edgewiseSubdivision.obj A} {t₁ : Z₁ ⟶ A}
    {i₂ : Z₂ ⟶ edgewiseSubdivision.obj X} {t₂ : Z₂ ⟶ A}
    (h₁ : IsPullback i₁ t₁ A.twistedDiagonal (lift (SSet.const (opObjEquiv.symm a)) (𝟙 A)))
    (h₂ : IsPullback i₂ t₂ X.twistedDiagonal (lift (SSet.const (opObjEquiv.symm x)) G))
    {χ : Z₁ ⟶ Z₂} (hχ : IsEquivalenceOver t₁ t₂ χ) :
    ∃ e : Edge x (G.app _ a), IsUniversalArrow G e := by
  have hA : leftFibrations t₁ := MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
    h₁ (SSet.TwistedArrow.leftFibrations_twistedDiagonal A)
  have hX : leftFibrations t₂ := MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
    h₂ (SSet.TwistedArrow.leftFibrations_twistedDiagonal X)
  -- the identity of `a` and its image
  let v : Z₁ _⦋0⦌ := SSet.yonedaEquiv (h₁.lift (SSet.const (TwistedArrow.idArrow a))
    (SSet.const a) (CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, twistedDiagonal_fst, const_comp, Category.assoc, lift_fst, comp_const,
            TwistedArrow.toOp_idArrow])
      (by rw [Category.assoc, twistedDiagonal_snd, const_comp, Category.assoc, lift_snd,
            Category.comp_id, TwistedArrow.target_idArrow'])))
  have hv : i₁.app _ v = TwistedArrow.idArrow a := by
    rw [← SSet.yonedaEquiv_comp, h₁.lift_fst, yonedaEquiv_const]
  have hv' : t₁.app _ v = a := by
    rw [← SSet.yonedaEquiv_comp, h₁.lift_snd, yonedaEquiv_const]
  have hw : IsStronglyInitial (χ.app _ v) := (leftFibrations.isStronglyInitial_app_iff hA hX χ
    hχ.1 hχ.isWeakEquivalence_onFibre v).2 (SatakeTheory.isStronglyInitial_sourceFibre h₁ hv)
  have hw' : t₂.app _ (χ.app _ v) = a :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hχ.1 _) v).trans hv'
  -- the arrows from `x` to the values of `G`
  let t : TwistedArrow.source x ⟶ X := TwistedArrow.source.target x
  have h₃ := (IsPullback.of_hasPullback t G).paste_horiz
    (IsPullback.of_hasPullback X.twistedDiagonal (lift (SSet.const (opObjEquiv.symm x)) (𝟙 X)))
  rw [show G ≫ lift (SSet.const (opObjEquiv.symm x)) (𝟙 X) =
      lift (SSet.const (opObjEquiv.symm x)) G by
    rw [comp_lift, comp_const, Category.comp_id]] at h₃
  let k := h₂.isoIsPullback _ _ h₃
  let v' := k.hom.app _ (χ.app _ v)
  have hi : IsStronglyInitial v' := (leftFibrations.isStronglyInitial_app_iff_of_rlp
    (MorphismProperty.of_isIso _ k.hom) _).2 hw
  have hva : (pullback.snd t G).app _ v' = a :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (h₂.isoIsPullback_hom_snd _ _ h₃) _)
      (χ.app _ v)).trans hw'
  let ι : (Δ[0] : SSet.{u}) ⟶ source x := source.mk x (SSet.const (idArrow x))
    ((const_comp _ _).trans (congrArg SSet.const (toOp_idArrow x)))
  let s := SSet.yonedaEquiv ι
  have hs : (pullback.fst _ _ : source x ⟶ _).app _ s = idArrow x := by
    rw [← SSet.yonedaEquiv_comp, source.mk_fst, yonedaEquiv_const]
  have hsx : t.app _ s = x := by
    rw [← SSet.yonedaEquiv_comp, source.mk_target, const_comp, yonedaEquiv_const, target_idArrow']
  obtain ⟨φ, -⟩ := exists_edge_out_of_idArrow s ((pullback.fst t G).app _ v') hs
  have key : ∃ e : Edge (t.app _ s) (G.app _ ((pullback.snd t G).app _ v')),
      IsUniversalArrow G e := by
    refine ⟨Edge.mk (t.app _ φ.edge) ?_ ?_, isUniversalArrow_of_isStronglyInitial_pullback
      (MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
        (IsPullback.of_hasPullback _ _) (SSet.leftFibrations_twistedDiagonal X))
      (isStronglyInitial_source hs) v' φ _ rfl hi⟩
    · exact (φ.map t).src_eq
    · exact (φ.map t).tgt_eq.trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := t) (g := G)) _) v')
  rwa [hsx, hva] at key

variable {U C : SSet.{w + 1}} [Quasicategory U] [Quasicategory C] {a : U ⊗ C ⟶ C}
  {m : C.op ⊗ C ⟶ U}

/-- **The value of a relative inner Hom at two objects is their mapping object.** -/
theorem IsRelativeInnerHom.exists_isMappingObject (hm : IsRelativeInnerHom a m) (x y : C _⦋0⦌) :
    ∃ ev : Edge (a.app (op ⦋0⦌) (m.app (op ⦋0⦌) (opObjEquiv.symm x, y), x)) y,
      IsMappingObject a x ev := by
  have : Quasicategory U.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨χ, hχ⟩ := hm
  let z : (C.op ⊗ C) _⦋0⦌ := (opObjEquiv.symm x, y)
  let M : U _⦋0⦌ := m.app (op ⦋0⦌) z
  let b : U.op ⟶ (U ⊗ C).op ⊗ C :=
    lift (opFunctor.map (lift (𝟙 U) (SSet.const x))) (SSet.const y)
  have hp := MorphismProperty.of_isPullback (P := leftHornInclusions.{w + 1}.rlp)
    (IsPullback.of_hasPullback C.twistedDiagonal (opFunctor.map a ▷ C))
    (SSet.leftFibrations_twistedDiagonal C)
  have hq := MorphismProperty.of_isPullback (P := leftHornInclusions.{w + 1}.rlp)
    (IsPullback.of_hasPullback U.twistedDiagonal (relativeHomEnds m))
    (SSet.leftFibrations_twistedDiagonal U)
  have h₁ := isPullback_map_snd C.twistedDiagonal b (m := opFunctor.map a ▷ C)
    (m' := lift (opFunctor.map (tensorWith a x)) (SSet.const y)) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, ← Functor.map_comp]
        rfl
      · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd])
  have h₂ := isPullback_map_snd U.twistedDiagonal b (m := relativeHomEnds m)
    (m' := lift (𝟙 U.op) (SSet.const M)) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, relativeHomEnds, lift_fst, lift_fst_assoc, lift_fst,
          ← Functor.map_comp, lift_fst, CategoryTheory.Functor.map_id]
      · have h : b ≫ opFunctor.map (snd U C) ▷ C = SSet.const z := by
          refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
          · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, ← Functor.map_comp, lift_snd]
            rfl
          · rw [Category.assoc, whiskerRight_snd, lift_snd]
            rfl
        rw [Category.assoc, relativeHomEnds, lift_snd, lift_snd, reassoc_of% h, const_comp])
  obtain ⟨χ', hχ'⟩ := hχ.exists_of_isPullback hp hq h₁ h₂
  obtain ⟨e, he⟩ := hχ'.exists_symm
    (MorphismProperty.of_isPullback (P := leftHornInclusions.{w + 1}.rlp) h₁ hp)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.{w + 1}.rlp) h₂ hq)
  obtain ⟨f, hf⟩ := exists_isUniversalArrow_of_isEquivalenceOver
    (G := opFunctor.map (tensorWith a x)) (a := opObjEquiv.symm M) (x := opObjEquiv.symm y)
    (isPullback_flipIso (𝟙 U.op) (SSet.const M))
    (isPullback_flipIso (opFunctor.map (tensorWith a x)) (SSet.const y)) he
  let f' := unopEdge f
  exact ⟨Edge.mk f'.edge (f'.src_eq.trans (tensorWith_app a x M)) f'.tgt_eq, hf⟩

end FurtherNotions

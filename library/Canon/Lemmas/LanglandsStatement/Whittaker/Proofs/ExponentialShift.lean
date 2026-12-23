import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Proofs.FunctorIso
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.ResolvedPoint
import Canon.Lemmas.LanglandsStatement.SpectralAction.Proofs.OppositeCharacter

/-!
# The shift of the exponential D-module

The source normalises the exponential D-module on the additive group by `add^* exp ≃ exp ⊠ exp`,
where `add^*` is the star inverse image of D-modules.  The inverse image of crystals is the other
one, `add^!`, which is `add^*` shifted by twice the relative dimension of the addition.  So the
source's D-module is the exponential crystal shifted by `-2`.  This is the shift by `-1` of an
object of the heart of the t-structure on D-modules: there the exponential crystal itself has
cohomological degree `-1`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.3.7.

## Main results

* `LanglandsStatement.IsExponentialCrystal.isTensorOf_iff_isPerverse`: the two normalisations of the
  source agree.
* `LanglandsStatement.IsExponentialCrystal.isTensorOf_iff`: they single out the shift by `-2`.
* `LanglandsStatement.IsExponentialCrystal.isPerverse_iff`: the shift by `-1` is in the heart.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet InfinityCat Opposite InfinityCat.Operators MonoidalCategory
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh underlyingPullback structureSheaf qcohProj qcohMonoidal)
open MainEquivalence.VacuumUnique

namespace LanglandsStatement

section Products

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
  {x y z x' y' z' : (QCoh Z : SSet.{u + 1}) _⦋0⦌}

/-- Two sheaves have a tensor product. -/
theorem exists_isTensorOf_pair (x y : (QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    ∃ z : (QCoh Z : SSet.{u + 1}) _⦋0⦌, IsTensorOf (qcohProj Z) ![x.1, y.1] z.1 := by
  have := quasicategory_dgAlgebra k
  obtain ⟨z, hz⟩ := exists_isTensorWith_const x y
  obtain ⟨i⟩ := hz.nonempty_objColour_iso (isCoCartesianFamily_moduleFamilyProj k)
  exact ⟨z, (isTensorOf_pair_iff
    (C := qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Z)).2 ⟨i.symm⟩⟩

/-- **Shifts are products with the shift of the structure sheaf.** -/
theorem isShift_iff_isTensorOf {m : ℤ} {v : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hv : IsShift (QCoh Z : SSet.{u + 1}) m (structureSheaf Z) v) :
    IsShift (QCoh Z : SSet.{u + 1}) m x y ↔ IsTensorOf (qcohProj Z) ![x.1, v.1] y.1 := by
  refine ⟨fun h => ?_, fun h => isShift_tensor_unit hv (isTensorWith_const_of_isTensorOf h)⟩
  obtain ⟨s, hs⟩ := exists_isTensorOf_pair x v
  exact isTensorOf_congr hs ⟨.refl _⟩ ⟨.refl _⟩ ((isShift_tensor_unit hv
    (isTensorWith_const_of_isTensorOf hs)).nonempty_iso (Prestack.isStableCategory_qcoh Z)
      (.refl _) h)

/-- A tensor product with a shift is a shift of the tensor product. -/
theorem isShift_of_isTensorOf_left {m : ℤ} (hx : IsShift (QCoh Z : SSet.{u + 1}) m x x')
    (h : IsTensorOf (qcohProj Z) ![x.1, y.1] z.1)
    (h' : IsTensorOf (qcohProj Z) ![x'.1, y.1] z'.1) : IsShift (QCoh Z : SSet.{u + 1}) m z z' := by
  have := quasicategory_dgAlgebra k
  let C := qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Z
  obtain ⟨v, hv⟩ := exists_isShift_of_isStableCategory (Prestack.isStableCategory_qcoh Z) m
    (structureSheaf Z)
  obtain ⟨i⟩ := (isTensorOf_pair_iff (C := C)).1 ((isShift_iff_isTensorOf hv).1 hx)
  obtain ⟨j⟩ := (isTensorOf_pair_iff (C := C)).1 h
  obtain ⟨j'⟩ := (isTensorOf_pair_iff (C := C)).1 h'
  exact (isShift_iff_isTensorOf hv).2 ((isTensorOf_pair_iff (C := C)).2 ⟨j' ≪≫
    whiskerRightIso i _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (β_ _ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso j.symm _⟩)

/-- **A tensor product of shifts** is a shift of the tensor product. -/
theorem isShift_of_isTensorOf {m n : ℤ} (hx : IsShift (QCoh Z : SSet.{u + 1}) m x x')
    (hy : IsShift (QCoh Z : SSet.{u + 1}) n y y') (h : IsTensorOf (qcohProj Z) ![x.1, y.1] z.1)
    (h' : IsTensorOf (qcohProj Z) ![x'.1, y'.1] z'.1) :
    IsShift (QCoh Z : SSet.{u + 1}) (m + n) z z' := by
  obtain ⟨w, hw⟩ := exists_isTensorOf_pair x' y
  exact isShift_trans (Prestack.isStableCategory_qcoh Z) (isShift_of_isTensorOf_left hx h hw)
    (isShift_of_isTensorOf_left hy (isTensorOf_comm hw) (isTensorOf_comm h'))

end Products

section Values

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
  {x y z : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}

/-- A crystal with the values of the structure sheaf has homology in degree zero alone, where the
algebra has, and there if this is not zero. -/
theorem valueVanishes_iff_of_hasUnitValues (hx : HasUnitValues x)
    {w : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hw : (Prestack.dgPoints.algebra X.deRham).app _ w = algebraVertex R)
    (hR : ∀ q ≠ 0, Subsingleton (R.1.homologyModule q)) [Nontrivial R.1.zeroHomology] (m : ℤ) :
    ValueVanishes X x w m ↔ m ≠ 0 := by
  have key {x x' : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
      (i : hoObj ((Prestack.underlyingEvaluation X.deRham w).app _ x) ≅
        hoObj ((Prestack.underlyingEvaluation X.deRham w).app _ x'))
      (h : ValueVanishes X x' w m) : ValueVanishes X x w m := by
    unfold ValueVanishes at h ⊢
    rw [Prestack.sectionValue_eq_underlyingEvaluation] at h ⊢
    exact forall_tupleOf_of_retract i.retract (fun M => M.HomologyVanishes m)
      (fun g g' hg hN => hN.of_maps g g' hg) h
  obtain ⟨i⟩ := hx w
  have h₀ : ValueVanishes X (structureSheaf X.deRham) w m ↔ m ≠ 0 := by
    unfold ValueVanishes
    rw [Prestack.tupleOf_sectionValue_structureSheaf, hw,
      show algebraOf (algebraVertex R) = R from rfl]
    refine ⟨?_, fun hm a => ?_⟩
    · rintro h rfl
      exact not_unit_homologyVanishes R.1 (h (0 : Fin 1))
    · have := hR m hm
      exact unit_homologyVanishes R.1
  exact ⟨fun h => h₀.1 (key i.symm h), fun h => key i (h₀.2 h)⟩

/-- Only one shift of a crystal with the values of the structure sheaf is a given crystal. -/
theorem eq_of_isShift_of_hasUnitValues (hx : HasUnitValues x) (a : X.obj) [IsReduced (X.p.obj a)]
    [Nontrivial (X.p.obj a)] {m n : ℤ} (h : IsShift (QCoh X.deRham : SSet.{u + 1}) m x y)
    (h' : IsShift (QCoh X.deRham : SSet.{u + 1}) n x y) : m = n := by
  obtain ⟨R, w, -, j, hw, hR⟩ := exists_dgPoint_of_isReduced a
  have : Nontrivial R.1.zeroHomology := j.injective.nontrivial
  have := MainEquivalence.PerverseExamples.valueVanishes_iff_of_isShift h w m
  rw [MainEquivalence.PerverseExamples.valueVanishes_iff_of_isShift h' w m,
    valueVanishes_iff_of_hasUnitValues hx hw hR,
    valueVanishes_iff_of_hasUnitValues hx hw hR] at this
  omega

end Values

section Exponential

variable {k : Type u} [Field k] [CharZero k]
  {e x : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}

/-- Pullbacks of the exponential crystal have the values of the structure sheaf. -/
theorem IsExponentialCrystal.hasUnitValues_pullback (he : IsExponentialCrystal e) {Z : Prestack k}
    (c : Z ⟶ (affineLine k).deRham) : HasUnitValues ((underlyingPullback c).app _ e) := fun d =>
  Prestack.nonempty_iso_value_structureSheaf_of_isFrame d fun M hM j =>
    he.1.exists_isFrame_pullback c d M hM j

variable (k) in
/-- The affine plane. -/
abbrev affinePlane : ClassicalPrestack k :=
  ofFunctor (FunctorToTypes.prod (forget (CommAlgCat.{u} k)) (forget (CommAlgCat.{u} k)))

/-- The inverse image, on the affine plane, of crystals on the affine line along a function. -/
abbrev planePullback (χ : FunctorToTypes.prod (forget (CommAlgCat.{u} k))
    (forget (CommAlgCat.{u} k)) ⟶ forget (CommAlgCat.{u} k)) :
    (QCoh (affineLine k).deRham : SSet.{u + 1}) ⟶ QCoh (affinePlane k).deRham :=
  underlyingPullback (deRhamMap (ofFunctorMap χ))

/-- **The normalisation of the exponential D-module**: among the shifts `x` of the exponential
crystal just that by `-2` satisfies `add^* x ≃ x ⊠ x` for the star inverse image `add^*` of
D-modules, which is the inverse image of crystals shifted by `-2`. -/
theorem IsExponentialCrystal.isTensorOf_iff (he : IsExponentialCrystal e) {n : ℤ}
    (hx : IsShift (QCoh (affineLine k).deRham : SSet.{u + 1}) n e x)
    {y : (QCoh (affinePlane k).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : IsShift (QCoh (affinePlane k).deRham : SSet.{u + 1}) (-2)
      ((planePullback (addition k)).app _ x) y) :
    IsTensorOf (qcohProj (affinePlane k).deRham)
      ![((planePullback FunctorToTypes.prod.fst).app _ x).1,
        ((planePullback FunctorToTypes.prod.snd).app _ x).1] y.1 ↔ n = -2 := by
  have hS := Prestack.isStableCategory_qcoh (affinePlane k).deRham
  have hpull (χ) : IsShift (QCoh (affinePlane k).deRham : SSet.{u + 1}) n
      ((planePullback χ).app _ e) ((planePullback χ).app _ x) :=
    isShift_map (Prestack.isStableCategory_qcoh _) hS
      (Prestack.preservesSmallColimits_underlyingPullback_field _) hx
  have hay := isShift_trans hS (hpull (addition k)) hy
  refine ⟨fun h => ?_, ?_⟩
  · let a : (affinePlane k).obj := ⟨.of k k, (0, 0)⟩
    have : IsReduced ((affinePlane k).p.obj a) := inferInstanceAs (IsReduced k)
    have : Nontrivial ((affinePlane k).p.obj a) := inferInstanceAs (Nontrivial k)
    have := eq_of_isShift_of_hasUnitValues (he.hasUnitValues_pullback _) a (isShift_of_isTensorOf
      (hpull FunctorToTypes.prod.fst) (hpull FunctorToTypes.prod.snd) he.2 h) hay
    omega
  · rintro rfl
    obtain ⟨z, hz⟩ := exists_isTensorOf_pair ((planePullback FunctorToTypes.prod.fst).app _ x)
      ((planePullback FunctorToTypes.prod.snd).app _ x)
    exact isTensorOf_congr hz ⟨.refl _⟩ ⟨.refl _⟩ ((isShift_of_isTensorOf
      (hpull FunctorToTypes.prod.fst) (hpull FunctorToTypes.prod.snd) he.2 hz).nonempty_iso hS
        (.refl _) hay)

variable (k) in
/-- The points of affine space of dimension one are those of the affine line. -/
def affineSpaceOneIso :
    coyoneda.obj (op (affineSpaceRing k 1)) ≅ forget (CommAlgCat.{u} k) :=
  NatIso.ofComponents (fun A => Equiv.toIso
    { toFun := fun f => f.hom ((affineSpaceRingEquiv k 1).symm (MvPolynomial.X 0))
      invFun := fun a => CommAlgCat.ofHom
        ((MvPolynomial.aeval fun _ => a).comp (affineSpaceRingEquiv k 1).toAlgHom)
      left_inv := fun f => CommAlgCat.hom_ext ((AlgHom.cancel_right
        (f := (affineSpaceRingEquiv k 1).symm.toAlgHom)
          (affineSpaceRingEquiv k 1).symm.surjective).1 (MvPolynomial.algHom_ext fun i => by
            rw [Subsingleton.elim i 0]
            exact (congrArg (MvPolynomial.aeval _) ((affineSpaceRingEquiv k 1).apply_symm_apply
              (MvPolynomial.X 0))).trans (MvPolynomial.aeval_X _ _)))
      right_inv := fun a => (congrArg (MvPolynomial.aeval fun _ => a)
        ((affineSpaceRingEquiv k 1).apply_symm_apply (MvPolynomial.X 0))).trans
          (MvPolynomial.aeval_X _ _) }) fun f => rfl

/-- **The degree of the exponential D-module**: among the shifts of the exponential crystal just
that by `-1` is in the heart of the t-structure on D-modules. -/
theorem IsExponentialCrystal.isPerverse_iff [IsAlgClosed k] (he : IsExponentialCrystal e) {n : ℤ}
    (hx : IsShift (QCoh (affineLine k).deRham : SSet.{u + 1}) n e x) :
    IsPerverse (affineLine k) x ↔ n = -1 := by
  have h := isShift_map (Prestack.isStableCategory_qcoh _)
    (Prestack.isStableCategory_qcoh (affineSpacePrestack k 1).deRham)
    (Prestack.preservesSmallColimits_underlyingPullback_field
      (deRhamMap (ofFunctorMap (affineSpaceOneIso k).hom))) hx
  refine (isPerverse_crystalsIso_iff (affineSpaceOneIso k)).symm.trans
    (isPerverse_affineSpace_iff.trans ?_)
  have key (m : ℤ) : ValueVanishes (affineSpacePrestack k 1)
      ((crystalsIso (affineSpaceOneIso k)).hom.app _ x) (affineSpaceChart k 1) m ↔ m - n ≠ 0 := by
    refine (MainEquivalence.PerverseExamples.valueVanishes_iff_of_isShift h _ m).trans ?_
    let e := CommDGAlgCat.zeroHomologyOfAlgebraEquiv k (MvPolynomial (Fin 1) k)
    have : Nontrivial (polynomialDGAlgebra k 1).1.zeroHomology := e.symm.injective.nontrivial
    exact valueVanishes_iff_of_hasUnitValues (R := polynomialDGAlgebra k 1)
      (he.hasUnitValues_pullback _) rfl
      (fun q hq => CommDGAlgCat.subsingleton_homologyModule_ofAlgebra k _ hq) _
  refine ⟨fun hm => ?_, ?_⟩
  · by_contra hn
    exact (key n).1 (hm n (by simpa using hn)) (sub_self n)
  · rintro rfl m hm
    exact (key m).2 (by omega)

/-- **The two descriptions of the exponential D-module in the source agree**: a shift `x` of the
exponential crystal satisfies `add^* x ≃ x ⊠ x`, for the star inverse image, exactly when it is an
object of the heart shifted by `-1`, that is when its suspension `z` is in the heart. -/
theorem IsExponentialCrystal.isTensorOf_iff_isPerverse [IsAlgClosed k] (he : IsExponentialCrystal e)
    {n : ℤ} (hx : IsShift (QCoh (affineLine k).deRham : SSet.{u + 1}) n e x)
    {y : (QCoh (affinePlane k).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : IsShift (QCoh (affinePlane k).deRham : SSet.{u + 1}) (-2)
      ((planePullback (addition k)).app _ x) y)
    {z : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (hz : IsShift (QCoh (affineLine k).deRham : SSet.{u + 1}) 1 x z) :
    IsTensorOf (qcohProj (affinePlane k).deRham)
      ![((planePullback FunctorToTypes.prod.fst).app _ x).1,
        ((planePullback FunctorToTypes.prod.snd).app _ x).1] y.1 ↔ IsPerverse (affineLine k) z := by
  rw [he.isTensorOf_iff hx hy,
    he.isPerverse_iff (isShift_trans (Prestack.isStableCategory_qcoh _) hx hz)]
  omega

end Exponential

end LanglandsStatement

end

import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ComplementDimension
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenParts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.SemiPurity
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.TorsionObjects
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeilConditions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.ClosedQuotient
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Squares

/-!
# Perverse complexes and the cohomology on closed substacks of the quotient

A complex on the quotient of a variety by an affine algebraic group is perverse if the complex on
the variety is. The cohomology sheaves that decide about this may be computed on the quotient: the
map from the variety is smooth, and every chart of the quotient is a retract of a chart of the
variety.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_retract_chart`: the charts.
* `FurtherNotions.WebsterWilliamson.nonempty_homology_closedPart_inverseImage_iso`: the cohomology
  sheaves of the restrictions to a closed substack, for smooth maps.
* `FurtherNotions.WebsterWilliamson.isZero_forgetGroup_iff`: the complexes that vanish.
-/

open AlgebraicGeometry CategoryTheory DerivedCategory Limits Opposite TensorProduct
open WebsterWilliamson QuotientStack StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {k : Type} [Field k] (S : QuotientStack k) [S.IsAlgebraic]

/-- An affine algebraic group has a universal point. -/
theorem exists_universal_group : ∃ (H : Type) (_ : CommRing H) (_ : Algebra k H) (g : S.Group H),
    Algebra.Smooth k H ∧ ∀ (B : Type) [CommRing B] [Algebra k B] (y : S.Group B),
      ∃! f : H →ₐ[k] B, mapGroup f g = y := by
  obtain ⟨G, hG, hG', ⟨e⟩⟩ := IsAlgebraic.exists_group (S := S)
  obtain ⟨⟨H⟩, ⟨i⟩⟩ := essImage_algSpec.2 hG
  have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget _).map i.hom))
  have h : Smooth ((algSpec (.of k)).obj (op H)).hom := by
    rw [← Over.w i.hom]
    exact smooth_comp i.hom.left G.hom
  let g : S.Group H := e.inv.app H i.hom
  refine ⟨H, _, _, g, RingHom.smooth_algebraMap.1 (HasRingHomProperty.Spec_iff.1 h),
    fun B _ _ y ↦ ?_⟩
  let F := algSpec.fullyFaithful (R := .of k)
  let f := (F.preimage (e.hom.app (.of k B) y ≫ i.inv)).unop
  have hf : (algSpec (.of k)).map f.op ≫ i.hom = e.hom.app (.of k B) y := by
    rw [Quiver.Hom.op_unop, F.map_preimage, Category.assoc, i.inv_hom_id]
    exact Category.comp_id _
  have hg (f : H →ₐ[k] B) : mapGroup f g =
      e.inv.app (.of k B) ((algSpec (.of k)).map (CommAlgCat.ofHom f).op ≫ i.hom) :=
    congr($(e.inv.naturality (CommAlgCat.ofHom f)) i.hom).symm
  refine ⟨f.hom, (hg _).trans ((congrArg (e.inv.app (.of k B)) hf).trans
    congr($(e.hom_inv_id_app (.of k B)) y)), fun f' h ↦ ?_⟩
  have hf' : (algSpec (.of k)).map (CommAlgCat.ofHom f').op ≫ i.hom = e.hom.app (.of k B) y := by
    rw [← h, hg]
    exact congr($(e.inv_hom_id_app (.of k B)) _).symm
  exact congr(($(F.map_injective ((cancel_mono i.hom).1 (hf'.trans hf.symm))).unop).hom)

variable [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]

/-- Every chart of an algebraic quotient stack is a retract of a chart of the space. -/
theorem exists_retract_chart (q : Chart S F) :
    ∃ p : Chart S.spaceStack F, Nonempty (Retract q ((chartMap S.isSmooth_fromSpace).obj p)) := by
  obtain ⟨H, _, _, g, _, hg⟩ := exists_universal_group S
  have hx := isUniversal_fromSpace hg q.point
  have : Algebra.FiniteType F (q.ring ⊗[k] H) := .trans (S := q.ring) inferInstance inferInstance
  obtain ⟨⟨σ, s⟩, ⟨h₁, h₂, h₃⟩, -⟩ := hx.existsUnique (.id k q.ring) q.point 1
    ((one_smul _ _).trans (mapPoint_id _).symm)
  refine ⟨hx.chart, ⟨.mk σ 0 (fun a ↦ ?_) 1 ?_ le_rfl, hx.projection S.isSmooth_fromSpace,
    Chart.Hom.ext h₁ (add_zero _) ?_⟩⟩
  · exact congr($h₁ (algebraMap F q.ring a))
  · exact (one_smul (S.Group _) _).trans h₂
  · exact h₃

instance {R : Type} [CommRing R] : (inverseImage (F := F) S.isSmooth_fromSpace R).Faithful where
  map_injective {X _ u v} h := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦ ?_))
    obtain ⟨p, ⟨e⟩⟩ := exists_retract_chart S q.unop
    exact (cancel_epi (e.op.map X.obj).r).1 ((u.hom.naturality e.i.op).trans
      (congr(($h).hom.app (.op p) ≫ _).trans (v.hom.naturality e.i.op).symm))

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ℓ : ℕ} {U V : OpenPart S}

/-- A sheaf is torsion on an open substack if and only if a power of `ℓ` kills its sections on the
charts there. -/
theorem isTorsion_restriction_iff (Y : Charts.WeilSheaf S F R) :
    IsTorsion ℓ ((Charts.restriction F R V).obj Y) ↔ ∃ n : ℕ, ∀ p : Chart S F,
      Charts.openSubstack F V p → ∀ y : Y.obj.obj (.op p), ℓ ^ n • y = 0 := by
  refine exists_congr fun n ↦ ⟨fun h p hp y ↦ ?_, fun h ↦ ?_⟩
  · exact congr(($h).hom.app (.op ⟨p, hp⟩) y)
  · ext p y
    exact h p.unop.1 p.unop.2 y

/-- A sheaf on an algebraic quotient stack is torsion on an open substack if and only if its inverse
image on the space is. -/
theorem isTorsion_restriction_fromSpace_iff [S.IsAlgebraic] (Y : Charts.WeilSheaf S F R) :
    IsTorsion ℓ ((Charts.restriction F R (openPreimage S.fromSpace V)).obj
        ((inverseImage S.isSmooth_fromSpace R).obj Y)) ↔
      IsTorsion ℓ ((Charts.restriction F R V).obj Y) := by
  rw [isTorsion_restriction_iff, isTorsion_restriction_iff]
  refine exists_congr fun n ↦ ⟨fun h q hq y ↦ ?_, fun h p hp y ↦
    h ((chartMap S.isSmooth_fromSpace).obj p) hp y⟩
  obtain ⟨p, ⟨e⟩⟩ := exists_retract_chart S q
  have hy : Y.obj.map e.i.op (Y.obj.map e.r.op y) = y := congr($((e.op.map Y.obj).retract) y)
  have h' : ℓ ^ n • Y.obj.map e.r.op y = 0 := h p (Charts.openSubstack_of_hom F V e.r hq) _
  rw [← hy, ← map_nsmul, h', map_zero]

variable (F R) in
/-- The cohomology sheaves of the restrictions of a complex to a closed substack, on an open part,
do not depend on whether Weil sheaves are sheaves on the charts or projective systems. -/
theorem nonempty_homology_closedPart_toSystem_iso (U V : OpenPart S) (b : Bool) (j : ℤ) :
    Nonempty (Charts.closedPart F R U b ⋙ (openRestriction F R V).mapDerivedPlus ⋙
        Plus.homologyFunctor _ j ⋙ toSystem _ F R ≅
      (toSystem S F R).mapDerivedPlus ⋙ Weil.closedPart F R U b ⋙ Plus.homologyFunctor _ j ⋙
        Weil.closedImage F R U ⋙ Weil.restriction F V R) := by
  obtain ⟨e⟩ := nonempty_closedPart_toSystem_iso F R U b
  have e₁ : (openRestriction F R V).mapDerivedPlus ⋙ Plus.homologyFunctor _ j ⋙ toSystem _ F R ≅
      (toSystem S F R).mapDerivedPlus ⋙ Plus.homologyFunctor _ j ⋙ Weil.restriction F V R :=
    Functor.isoWhiskerRight ((openRestriction F R V).mapDerivedPlusHomologyIso j)
      (toSystem _ F R) ≪≫ Functor.isoWhiskerLeft (Plus.homologyFunctor _ j)
        (_root_.WebsterWilliamson.restrictionIso F R V) ≪≫ Functor.isoWhiskerRight
          ((toSystem S F R).mapDerivedPlusHomologyIso j).symm (Weil.restriction F V R)
  exact ⟨Functor.isoWhiskerLeft _ e₁ ≪≫ Functor.isoWhiskerRight e
    (Plus.homologyFunctor _ j ⋙ Weil.restriction F V R) ≪≫
      Functor.isoWhiskerLeft ((toSystem S F R).mapDerivedPlus ⋙ Weil.closedPart F R U b)
        (Functor.isoWhiskerRight ((Weil.closedImage F R U).mapDerivedPlusHomologyIso j)
          (Weil.restriction F V R))⟩

section

variable {b : Bool} {j : ℤ}

/-- The torsion of the cohomology sheaves of the restrictions of a complex to a closed substack, on
an open part, may be checked for sheaves on the charts. -/
theorem isTorsion_homology_closedPart_iff {X : Plus (WeilSystem S F R)}
    {K : Plus (Charts.WeilSheaf S F R)} (e : X ≅ (toSystem S F R).mapDerivedPlus.obj K) :
    IsTorsion ℓ ((Weil.closedPart F R U b ⋙ Plus.homologyFunctor _ j ⋙ Weil.closedImage F R U ⋙
        Weil.restriction F V R).obj X) ↔
      IsTorsion ℓ ((Charts.restriction F R V).obj ((Plus.homologyFunctor _ j).obj
        ((Charts.closedPart F R U b).obj K))) := by
  obtain ⟨i⟩ := nonempty_homology_closedPart_toSystem_iso F R U V b j
  have : (openSheaves F R V).Additive := { }
  refine ((IsTorsion ℓ).prop_iff_of_iso (Functor.mapIso _ e ≪≫ i.symm.app K)).trans ?_
  refine (IsTorsion.map_iff (toSystem _ F R)).trans ?_
  exact ((IsTorsion ℓ).prop_iff_of_iso (((openRestriction F R V).mapDerivedPlusHomologyIso j).app
    _)).trans (IsTorsion.map_iff (openSheaves F R V))

variable (F U) {T : QuotientStack k} {φ : Map T S} (hφ : φ.IsSmooth)

/-- The inverse image under a smooth map commutes with the cohomology sheaves of the restrictions to
a closed substack. -/
theorem nonempty_homology_closedPart_inverseImage_iso (K : Plus (Charts.WeilSheaf S F R)) :
    Nonempty ((Plus.homologyFunctor _ j).obj ((Charts.closedPart F R (openPreimage φ U) b).obj
        ((inverseImage hφ R).mapDerivedPlus.obj K)) ≅
      (inverseImage hφ R).obj ((Plus.homologyFunctor _ j).obj
        ((Charts.closedPart F R U b).obj K))) := by
  let i := (inverseImage (F := F) hφ R).mapDerivedPlusHomologyIso j
  obtain _ | _ := b
  · let adj := Charts.extensionByZeroAdjunction F R U
    let adj' := Charts.extensionByZeroAdjunction F R (openPreimage φ U)
    obtain ⟨_, _⟩ := exact_cokernel_counit adj (Charts.restrictionAdjunction F R U)
    obtain ⟨_, _⟩ := exact_cokernel_counit adj' (Charts.restrictionAdjunction F R _)
    obtain ⟨e, -⟩ := (isOpenQuotient_cokernel_π (openPreimage φ U) _).exists_iso
      ((isOpenQuotient_cokernel_π U ((Plus.homologyFunctor _ j).obj K)).inverseImage hφ)
    exact ⟨(homologyRightDerivedIso (cokernel adj'.counit) j).app _ ≪≫
      (cokernel adj'.counit).mapIso (i.app K) ≪≫ e ≪≫
        (inverseImage hφ R).mapIso ((homologyRightDerivedIso (cokernel adj.counit) j).symm.app K)⟩
  · obtain ⟨e⟩ := nonempty_closedPart_inverseImage_iso F hφ R U
    exact ⟨(Plus.homologyFunctor _ j).mapIso (e.symm.app K) ≪≫ i.app _⟩

variable {F U}

/-- The torsion of the cohomology sheaves of the restrictions of a complex to a closed substack, on
an open part, may be checked on the space. -/
theorem isTorsion_homology_closedPart_fromSpace_iff [S.IsAlgebraic] (X : Plus (WeilSystem S F R)) :
    IsTorsion ℓ ((Weil.closedPart F R (openPreimage S.fromSpace U) b ⋙ Plus.homologyFunctor _ j ⋙
        Weil.closedImage F R _ ⋙ Weil.restriction F (openPreimage S.fromSpace V) R).obj
          ((Weil.inverseImage F S.isSmooth_fromSpace R).mapDerivedPlus.obj X)) ↔
      IsTorsion ℓ ((Weil.closedPart F R U b ⋙ Plus.homologyFunctor _ j ⋙ Weil.closedImage F R U ⋙
        Weil.restriction F V R).obj X) := by
  let T := (toSystem S F R).mapDerivedPlus
  let e := (T.objObjPreimageIso X).symm
  obtain ⟨i⟩ := nonempty_homology_closedPart_inverseImage_iso F U S.isSmooth_fromSpace
    (b := b) (j := j) (T.objPreimage X)
  refine (isTorsion_homology_closedPart_iff (Functor.mapIso _ e ≪≫ (derivedSquare
    (inverseImageSystemIso F S.isSmooth_fromSpace R).symm).app _)).trans ?_
  exact ((IsTorsion ℓ).prop_iff_of_iso ((Charts.restriction F R _).mapIso i)).trans
    ((isTorsion_restriction_fromSpace_iff _).trans (isTorsion_homology_closedPart_iff e).symm)

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- Let a functor of complexes of `ℓ`-adic systems be the restriction of a functor of complexes of
Weil systems. Then a value is torsion in one sense if and only if it is in the other. -/
theorem isTorsion_adicι_iff {T : QuotientStack k}
    {G : Plus (Adic.ModuleSystem S F E) ⥤ Adic.ModuleSystem T F E}
    {H : Plus (WeilSystem S F (IntegerRing E)) ⥤ WeilSystem T F (IntegerRing E)}
    (e : Nonempty (G ⋙ adicι T F E ≅ (adicι S F E).mapDerivedPlus ⋙ H))
    {L : Plus (Adic.ModuleSystem S F E)} :
    IsTorsion ℓ (G.obj L) ↔ IsTorsion ℓ (H.obj ((adicι S F E).mapDerivedPlus.obj L)) :=
  (IsTorsion.map_iff (adicι T F E)).symm.trans ((IsTorsion ℓ).prop_iff_of_iso (e.some.app L))

variable [S.IsAlgebraic]

instance : (adicInverseImage F S.isSmooth_fromSpace E).Faithful := by
  let T := toSystem S F (IntegerRing E)
  let G := Weil.inverseImage F S.isSmooth_fromSpace (IntegerRing E)
  have : (T ⋙ G).Faithful := .of_iso (inverseImageSystemIso F S.isSmooth_fromSpace (IntegerRing E))
  have : G.Faithful := G.faithful_of_comp_essSurj T fun X Y f g h ↦ by
    obtain ⟨f, rfl⟩ := T.map_surjective f
    obtain ⟨g, rfl⟩ := T.map_surjective g
    exact congrArg T.map ((T ⋙ G).map_injective h)
  have : (adicInverseImage F S.isSmooth_fromSpace E ⋙ adicι _ F E).Faithful :=
    inferInstanceAs (adicι S F E ⋙ G).Faithful
  exact .of_comp _ (adicι _ F E)

variable [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]

/-- A complex on the quotient is zero if and only if the complex on the variety is. -/
theorem isZero_forgetGroup_iff {L : (Adic.constructibleComplex S F E).FullSubcategory} :
    IsZero ((Adic.forgetGroup S F E).obj L) ↔ IsZero L := by
  have h {T : QuotientStack k} [T.IsAlgebraic]
      {L : (Adic.constructibleComplex T F E).FullSubcategory} :
      IsZero L ↔ ∀ n, IsZero ((Plus.homologyFunctor _ n).obj L.obj) :=
    (Iff.intro (Functor.map_isZero (ObjectProperty.ι _))
      (IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) L)).trans (isZero_iff_homology _)
  let A := adicInverseImage F S.isSmooth_fromSpace E
  rw [h, h]
  exact forall_congr' fun n ↦ ((A.mapDerivedPlusHomologyIso n).app L.obj).isZero_iff.trans
    ⟨fun h ↦ (IsZero.iff_id_eq_zero _).2 (A.map_injective (h.eq_of_src _ _)), A.map_isZero⟩

end FurtherNotions.WebsterWilliamson

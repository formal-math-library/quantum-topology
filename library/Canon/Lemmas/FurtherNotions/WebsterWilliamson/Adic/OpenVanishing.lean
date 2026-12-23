import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.PerverseSupport
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LargeSupport

/-!
# Complexes that vanish on open substacks

A complex of Weil systems vanishes on a union of open substacks, if it vanishes on each of them. On
an open substack `V`, its sections with support outside an open substack `U` only depend on the
points of `U` in `V`.

## Main results

* `FurtherNotions.WebsterWilliamson.isZero_restriction_of_union`: unions.
* `FurtherNotions.WebsterWilliamson.nonempty_restriction_support_iso`: the sections with support.
* `FurtherNotions.WebsterWilliamson.isZero_restriction_extension_system`: the extension by zero.
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {U U' V W : OpenPart S}

/-- A sheaf vanishes on a union of open substacks, if it vanishes on each of them. -/
theorem isZero_restriction_of_cover {T : Set (OpenPart S)}
    (hW : ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L), x ∈ W.1 L → ∃ U ∈ T, x ∈ U.1 L)
    {Y : Charts.WeilSheaf S F R} (h : ∀ U ∈ T, IsZero ((Charts.restriction F R U).obj Y)) :
    IsZero ((Charts.restriction F R W).obj Y) := by
  simp only [isZero_restriction_iff_subsingleton] at h ⊢
  refine fun p hp ↦ ⟨fun x y ↦ section_ext Y
    (T := Sieve.generate fun q f ↦ ∃ U ∈ T, Charts.openSubstack F U q) (fun P ↦ ?_) ?_⟩
  · let L := P.asIdeal.ResidueField
    obtain ⟨U, hU, hU'⟩ := hW L _ (OpenPart.map (IsScalarTower.toAlgHom k p.ring L) hp)
    obtain ⟨I, hI⟩ := U.2 p.ring p.point
    obtain ⟨a, ha, haP⟩ : ∃ a ∈ I, a ∉ P.asIdeal := by
      by_contra! h'
      refine top_ne_bot (((hI _ _).1 hU').symm.trans ((Ideal.map_eq_bot_iff_le_ker _).2 ?_))
      exact fun a ha ↦ Ideal.algebraMap_residueField_eq_zero.2 (h' a ha)
    have : Algebra.Etale p.ring (Localization.Away a) := .of_isLocalizationAway a
    refine ⟨_, p.ofEtaleMap (Localization.Away a), Sieve.le_generate _ _ _ ⟨U, hU, ?_⟩,
      p.isEtale_ofEtaleMap _, ?_⟩
    · let f := p.ofEtaleMap (Localization.Away a)
      exact ((U.1 _).smul_mem_iff' f.translation).1 (f.translation_smul ▸ (hI _ f.algHom).2
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha)
          (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a)))
    · exact (PrimeSpectrum.localization_away_comap_range (Localization.Away a) a).ge haP
  · rintro q _ ⟨r, f, g, ⟨U, hU, hr⟩, rfl⟩
    have := (h U hU r hr).elim (Y.obj.map g.op x) (Y.obj.map g.op y)
    exact (ConcreteCategory.congr_hom (Y.obj.map_comp g.op f.op) x).trans
      ((congrArg (Y.obj.map f.op) this).trans
        (ConcreteCategory.congr_hom (Y.obj.map_comp g.op f.op) y).symm)

/-- A projective system that vanishes on an open substack vanishes on the smaller ones. -/
theorem isZero_restriction_of_le (h : V.1 ≤ U.1) {A : WeilSystem S F R}
    (hA : IsZero ((Weil.restriction F U R).obj A)) : IsZero ((Weil.restriction F V R).obj A) := by
  let T := toSystem S F R
  have key (U : OpenPart S) : IsZero ((Weil.restriction F U R).obj A) ↔
      IsZero ((Charts.restriction F R U).obj (T.objPreimage A)) := by
    let e := (Functor.associator _ _ _ ≪≫ restrictionIso F R U).app (T.objPreimage A) ≪≫
      (Weil.restriction F U R).mapIso (T.objObjPreimageIso A)
    let G := openSheaves F R U ⋙ toSystem (Weil.openSubstack U) F R
    exact ⟨fun h ↦ (IsZero.iff_id_eq_zero _).2 (G.map_injective ((h.of_iso e).eq_of_src _ _)),
      fun h ↦ (G.map_isZero h).of_iso e.symm⟩
  exact (key V).2 (isZero_restriction_of_cover (T := {U}) (fun L _ _ x hx ↦ ⟨U, rfl, h _ _ _ hx⟩)
    fun W hW ↦ (show W = U from hW) ▸ (key U).1 hA)

variable (R) in
/-- The extension by zero from `U` does not change the restriction to a smaller open substack. -/
theorem isIso_restriction_counit (h : V.1 ≤ U.1) (A : WeilSystem S F R) :
    IsIso ((Weil.restriction F V R).map
      ((Adjunction.ofIsRightAdjoint (Weil.restriction F U R)).counit.app A)) := by
  let adj := Adjunction.ofIsRightAdjoint (Weil.restriction F U R)
  have : Mono (adj.counit.app A) := inferInstance
  have : Epi ((Weil.restriction F V R).map (adj.counit.app A)) :=
    Preadditive.epi_of_isZero_cokernel' _ (CokernelCofork.mapIsColimit _
      (isColimitCokernelApp adj.counit A) (Weil.restriction F V R))
        (isZero_restriction_of_le h (kernel_cokernel_counit adj A))
  exact isIso_of_mono_of_epi _

variable (F R U) in
/-- The restriction of a complex to an open substack, on charts and as a complex of systems. -/
def openRestrictionSystemIso :
    (openRestriction F R U).mapDerivedPlus ⋙ (toSystem (Weil.openSubstack U) F R).mapDerivedPlus ≅
      (toSystem S F R).mapDerivedPlus ⋙ (Weil.restriction F U R).mapDerivedPlus :=
  ((openRestriction F R U).mapDerivedPlusComp _).symm ≪≫
    NatIso.mapDerivedPlus (Functor.associator _ _ _ ≪≫ restrictionIso F R U) ≪≫
      (toSystem S F R).mapDerivedPlusComp _

theorem isZero_restriction_toSystem_iff {K : Plus (Charts.WeilSheaf S F R)} :
    IsZero ((Weil.restriction F U R).mapDerivedPlus.obj ((toSystem S F R).mapDerivedPlus.obj K)) ↔
      IsZero ((openRestriction F R U).mapDerivedPlus.obj K) := by
  let T := toSystem (Weil.openSubstack U) F R
  let e := openRestrictionSystemIso F R U
  exact ⟨fun h ↦ (IsZero.iff_id_eq_zero _).2 (T.mapDerivedPlus.map_injective
    ((h.of_iso (e.app K)).eq_of_src _ _)), fun h ↦ (T.mapDerivedPlus.map_isZero h).of_iso
      (e.symm.app K)⟩

/-- A complex vanishes on an open substack if and only if its cohomology does. -/
theorem isZero_openRestriction_iff {K : Plus (Charts.WeilSheaf S F R)} :
    IsZero ((openRestriction F R U).mapDerivedPlus.obj K) ↔
      ∀ n, IsZero ((Charts.restriction F R U).obj ((Plus.homologyFunctor _ n).obj K)) := by
  rw [isZero_iff_homology]
  refine forall_congr' fun n ↦ ?_
  let e := ((openRestriction F R U).mapDerivedPlusHomologyIso n).app K
  exact ⟨fun h ↦ (IsZero.iff_id_eq_zero _).2 ((openSheaves F R U).map_injective
    ((h.of_iso e.symm).eq_of_src _ _)), fun h ↦ ((openSheaves F R U).map_isZero h).of_iso e⟩

/-- A complex vanishes on a union of open substacks, if it vanishes on each of them. -/
theorem isZero_restriction_of_union {T : Set (OpenPart S)}
    (hW : ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L), x ∈ W.1 L → ∃ U ∈ T, x ∈ U.1 L)
    {K : Plus (WeilSystem S F R)}
    (h : ∀ U ∈ T, IsZero ((Weil.restriction F U R).mapDerivedPlus.obj K)) :
    IsZero ((Weil.restriction F W R).mapDerivedPlus.obj K) := by
  let T' := (toSystem S F R).mapDerivedPlus
  let e := T'.objObjPreimageIso K
  have h' (U : OpenPart S) : IsZero ((Weil.restriction F U R).mapDerivedPlus.obj K) ↔
      ∀ n, IsZero ((Charts.restriction F R U).obj
        ((Plus.homologyFunctor _ n).obj (T'.objPreimage K))) :=
    ((Weil.restriction F U R).mapDerivedPlus.mapIso e).isZero_iff.symm.trans
      (isZero_restriction_toSystem_iff.trans isZero_openRestriction_iff)
  simp only [h'] at h ⊢
  exact fun n ↦ isZero_restriction_of_cover hW fun U hU ↦ h U hU n

/-- A complex that vanishes on the whole stack is zero. -/
theorem isZero_of_restriction (hU : U.1 = ⊤) {K : Plus (WeilSystem S F R)}
    (h : IsZero ((Weil.restriction F U R).mapDerivedPlus.obj K)) : IsZero K := by
  let T := (toSystem S F R).mapDerivedPlus
  have h' := isZero_openRestriction_iff.1 (isZero_restriction_toSystem_iff.1 (h.of_iso
    ((Weil.restriction F U R).mapDerivedPlus.mapIso (T.objObjPreimageIso K))))
  refine (T.map_isZero ((isZero_iff_homology _).2 fun n ↦ (IsZero.iff_id_eq_zero _).2 ?_)).of_iso
    (T.objObjPreimageIso K).symm
  ext p x
  exact ((isZero_restriction_iff_subsingleton _).1 (h' n) p.unop
    (show p.unop.point ∈ U.1 _ from hU ▸ trivial)).elim _ _

variable (F R U) in
/-- The sections with support outside `U` of a complex of systems. -/
theorem nonempty_support_toSystem_iso :
    Nonempty (Charts.closedPart F R U true ⋙ (toSystem S F R).mapDerivedPlus ≅
      (toSystem S F R).mapDerivedPlus ⋙ (kernel (Adjunction.ofIsLeftAdjoint
        (Weil.restriction F U R)).unit).rightDerivedFunctorPlus) :=
  have := (closedAdjunction (Charts.extensionByZeroAdjunction F R U)
    (Charts.restrictionAdjunction F R U)).rightAdjoint_preservesLimits
  nonempty_rightDerivedFunctorPlus_comp_iso _ (kernelUnitSquare (restrictionIso F R U)
    (Charts.restrictionAdjunction F R U) (.ofIsLeftAdjoint (Weil.restriction F U R)))

/-- If a complex vanishes on `U`, then so do its sections with support outside `V`. -/
theorem isZero_restriction_support {K : Plus (WeilSystem S F R)}
    (h : IsZero ((Weil.restriction F U R).mapDerivedPlus.obj K)) :
    IsZero ((Weil.restriction F U R).mapDerivedPlus.obj ((kernel (Adjunction.ofIsLeftAdjoint
      (Weil.restriction F V R)).unit).rightDerivedFunctorPlus.obj K)) := by
  let T := (toSystem S F R).mapDerivedPlus
  let G := (Weil.restriction F U R).mapDerivedPlus
  let i := T.objObjPreimageIso K
  obtain ⟨e⟩ := nonempty_support_toSystem_iso F R V
  obtain ⟨e'⟩ := nonempty_closedPart_openRestriction_iso F R U V
  refine (isZero_restriction_toSystem_iff.2 ?_).of_iso (G.mapIso ((kernel
    (Adjunction.ofIsLeftAdjoint (Weil.restriction F V R)).unit).rightDerivedFunctorPlus.mapIso
      i.symm ≪≫ e.symm.app _))
  exact ((Charts.closedPart F R (U.restrict V) true).map_isZero
    (isZero_restriction_toSystem_iff.1 (h.of_iso (G.mapIso i)))).of_iso (e'.app _)

/-- On an open substack `V`, the sections of a complex with support outside `U` are those with
support outside a larger open substack `U'`, if `U` contains the points of `U'` in `V`. -/
theorem nonempty_restriction_support_iso (h : U.1 ≤ U'.1) (h' : V.1 ⊓ U'.1 ≤ U.1)
    (K : Plus (WeilSystem S F R)) : Nonempty ((Weil.restriction F V R).mapDerivedPlus.obj
      ((kernel (Adjunction.ofIsLeftAdjoint
        (Weil.restriction F U R)).unit).rightDerivedFunctorPlus.obj K) ≅
          (Weil.restriction F V R).mapDerivedPlus.obj ((kernel (Adjunction.ofIsLeftAdjoint
            (Weil.restriction F U' R)).unit).rightDerivedFunctorPlus.obj K)) := by
  let T := (toSystem S F R).mapDerivedPlus
  let G := (Weil.restriction F V R).mapDerivedPlus
  have key (U : OpenPart S) : Nonempty (G.obj ((kernel (Adjunction.ofIsLeftAdjoint
      (Weil.restriction F U R)).unit).rightDerivedFunctorPlus.obj K) ≅
        (toSystem _ F R).mapDerivedPlus.obj ((openRestriction F R V).mapDerivedPlus.obj
          ((Charts.closedPart F R U true).obj (T.objPreimage K)))) := by
    obtain ⟨e⟩ := nonempty_support_toSystem_iso F R U
    exact ⟨G.mapIso ((kernel (Adjunction.ofIsLeftAdjoint (Weil.restriction F U
      R)).unit).rightDerivedFunctorPlus.mapIso (T.objObjPreimageIso K).symm ≪≫ e.symm.app _) ≪≫
        (openRestrictionSystemIso F R V).symm.app _⟩
  obtain ⟨e⟩ := key U
  obtain ⟨e'⟩ := key U'
  obtain ⟨τ, η, hU⟩ := exists_isLocalisation_closedPart (F := F) (R := R) U
  obtain ⟨τ', η', hU'⟩ := exists_isLocalisation_closedPart (F := F) (R := R) U'
  let X := (Charts.closedPart F R U' true).obj (T.objPreimage K)
  obtain ⟨δ, hδ⟩ := hU.1 X
  have : IsIso (τ.app X) := (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hδ).1
    ((isZero_extension_true_iff _).2 fun n ↦ (isZero_restriction_iff_subsingleton _).2 fun p hp ↦
      (isZero_restriction_iff_subsingleton _).1 ((isZero_extension_true_iff _).1 (hU'.2.2 _) n) p
        (h _ _ _ hp))
  obtain ⟨i⟩ := nonempty_support_closedPart_iso (F := F) (R := R) U (V := V) (W := U')
    (T.objPreimage K) fun A _ _ x hx hx' ↦ h' A _ _ ⟨hx, hx'⟩
  exact ⟨e ≪≫ (toSystem _ F R).mapDerivedPlus.mapIso (i.symm ≪≫
    (openRestriction F R V).mapDerivedPlus.mapIso (asIso (τ.app X))) ≪≫ e'.symm⟩

variable (U) in
/-- The sections with support outside `U` vanish on `U`. -/
theorem isZero_restriction_support_self (K : Plus (WeilSystem S F R)) :
    IsZero ((Weil.restriction F U R).mapDerivedPlus.obj ((kernel (Adjunction.ofIsLeftAdjoint
      (Weil.restriction F U R)).unit).rightDerivedFunctorPlus.obj K)) := by
  let T := (toSystem S F R).mapDerivedPlus
  let G := (Weil.restriction F U R).mapDerivedPlus
  obtain ⟨e⟩ := nonempty_support_toSystem_iso F R U
  obtain ⟨τ, η, hU⟩ := exists_isLocalisation_closedPart (F := F) (R := R) U
  exact (isZero_restriction_toSystem_iff.2 (isZero_openRestriction_iff.2
    ((isZero_extension_true_iff _).1 (hU.2.2 (T.objPreimage K))))).of_iso
      (G.mapIso ((kernel (Adjunction.ofIsLeftAdjoint
        (Weil.restriction F U R)).unit).rightDerivedFunctorPlus.mapIso
          (T.objObjPreimageIso K).symm ≪≫ e.symm.app _))

/-- Let a sheaf vanish on an open substack that contains the points of `U'` in `V`. Then its
restriction to `V`, extended by zero, vanishes on `U'`. -/
theorem isZero_restriction_extension {Y : Charts.WeilSheaf S F R}
    (hY : IsZero ((Charts.restriction F R U).obj Y)) (h : V.1 ⊓ U'.1 ≤ U.1) :
    IsZero ((Charts.restriction F R V ⋙ Charts.extensionByZero F R V ⋙
      Charts.restriction F R U').obj Y) := by
  let adj := Charts.extensionByZeroAdjunction F R V
  let adj' := Charts.restrictionAdjunction F R U'
  have hY' : IsZero ((Charts.restriction F R (V.restrict U')).obj
      ((openRestriction F R V).obj Y)) := by
    refine (isZero_restriction_iff_subsingleton _).2 fun p hp ↦ ?_
    exact (isZero_restriction_iff_subsingleton _).1
      (isZero_restriction_openRestriction (V := V) hY) p (h _ _ _ ⟨p.point.2, hp⟩)
  refine (IsZero.iff_id_eq_zero _).2 ((adj'.homEquiv _ _).injective ((adj.homEquiv _ _).injective
    ((openSheaves F R V).map_injective ?_)))
  exact (eq_zero_of_isZero_restriction hY' _).trans (eq_zero_of_isZero_restriction hY' _).symm

/-- Let a complex vanish on an open substack that contains the points of `U'` in `V`. Then its
restriction to `V`, extended by zero, vanishes on `U'`. -/
theorem isZero_restriction_extension_system (h : V.1 ⊓ U'.1 ≤ U.1) {K : Plus (WeilSystem S F R)}
    (hK : IsZero ((Weil.restriction F U R).mapDerivedPlus.obj K)) :
    IsZero ((Weil.restriction F U' R).mapDerivedPlus.obj ((Weil.restriction F V R ⋙
      (Weil.restriction F V R).leftAdjoint).rightDerivedFunctorPlus.obj K)) := by
  let T := (toSystem S F R).mapDerivedPlus
  let L := Weil.restriction F V R
  let i := T.objObjPreimageIso K
  obtain ⟨_, _⟩ := exact_comp_extension (Charts.extensionByZeroAdjunction F R V)
    (Charts.restrictionAdjunction F R V)
  obtain ⟨e⟩ := nonempty_rightDerivedFunctorPlus_comp_iso _ (counitSquare (restrictionIso F R V)
    (Charts.extensionByZeroAdjunction F R V) (.ofIsRightAdjoint L))
  have h' := isZero_openRestriction_iff.1 (isZero_restriction_toSystem_iff.1
    (hK.of_iso ((Weil.restriction F U R).mapDerivedPlus.mapIso i)))
  exact (isZero_restriction_toSystem_iff.2 (isZero_openRestriction_iff.2 fun n ↦
    (isZero_restriction_extension (h' n) h).of_iso ((Charts.restriction F R U').mapIso
      ((homologyRightDerivedIso
        (Charts.restriction F R V ⋙ Charts.extensionByZero F R V) n).app _)))).of_iso
          ((Weil.restriction F U' R).mapDerivedPlus.mapIso
            ((L ⋙ L.leftAdjoint).rightDerivedFunctorPlus.mapIso i.symm ≪≫ e.symm.app _))

end FurtherNotions.WebsterWilliamson

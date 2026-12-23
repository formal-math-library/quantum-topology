/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.CutFull
import Canon.Lemmas.LanglandsSatake.Fibre.GenericPairModule
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyPuncture
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyExchange
import Canon.Lemmas.LanglandsSatake.Fibre.SwapTranslation

/-!
# Maps of cuts at a point where the roots differ come from maps of the families

On a product with the line let `L` have no quotient and `M` no section supported at the origin,
and let both restrict, where the parameter is invertible, to direct images by a family `σ` of
closed immersions of inverse images of modules on the source. Maps of the inverse images at a
point `c ≠ 0` are then maps on the fibre of `σ`, so they extend to the invertible parameters and
from there to the line: every map between the cuts at `t - c` is that of a map `L ⟶ M`.

## Main results

* `LanglandsSatake.surjective_holPull_map_of_isOpenImmersion`: maps of the restrictions extend, as
  maps of complexes.
* `LanglandsSatake.exists_map_cutTarget_eq_of_openPart`: the maps of cuts at a slice of the open
  part.
* `LanglandsSatake.exists_map_cutTarget_eq_of_puncture`: the maps of cuts at a non-zero point.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedCategory DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement
open scoped Polynomial
open Polynomial (X C)

namespace LanglandsSatake

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **Maps of the restrictions to an open part are restrictions**, as maps of complexes, out of a
module without quotients and into one without sections off it. -/
theorem surjective_holPull_map_of_isOpenImmersion (P : HolonomicPreservation.{w} k)
    {U T : SmoothVariety k} (j : U ⟶ T) [IsOpenImmersion (toSchemeHom j)] [Smooth T.obj.hom]
    (hW : ∀ V : T.obj.left.Opens, IsAffineOpen V →
      IsCompact ((V ⊓ (toSchemeHom j).opensRange : T.obj.left.Opens) : Set T.obj.left))
    {L M : SheafOfModules.{u} (differentialOperatorSheaf T.obj)} (hL : IsHolonomicDModule L)
    (hM : IsHolonomicDModule M)
    (hLe : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf T.obj)) (p : L ⟶ Q), Epi p →
      isQuasicoherentDModule T.obj Q → IsZero (Q.over (toSchemeHom j).opensRange) → IsZero Q)
    (hMi : ∀ V : T.obj.left.Opens, Function.Injective
      (M.val.map (homOfLE (inf_le_left : V ⊓ (toSchemeHom j).opensRange ≤ V)).op)) :
    Function.Surjective fun x : (⟨_, holonomicComplexes_single _ hL⟩ : Hol.{w} T) ⟶
      ⟨_, holonomicComplexes_single _ hM⟩ => (P.holPull j).map x := by
  have := U.property.1
  have := U.property.2.2
  have : IsOpenImmersion j.hom.left := ‹IsOpenImmersion (toSchemeHom j)›
  have : SmoothOfRelativeDimension 0 j.hom.left := inferInstance
  have : Smooth j.hom.left := SmoothOfRelativeDimension.smooth 0 _
  let e : singleFunctor _ 0 ⋙ shriekPullback j.hom ≅ restrictDModules j.hom ⋙ singleFunctor _ 0 :=
    Functor.isoWhiskerLeft _
        (shriekPullbackSmoothIso j.hom 0 ≪≫
          Functor.isoWhiskerLeft _ (shiftFunctorZero _ ℤ) ≪≫ Functor.rightUnitor _) ≪≫
      derivedInverseImageSingleIso j.hom 0 ≪≫
        Functor.isoWhiskerRight (sheafTensorTransferIso j.hom) _
  intro y
  obtain ⟨φ, hφ⟩ := (singleFunctor _ 0).map_surjective (e.inv.app L ≫ y.hom ≫ e.hom.app M)
  obtain ⟨f, hf, -⟩ := existsUnique_hom_restrict_eq j.hom rfl hW hL.1.1 hM.1.1 hMi hLe φ
  refine ⟨ObjectProperty.homMk ((singleFunctor _ 0).map f), InducedCategory.hom_ext ?_⟩
  change (shriekPullback j.hom).map ((singleFunctor _ 0).map f) = y.hom
  refine (cancel_mono (e.hom.app M)).1 ((e.hom.naturality f).trans ?_)
  change e.hom.app L ≫ (singleFunctor _ 0).map ((restrictDModules j.hom).map f) = _
  rw [hf, hφ, Iso.hom_inv_id_app_assoc]

variable [IsAlgClosed k] {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

section Abstract

variable {T₀ T U T₁ V : SmoothVariety k} (i : T₀ ⟶ T) [IsClosedImmersion (toSchemeHom i)]
  (iU : T₀ ⟶ U) (j : U ⟶ T) [IsOpenImmersion (toSchemeHom j)] (hi : iU ≫ j = i)
  [Smooth T.obj.hom] [Smooth V.obj.hom] (σ : T₁ ⟶ U)
  [IsClosedImmersion (toSchemeHom σ)] (q : T₁ ⟶ V) [SmoothOfRelativeDimension 1 (toSchemeHom q)]
  (t : V ⟶ T₁) (ht : t ≫ q = 𝟙 V) (σ₀ : V ⟶ T₀) [IsClosedImmersion (toSchemeHom σ₀)]
  (hsq : IsPullback (toSchemeHom t) (toSchemeHom σ₀) (toSchemeHom σ) (toSchemeHom iU))
  (s : Γ(T.obj.left, ⊤)) (hs : toSchemeHom i ⁻¹ᵁ T.obj.left.basicOpen s = ⊥)
  (hscov : ∀ x : point ⟶ T, pointImage x ∉ T.obj.left.basicOpen s → ∃ x', x' ≫ i = x)
  (hW : ∀ V : T.obj.left.Opens, IsAffineOpen V →
    IsCompact ((V ⊓ (toSchemeHom j).opensRange : T.obj.left.Opens) : Set T.obj.left))
  {N₁ N₂ : SheafOfModules.{u} (differentialOperatorSheaf V.obj)} (hN₁ : IsHolonomicDModule N₁)
  (hN₂ : IsHolonomicDModule N₂)
  {L M : SheafOfModules.{u} (differentialOperatorSheaf T.obj)} (hL : IsHolonomicDModule L)
  (hM : IsHolonomicDModule M)
  (hLe : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf T.obj)) (p : L ⟶ Q), Epi p →
    isQuasicoherentDModule T.obj Q → IsZero (Q.over (toSchemeHom j).opensRange) → IsZero Q)
  (hMi : ∀ V : T.obj.left.Opens, Function.Injective
    (M.val.map (homOfLE (inf_le_left : V ⊓ (toSchemeHom j).opensRange ≤ V)).op))
  (e₁ : (restrictDModules j.hom).obj L ≅
    (pushforwardDModule σ.hom).obj ((modulePullback q.hom).obj N₁))
  (e₂ : (restrictDModules j.hom).obj M ≅
    (pushforwardDModule σ.hom).obj ((modulePullback q.hom).obj N₂))

set_option maxHeartbeats 800000 in
-- the readings of the maps along the slice are compared by unfolding the operations
include I hi ht hsq hs hscov hW hN₁ hN₂ hL hM hLe hMi e₁ e₂ in
/-- **Every map between the cuts at a slice of the open part is that of a map of the families.** -/
theorem exists_map_cutTarget_eq_of_openPart
    {F : SheafOfModules.{u} (differentialOperatorSheaf T.obj) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
    -- the functor is given up to equality, to keep it folded on a product
    (ψ : F.obj L ⟶ F.obj M) (hF : cutTarget s = F) :
    ∃ f : L ⟶ M, F.map f = ψ := by
  subst hF
  obtain ⟨a₁⟩ := nonempty_holPull_iso_of_restrictDModules_iso P j σ q 1 hL hN₁ e₁
  obtain ⟨a₂⟩ := nonempty_holPull_iso_of_restrictDModules_iso P j σ q 1 hM hN₂ e₂
  obtain ⟨f₁⟩ := nonempty_shriekPullback_iso_of_openChart I i iU j hi σ q t ht σ₀ hsq
    (Iso.refl _) a₁
  obtain ⟨f₂⟩ := nonempty_shriekPullback_iso_of_openChart I i iU j hi σ q t ht σ₀ hsq
    (Iso.refl _) a₂
  have := mono_localisationUnit_of_shriekPullback I i _ hs hscov hL
    (f₁ ≪≫ eqToIso (congrArg (fun d : ℤ => (singleFunctor _ d).obj _) Nat.cast_one))
  have := mono_localisationUnit_of_shriekPullback I i _ hs hscov hM
    (f₂ ≪≫ eqToIso (congrArg (fun d : ℤ => (singleFunctor _ d).obj _) Nat.cast_one))
  refine exists_map_cutTarget_eq I i s hs hscov hL hM (fun y => ?_) ψ
  -- along `i` the maps are maps along `iU`, which come from the fibre of `σ`
  obtain ⟨b⟩ := I.operations.baseChange t σ₀ σ iU hsq
  obtain ⟨c⟩ := I.operations.pullComp t q
  obtain ⟨p⟩ := I.operations.pull_id V
  let eσ : (P.holPull q ⋙ P.holPush σ) ⋙ P.holPull iU ≅ P.holPush σ₀ :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ b ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (c ≪≫ eqToIso (congrArg P.holPull ht) ≪≫ p) _ ≪≫
        Functor.leftUnitor _
  have : (P.holPush σ₀).Full := (I.operations.pushFullyFaithful_of_isClosedImmersion σ₀).full
  obtain ⟨d⟩ := I.operations.pullComp iU j
  let d' : P.holPull j ⋙ P.holPull iU ≅ P.holPull i :=
    d ≪≫ eqToIso (congrArg P.holPull hi)
  obtain ⟨z, hz⟩ := surjective_map_of_comp_iso eσ a₁ a₂ (d'.hom.app _ ≫ y ≫ d'.inv.app _)
  obtain ⟨x, hx⟩ := surjective_holPull_map_of_isOpenImmersion P j hW hL hM hLe hMi z
  refine ⟨x, (cancel_epi (d'.hom.app _)).1 (((d'.hom.naturality x).symm.trans
    (congrArg (· ≫ d'.hom.app _) ((congrArg (P.holPull iU).map hx).trans hz))).trans ?_)⟩
  exact (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
    ((congrArg _ (d'.inv_hom_id_app _)).trans (Category.comp_id _))))

end Abstract

variable [Algebra.Smooth k k[X]] {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra.Smooth k R']
  [Algebra k[X] R'] [IsScalarTower k k[X] R'] [IsLocalization.Away (X : k[X]) R']
  {c : k} (hc : c ≠ 0) (V W : SmoothVariety k) [Smooth V.obj.hom]
  [Smooth (W.obj ⨯ baseOver k k[X]).hom] [Smooth (prodVariety V (parameterVariety k R')).obj.hom]
  [Smooth (prodVariety W (parameterVariety k R')).obj.hom]
  [SmoothOfRelativeDimension 1 (toSchemeHom (prodVarietyFst V (parameterVariety k R')))]
  (σ : prodVariety V (parameterVariety k R') ⟶ prodVariety W (parameterVariety k R'))
  [IsClosedImmersion (toSchemeHom σ)] (hσ : σ.hom ≫ prod.snd = prod.snd)
  [IsOpenImmersion (parameterChange (IsScalarTower.toAlgHom k k[X] R') W.obj).left]
  {N₁ N₂ : SheafOfModules.{u} (differentialOperatorSheaf V.obj)} (hN₁ : IsHolonomicDModule N₁)
  (hN₂ : IsHolonomicDModule N₂)
  {L M : SheafOfModules.{u} (differentialOperatorSheaf (W.obj ⨯ baseOver k k[X]))}
  (hL : IsHolonomicDModule L) (hM : IsHolonomicDModule M)
  (hLe : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf (W.obj ⨯ baseOver k k[X])))
    (p : L ⟶ Q), Epi p → isQuasicoherentDModule _ Q →
      IsZero (Q.over (puncture W (X : k[X]))) → IsZero Q)
  (hMi : ∀ U : (W.obj ⨯ baseOver k k[X]).left.Opens, Function.Injective
    (M.val.map (homOfLE (inf_le_left : U ⊓ puncture W (X : k[X]) ≤ U)).op))
  (e₁ : (restrictDModules (parameterChange (IsScalarTower.toAlgHom k k[X] R') W.obj)).obj L ≅
    (pushforwardDModule σ.hom).obj
      ((modulePullback (prodVarietyFst V (parameterVariety k R')).hom).obj N₁))
  (e₂ : (restrictDModules (parameterChange (IsScalarTower.toAlgHom k k[X] R') W.obj)).obj M ≅
    (pushforwardDModule σ.hom).obj
      ((modulePullback (prodVarietyFst V (parameterVariety k R')).hom).obj N₂))

include I hc hσ hN₁ hN₂ hL hM hLe hMi e₁ e₂ in
/-- **Every map between the cuts at a non-zero point is that of a map of the families.** -/
theorem exists_map_cutTarget_eq_of_puncture
    (ψ : (cutTarget (parameterFunction W.obj (X - C c : k[X]))).obj L ⟶
      (cutTarget (parameterFunction W.obj (X - C c : k[X]))).obj M) :
    ∃ f : L ⟶ M, (cutTarget (parameterFunction W.obj (X - C c : k[X]))).map f = ψ := by
  let ι := IsScalarTower.toAlgHom k k[X] R'
  let φ : k[X] →ₐ[k] k := Polynomial.aeval c
  have h0 : φ (X - C c) = 0 := by simp [φ]
  have huniq : ∀ φ' : k[X] →ₐ[k] k, φ' (X - C c) = 0 → φ' = φ := fun φ' h => by
    refine Polynomial.algHom_ext ?_
    rw [map_sub, ← Polynomial.algebraMap_eq, AlgHom.commutes, sub_eq_zero] at h
    simpa [φ] using h
  have hφ : IsUnit (φ X) := by simpa [φ] using hc
  let ψ' : R' →ₐ[k] k := IsLocalization.liftAlgHom (M := Submonoid.powers (X : k[X])) (f := φ)
    fun ⟨y, n, hy⟩ => by simpa [← hy] using hφ.pow n
  have hψι : ψ'.comp ι = φ :=
    AlgHom.ext fun x => IsLocalization.lift_eq _ x
  let T := prodVariety W (parameterVariety k k[X])
  let U := prodVariety W (parameterVariety k R')
  have : Smooth T.obj.hom := ‹Smooth (W.obj ⨯ baseOver k k[X]).hom›
  let j : U ⟶ T := ObjectProperty.homMk (parameterChange ι W.obj)
  have : IsOpenImmersion (toSchemeHom j) :=
    ‹IsOpenImmersion (parameterChange ι W.obj).left›
  let σ₀ : V ⟶ W := ObjectProperty.homMk (rationalSlice ψ' V.obj ≫ σ.hom ≫ prod.fst)
  have hsq := isPullback_rationalSlice ψ' σ.hom hσ σ₀.hom (rationalSlice_comp_eq ψ' _ hσ)
  have : IsClosedImmersion (toSchemeHom σ₀) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq ‹IsClosedImmersion (toSchemeHom σ)›
  let i : W ⟶ T := ObjectProperty.homMk (rationalSlice φ W.obj)
  have : IsClosedImmersion (toSchemeHom i) := isClosedImmersion_rationalSlice φ _
  let iU : W ⟶ U := ObjectProperty.homMk (rationalSlice ψ' W.obj)
  have hi : iU ≫ j = i := by
    refine ObjectProperty.hom_ext _ ?_
    change rationalSlice ψ' W.obj ≫ parameterChange ι W.obj = rationalSlice φ _
    rw [← hψι, rationalSlice, rationalSlice, parameterChange, prod.lift_map, Category.comp_id,
      Category.assoc]
    refine congrArg (prod.lift (𝟙 _)) (congrArg (toBaseOver _ ≫ ·) (Over.OverMorphism.ext ?_))
    simp [baseMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hW : (toSchemeHom j).opensRange = puncture W (X : k[X]) :=
    opensRange_parameterChange_away (R' := R') (X : k[X]) W.obj
  exact exists_map_cutTarget_eq_of_openPart I i iU j hi σ (prodVarietyFst V _)
    (ObjectProperty.homMk (rationalSlice ψ' V.obj)) (ObjectProperty.hom_ext _ (prod.lift_fst _ _))
    σ₀ hsq (parameterFunction W.obj (X - C c : k[X]))
    (preimage_rationalSlice_basicOpen φ h0 W.obj) (exists_comp_rationalSlice_eq φ huniq W)
    (isCompact_inf_opensRange_away W.obj) hN₁ hN₂ hL hM (hW.symm ▸ hLe) (hW.symm ▸ hMi) e₁ e₂ ψ rfl

end LanglandsSatake

end

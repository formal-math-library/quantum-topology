import Canon.Lemmas.LanglandsSpectral.RK1.ComonadicClasses
import Canon.Lemmas.LanglandsSpectral.RK1.Component.ConstantEndomorphisms
import Canon.Lemmas.SatakeTheory.RankOne.IntegralTransform.Proofs.CofreeOrthogonal
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Comonadic.Proofs.DegreePieceSide
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.DeRhamUnit
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.KernelRigidity
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.AtlasWeight
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.ComponentKernel
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.PointClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.TimesGmPresentable

/-!
# Sheaves and classes on one degree of the Picard stack that the atlas kills

The atlas `A ⟶ Pic` of one degree makes sheaves on its de Rham prestack comodules over a split
comonad.  So a sheaf that becomes trivial on `A_dR` is trivial, and the classes of degree two of
the unit that vanish on `A_dR` are multiples of one class: two of them that are not zero vanish
along the same maps.

See more: Lurie, *Higher algebra*, Section 4.7.3.

## Main definitions and results

* `LanglandsSpectral.RK1.KillsOneClass`: such coverings.
* `LanglandsSpectral.RK1.unit_conditions_pointsDeRham`: the unit on an abelian variety.
* `LanglandsSpectral.RK1.eq_one_of_pullbackClass_eq_one`: sheaves that the covering trivialises.
* `LanglandsSpectral.RK1.eq_one_of_derivedPoint`: line bundles over a derived point.
* `LanglandsSpectral.RK1.IsUniversal.killsOneClass_degreeAtlas`: the atlas of one degree.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial Opposite
open MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry
open InfinityCat SatakeTheory.RankOne.InfinityCat InfinityFoundations
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack LanglandsStatement
open ClassicalLanglands SatakeTheory.RankOne.LanglandsStatement.RankOne
open SSet.Truncated.HomotopyCategory (mk)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open _root_.LanglandsSpectral _root_.LanglandsSpectral.RK1
  SatakeTheory.RankOne.LanglandsSpectral.RankOne

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat DivisionRing.toRatAlgebra
  quasicategory_hoSheaves preadditive_hoSheaves hasShift_hoSheaves hasZeroObject_hoSheaves
  additive_shift_hoSheaves pretriangulated_hoSheaves

variable {k : Type u} [Field k] [CharZero k]

/-- A splitting of the counit of an adjunction passes to isomorphic left adjoints. -/
theorem exists_splitting_ofNatIsoLeft {C E : Type*} [Category* C] [Category* E] [Preadditive C]
    {F F' : E ⥤ C} {G : C ⥤ E} (adj : F' ⊣ G) (θ : F' ≅ F) {M : C ⥤ C} (ι : M ⟶ G ⋙ F')
    (w : ∀ y, ι.app y ≫ adj.counit.app y = 0)
    (hs : ∀ y, Nonempty (ShortComplex.mk _ _ (w y)).Splitting) :
    ∃ (ι' : M ⟶ G ⋙ F) (w' : ∀ y, ι'.app y ≫ (adj.ofNatIsoLeft θ).counit.app y = 0),
      ∀ y, Nonempty (ShortComplex.mk _ _ (w' y)).Splitting :=
  ⟨ι ≫ Functor.whiskerLeft G θ.hom, fun y => by simp [w y], fun y => (hs y).map fun s =>
    s.ofIso (ShortComplex.isoMk (Iso.refl _) (θ.app (G.obj y)) (Iso.refl _) (by simp) (by simp))⟩

/-- Pullback along `α` is bijective on maps between sheaves that it sends to the unit, and the
classes of degree two of the unit that it kills are the multiples of one of them. -/
def KillsOneClass {P U : Prestack k} (α : U ⟶ P) : Prop :=
  (∀ a b, Nonempty ((hoPullback α).obj a ≅ unitSheaf U) →
      Nonempty ((hoPullback α).obj b ≅ unitSheaf U) →
        Function.Bijective ((hoPullback α).map : (a ⟶ b) → _)) ∧
    ∃ c : unitSheaf P ⟶ (unitSheaf P)⟦(2 : ℤ)⟧, (hoPullback α).map c = 0 ∧
      ∀ e : unitSheaf P ⟶ (unitSheaf P)⟦(2 : ℤ)⟧, (hoPullback α).map e = 0 →
        ∃ φ : unitSheaf P ⟶ unitSheaf P, e = φ ≫ c

/-- **A split comonadic pullback kills one class.** -/
theorem killsOneClass_of_split {P U : Prestack k} {α : U ⟶ P}
    {hE₀ : Quasicategory (QCoh P : SSet.{u + 1})} {hC₀ : Quasicategory (QCoh U : SSet.{u + 1})}
    {f' : (⟨_, hE₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hC₀⟩}
    {g' : (⟨_, hC₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hE₀⟩} (adj₂ : Bicategory.Adjunction f' g')
    (hα : AreNaturallyEquivalent (underlyingPullback α) f'.hom) (hcons : IsConservative f'.hom)
    (htot : ∀ V : CosimplicialObjectIn (QCoh P : SSet.{u + 1}), IsFSplit f'.hom V →
      HasPreservedTotalization f'.hom V)
    (hs : letI : Preadditive ((truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory :=
        hoPreadditive (isStableCategory_qcoh U)
      ∃ (M' : ((truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory ⥤
          ((truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory)
        (ι' : M' ⟶ TwoCells.toHo.obj (g' ≫ f'))
        (w' : ∀ x, ι'.app x ≫ (TwoCells.toHo.map adj₂.counit).app x = 0),
        (∀ x, Nonempty (ShortComplex.mk _ _ (w' x)).Splitting) ∧
        ∀ x z, IsShift (QCoh U : SSet.{u + 1}) (-1) x z → Nonempty (M'.obj (mk x) ≅ mk z))
    (hneg : ∀ j : ℤ, j < 0 → ∀ θ : unitSheaf U ⟶ (unitSheaf U)⟦j⟧, θ = 0) :
    KillsOneClass α := by
  obtain ⟨M', ι', w', hs', hM⟩ := hs
  obtain ⟨θ⟩ := hα.nonempty_iso_hoFunctor
  let F := hoPullback α
  obtain ⟨hc, ht⟩ := exists_isTriangulated_hoPullback α
  let _ : Preadditive ((truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory :=
    hoPreadditive (isStableCategory_qcoh U)
  let _ : HasShift ((truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory ℤ :=
    suspensionHasShift (isStableCategory_qcoh U)
  have : ∀ n : ℤ, (shiftFunctor
      ((truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory n).Additive :=
    additive_shiftFunctor_hoFunctor (isStableCategory_qcoh U)
  let F' : hoFunctor.obj (QCoh P : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh U : SSet.{u + 1}) :=
    HoCat.functor f'
  let G' : hoFunctor.obj (QCoh U : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh P : SSet.{u + 1}) :=
    HoCat.functor g'
  let θ' : F' ≅ F := θ.symm
  let adj' : F' ⊣ G' := TwoCells.homotopyAdjunction adj₂
  let M : hoFunctor.obj (QCoh U : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh U : SSet.{u + 1}) := M'
  let ι : M ⟶ G' ⋙ F' :=
    { app := fun x => ι'.app x
      naturality := fun x z m => (ι'.naturality m).trans
        (congrArg (ι'.app _ ≫ ·) (TwoCells.functor_comp_map g' f' m)) }
  have hw : ∀ y, ι.app y ≫ adj'.counit.app y = 0 := fun y => by
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective y
    exact w' _
  obtain ⟨ι₂, w₂, hs₂⟩ := exists_splitting_ofNatIsoLeft adj' θ' ι hw fun y => by
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective y
    exact hs' _
  have hM' : ∀ y, Nonempty (M'.obj y ≅ y⟦(-1 : ℤ)⟧) := fun y => by
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective y
    obtain ⟨z, hz⟩ := Truncated.HomotopyCategory.mk_surjective
      ((shiftFunctor ((truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory (-1 : ℤ)).obj
        (mk y))
    obtain ⟨i⟩ := hM y z ((isShift_iff (suspensionShiftIso (isStableCategory_qcoh U))
      (isStableCategory_qcoh U) (-1) y z).2 ⟨eqToIso hz.symm⟩)
    exact ⟨i ≪≫ eqToIso hz⟩
  have hdown : ∀ (a b : hoFunctor.obj (QCoh P : SSet.{u + 1})) (i i' : ℤ), i' < i →
      Nonempty (F.obj a ≅ (unitSheaf U)⟦i⟧) → Nonempty (F.obj b ≅ (unitSheaf U)⟦i'⟧) →
      ∀ φ : a ⟶ b, φ = 0 := fun a b i i' hii ha hb φ =>
    (TwoCells.subsingleton_hom_of_comonadic adj₂ hcons htot (isStableCategory_qcoh P)
      (fun n w hw => (nonempty_shift_iso_of_isSuspension
        (suspensionShiftIso (isStableCategory_qcoh P)) hw).map fun z =>
          (shiftFunctor _ (1 : ℤ)).mapIso (θ'.app _) ≪≫ ((F.commShiftIso (1 : ℤ)).app _).symm ≪≫
            F.mapIso z ≪≫ (θ'.app _).symm)
      hM' w' hs' (unitSheaf U) hneg a b hii (ha.map (θ'.app a ≪≫ ·))
      (hb.map (θ'.app b ≪≫ ·))).elim _ _
  let u := eqToIso (hoPullback_obj_unitSheaf α)
  refine ⟨fun a b ha hb => bijective_map_of_splitting_counit (adj'.ofNatIsoLeft θ') hM' hs₂ hdown
    ha hb, ?_⟩
  obtain ⟨c, hc₀, hgen, -⟩ := exists_class_generating_kernel (adj'.ofNatIsoLeft θ') hM' hs₂
    (a := unitSheaf P) fun a b i i' hii ha hb => hdown a b i i' hii
      (ha.map (· ≪≫ (shiftFunctor _ i).mapIso u)) (hb.map (· ≪≫ (shiftFunctor _ i').mapIso u))
  exact ⟨c, hc₀, hgen⟩

/-- A class pulls back to zero exactly when pullback kills it. -/
theorem pointClassPullback_eq_zero_iff {P U : Prestack k} (f : U ⟶ P)
    {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    (e : unitSheaf P ⟶ (hoPullback (toPoint P)).obj L) :
    pointClassPullback f e = 0 ↔ (hoPullback f).map e = 0 := by
  refine ⟨fun h => (cancel_mono (eqToHom (hoPullback_obj_base
    (toPoint_ext (f ≫ toPoint P) (toPoint U)) L))).1
      ((cancel_epi (eqToHom (hoPullback_obj_unitSheaf f).symm)).1 ?_), fun h => ?_⟩
  · rw [zero_comp, comp_zero]
    exact h
  · rw [pointClassPullback, pullClass, h, zero_comp, comp_zero]

section Unit

/-- Maps from the unit to its negative shifts vanish on the de Rham prestack of a smooth scheme. -/
theorem eq_zero_of_unit_shift_deRham (A : Over (Spec (CommRingCat.of k))) [Smooth A.hom]
    [IsSeparated A.hom] [QuasiCompact A.hom] {P : Prestack k}
    {e : (classicalPoints P.obj).left ⟶ schemePointsNerve A} (he : IsUnderlyingScheme P.obj A e)
    {j : ℤ} (hj : j < 0) (f : unitSheaf (deRham P) ⟶ (unitSheaf (deRham P))⟦j⟧) : f = 0 := by
  obtain ⟨F, η, hη⟩ := exists_schemeStacks k (smoothSeparatedFiniteType k).ι
  obtain ⟨Φ, Λ, hΛ, hloc⟩ := exists_crystalComparison_localization η hη
  let A' : (smoothSeparatedFiniteType k).FullSubcategory := ⟨A, ‹_›, ‹_›, ‹_›⟩
  obtain ⟨LA, hLA⟩ := hloc A'
  obtain ⟨_, K, ⟨eK⟩, hu⟩ :=
    exists_isUnitObject_of_isCompatibleLocalization (fun _ h => h.1) hΛ A' hLA
  obtain ⟨c, hc⟩ := exists_isPointwiseEquivalence_deRham_schemeStack (W := F.obj A')
    (isEquivalence_toAnimated k) he (η.app A') (hη A')
  obtain ⟨v, hv, hsub⟩ := exists_subsingleton_hom_unit (Y := P) hc hLA.1 eK
    (SymmetricMonoidalInfinityCategory.IsUnitObject.isUnitVertex hu) rfl
    (isUnitVertex_structureSheaf (deRham P)) hj
  obtain ⟨i⟩ := nonempty_iso_of_isShiftedField hv
    (isShiftedField_shift isShiftedField_structureSheaf j)
  obtain ⟨s⟩ := nonempty_iso_hoPullback_shift (deRhamMap (toPoint P)) j
  rw [← cancel_mono (s.inv ≫ (hoPullback (deRhamMap (toPoint P))).map i.inv), zero_comp]
  exact hsub.elim _ _

/-- **The unit on the de Rham prestack of an abelian variety** has no maps to its negative shifts
and only invertible non-zero endomorphisms. -/
theorem unit_conditions_pointsDeRham [IsAlgClosed k] (A : Over (Spec (CommRingCat.of k)))
    [GrpObj A] [IsAbelianVariety A] :
    (∀ j : ℤ, j < 0 →
      ∀ θ : unitSheaf (pointsDeRham A) ⟶ (unitSheaf (pointsDeRham A))⟦j⟧, θ = 0) ∧
      ∀ f : unitSheaf (pointsDeRham A) ⟶ unitSheaf (pointsDeRham A), f ≠ 0 → IsIso f := by
  have := IsAbelianVariety.smooth A
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have he := isUnderlyingScheme_functorPrestack (X₀ := A)
  obtain ⟨φ, hφ⟩ := exists_isPointwiseEquivalence_deRham_functorDeRham he
  have : (hoPullback φ).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlying_pullback_of_fibrewise φ hφ)
  obtain ⟨_, _⟩ := exists_isTriangulated_hoPullback φ
  let i := eqToIso (hoPullback_obj_unitSheaf φ)
  refine ⟨fun j hj θ => (hoPullback φ).map_injective ?_,
    ((hom_conditions_iff (hoPullback φ) i).1 (unit_conditions_deRham A
      (bijective_smul_id_structureModule_of_appTop A (IsAbelianVariety.bijective_appTop A))
        he)).2.1⟩
  let s := ((hoPullback φ).commShiftIso j).app _ ≪≫ (shiftFunctor _ j).mapIso i
  rw [Functor.map_zero, ← cancel_mono s.hom, ← cancel_epi i.inv, zero_comp, comp_zero]
  exact eq_zero_of_unit_shift_deRham A he hj _

end Unit

section Atlas

variable {P U : Prestack k} {α : U ⟶ P} (hα : IsConservative (underlyingPullback α))
  (hk : KillsOneClass α)

include hα hk in
/-- **A sheaf that is trivial over such a covering is trivial.** -/
theorem eq_one_of_pullbackClass_eq_one {c : SheafClasses P} (h : pullbackClass α c = 1) :
    c = 1 := by
  obtain ⟨M, rfl⟩ := exists_sheafClass_eq c
  rw [pullbackClass_sheafClass, ← sheafClass_structureSheaf, sheafClass_eq_iff] at h
  obtain ⟨i⟩ := h
  let u := eqToIso (hoPullback_obj_unitSheaf α)
  let v : (hoPullback α).obj (unitSheaf P) ≅ (hoPullback α).obj (hoObj M) := u ≪≫ i.symm
  obtain ⟨φ, hφ⟩ := (hk.1 (unitSheaf P) (hoObj M) ⟨u⟩ ⟨i⟩).2 v.hom
  have : (hoPullback α).ReflectsIsomorphisms := hα.reflectsIsomorphisms_hoFunctor
  have : IsIso ((hoPullback α).map φ) := by rw [hφ]; infer_instance
  have := isIso_of_reflects_iso φ (hoPullback α)
  rw [← sheafClass_structureSheaf, sheafClass_eq_iff]
  exact ⟨(asIso φ).symm⟩

variable (hend : ∀ f : unitSheaf U ⟶ unitSheaf U, f ≠ 0 → IsIso f)

include hα hk hend in
/-- **Classes that the covering kills**: if along one map one of them dies and another one does not,
the first is zero. -/
theorem eq_zero_of_pointClassPullback {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    (i : L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    {e e' : unitSheaf P ⟶ (hoPullback (toPoint P)).obj L} (he : pointClassPullback α e = 0)
    (he' : pointClassPullback α e' = 0) {Y : Prestack k} (t : Y ⟶ P)
    (ht : pointClassPullback t e = 0) (ht' : pointClassPullback t e' ≠ 0) : e = 0 := by
  have := additive_hoPullback α
  have := additive_hoPullback t
  obtain ⟨s⟩ := nonempty_iso_hoPullback_shift (toPoint P) 2
  let j := (hoPullback (toPoint P)).mapIso i ≪≫ s
  obtain ⟨hbij, c, -, hgen⟩ := hk
  rw [pointClassPullback_eq_zero_iff] at he he' ht
  obtain ⟨φ, hφ⟩ := hgen (e ≫ j.hom) (by rw [Functor.map_comp, he, zero_comp])
  obtain ⟨φ', hφ'⟩ := hgen (e' ≫ j.hom) (by rw [Functor.map_comp, he', zero_comp])
  by_contra h
  let u := eqToIso (hoPullback_obj_unitSheaf α)
  have hφ₀ : (hoPullback α).map φ ≠ 0 := fun h₀ => h (by
    rw [(hbij _ _ ⟨u⟩ ⟨u⟩).1 (h₀.trans (Functor.map_zero _ _ _).symm), zero_comp] at hφ
    exact (cancel_mono j.hom).1 (hφ.trans zero_comp.symm))
  have : IsIso (u.inv ≫ (hoPullback α).map φ ≫ u.hom) := hend _ fun h₀ => hφ₀ (by
    rw [← cancel_epi u.inv, ← cancel_mono u.hom, Category.assoc, h₀, comp_zero, zero_comp])
  have := IsIso.of_isIso_comp_left u.inv ((hoPullback α).map φ ≫ u.hom)
  have := IsIso.of_isIso_comp_right ((hoPullback α).map φ) u.hom
  have : (hoPullback α).ReflectsIsomorphisms := hα.reflectsIsomorphisms_hoFunctor
  have := isIso_of_reflects_iso φ (hoPullback α)
  refine ht' ((pointClassPullback_eq_zero_iff t e').2 ?_)
  have h₁ : e' = φ' ≫ inv φ ≫ e := by
    rw [← cancel_mono j.hom, hφ', Category.assoc, Category.assoc, hφ, IsIso.inv_hom_id_assoc]
  rw [h₁, Functor.map_comp, Functor.map_comp, ht, comp_zero, comp_zero]

include hα hk hend in
/-- **A line bundle on the product with a derived point is trivial** if it is so at the points of
the derived point, over the covering and, up to the derived point, along a map along which another
line bundle, also constant over the covering, is not constant. -/
theorem eq_one_of_derivedPoint [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} (D : DerivedPoint hm O)
    {c c' : SheafClasses (Prestack.prod O P)} (hc' : IsUnit c')
    (hpt : ∀ o : Prestack.point k ⟶ O,
      pullbackClass (Prestack.prod.lift (toPoint P ≫ o) (𝟙 P)) c = 1)
    (hc : pullbackClass (Prestack.prod.map (𝟙 O) α) c = 1) {b : SheafClasses U}
    (hb : pullbackClass (Prestack.prod.map (𝟙 O) α) c' = pullbackClass (Prestack.prod.snd O U) b)
    {Y : Prestack k} (y : Prestack.point k ⟶ Y) (t : Y ⟶ P) {v : SheafClasses O}
    (ht : pullbackClass (Prestack.prod.map (𝟙 O) t) c = pullbackClass (Prestack.prod.fst O Y) v)
    (ht' : ∀ w : SheafClasses Y,
      pullbackClass (Prestack.prod.map (𝟙 O) t) c' ≠ pullbackClass (Prestack.prod.snd O Y) w) :
    c = 1 := by
  obtain ⟨o, ho⟩ := D.exists_point_detecting
  obtain ⟨δ⟩ := D.nonempty_colourFromPoint_iso_degree
    (L := (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧) (Iso.refl _)
  let s : ∀ V : Prestack k, V ⟶ Prestack.prod O V := fun V =>
    Prestack.prod.lift (toPoint V ≫ o) (𝟙 V)
  have hs : ∀ V, s V ≫ Prestack.prod.snd O V = 𝟙 V := fun V => Prestack.prod.lift_snd _ _
  have hsm : ∀ {V V' : Prestack k} (g : V ⟶ V'), s V ≫ Prestack.prod.map (𝟙 O) g = g ≫ s V' :=
    fun {V V'} g => Prestack.prod.hom_ext
      (by rw [Category.assoc, Prestack.prod.map_fst, Category.comp_id, Prestack.prod.lift_fst,
        Category.assoc, Prestack.prod.lift_fst, ← Category.assoc,
        toPoint_ext (g ≫ toPoint V') (toPoint V)])
      (by rw [Category.assoc, Prestack.prod.map_snd, ← Category.assoc, Prestack.prod.lift_snd,
        Category.id_comp, Category.assoc, Prestack.prod.lift_snd, Category.comp_id])
  -- the second bundle, made trivial on the closed point
  obtain ⟨u, rfl⟩ := hc'
  let q := Units.map (pullbackClass (Prestack.prod.snd O P)) (Units.map (pullbackClass (s P)) u)
  have hq : ∀ {V : Prestack k} (g : V ⟶ P),
      pullbackClass (Prestack.prod.map (𝟙 O) g) (Units.val (u * q⁻¹)) = 1 ↔
        pullbackClass (Prestack.prod.map (𝟙 O) g) (Units.val u) =
          pullbackClass (Prestack.prod.snd O V) (pullbackClass (g ≫ s P) (Units.val u)) :=
    fun {V} g => by
      rw [← Units.coe_map, Units.val_eq_one, map_mul, map_inv, mul_inv_eq_one, ← Units.val_inj]
      refine Eq.congr_right ?_
      change pullbackClass _ (pullbackClass _ (pullbackClass _ (Units.val u))) = _
      rw [pullbackClass_pullbackClass, Prestack.prod.map_snd, ← pullbackClass_pullbackClass,
        pullbackClass_pullbackClass g]
  have hq₀ : pullbackClass (s P) (Units.val (u * q⁻¹)) = 1 := by
    rw [← Units.coe_map, Units.val_eq_one, map_mul, map_inv, mul_inv_eq_one, ← Units.val_inj]
    change _ = pullbackClass _ (pullbackClass _ (pullbackClass _ (Units.val u)))
    rw [pullbackClass_pullbackClass (s P), hs, DerivedPoint.pullbackClass_id_apply]
    rfl
  obtain ⟨e, he⟩ := D.exists_isBundleOfClass_of_pullback_eq_one δ (ho P c (hpt o))
  obtain ⟨e', he'⟩ := D.exists_isBundleOfClass_of_pullback_eq_one δ (ho P _ hq₀)
  refine he.eq_one_iff_prod.2 (eq_zero_of_pointClassPullback hα hk hend (Iso.refl _)
    ((he.pullback_prod α).eq_one_iff_prod.1 hc) ((he'.pullback_prod α).eq_one_iff_prod.1
      ((hq α).2 ?_)) t ((he.pullback_prod t).eq_one_iff_prod.1 ?_)
    fun h => ht' _ ((hq t).1 ((he'.pullback_prod t).eq_one_iff_prod.2 h)))
  · rw [← hsm, ← pullbackClass_pullbackClass, hb, pullbackClass_pullbackClass (s _), hs,
      DerivedPoint.pullbackClass_id_apply]
  · have h := (he.pullback_prod t).pullback_point (Iso.refl _) y
    rw [ht, pullbackClass_pullbackClass, Prestack.prod.map_fst, Category.comp_id] at h
    have h' := congrArg (pullbackClass (Prestack.prod.lift (𝟙 O) (toPoint O))) h
    rw [pullbackClass_pullbackClass, Prestack.prod.lift_fst, DerivedPoint.pullbackClass_id_apply,
      map_one] at h'
    rw [ht, h', map_one]

end Atlas

section Degree

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} {d : ℤ} {W : Over (Spec (CommRingCat.of k))}
  [LocallyOfFiniteType W.hom] [IsSeparated W.hom] {r : (picardDegreeFunctor x d).RepresentableBy W}
  {Lu : (X ⊗ W).left.LineBundle} (hLu : IsUniversal r Lu)
  (hneg : ∀ j : ℤ, j < 0 →
    ∀ θ : unitSheaf (pointsDeRham W) ⟶ (unitSheaf (pointsDeRham W))⟦j⟧, θ = 0)

include hneg in
/-- **The atlas of one degree kills one class.** -/
theorem IsUniversal.killsOneClass_degreeAtlas :
    KillsOneClass (ClassicalPrestack.deRhamMap (degreeAtlas Lu hLu.hasFibreDegree) :
      pointsDeRham W ⟶ (degreePiece X d).deRham) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨hE₀, hE⟩ := exists_isPresentable_qcoh_deRham_degreePiece (X := X) d
  have hΓ := isEquivalence_dmodPullback_degreePieceSplit x (surjective_app_snd_left x) r
  have hC₀ := quasicategory_hoSheaves (schemePrestack W).deRham
  obtain ⟨f', g', adj₂, hf, -, hc, ht, M', ι', w', -, -, -, hs, hM⟩ :=
    exists_splitComonadic_timesGm hm W ⟨_, hΓ.isPresentable_iff.2 hE⟩ hΓ
      (U := (schemePrestack W).deRham) (hE₀ := hE₀) (hC₀ := hC₀) (hY₀ := hC₀) (l := 𝟙 _)
      (isEquivalence_of_isIso (𝟙 (QCoh (schemePrestack W).deRham : SSet.{u + 1})))
  exact killsOneClass_of_split adj₂
    (areNaturallyEquivalent_cancel_left hΓ hLu.areNaturallyEquivalent_split_comp hf) hc ht
    ⟨M', ι', w', hs, hM⟩ hneg

end Degree

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end

import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PointOfCrystals
import Canon.Lemmas.ClassicalLanglands.DeRham.Finiteness
import Canon.Lemmas.DerivedGeometry.FunctorDeRham
import Canon.Lemmas.DerivedGeometry.FunctorPrestack
import Canon.Lemmas.DerivedGeometry.PointCohomology.Evaluation
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Proofs.Assembly
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Proofs.AssemblyComparisons
import Canon.Lemmas.LanglandsSpectral.RK1.Rigidity.Proofs.PrestackClasses

/-!
# Classes on the de Rham prestack of a smooth scheme

For a smooth separated scheme `X` of finite type the classes of degree `n` on its de Rham prestack,
over the de Rham prestack of the point, are `Ext^n(O, O)` of D-modules, semilinearly.  So high
classes vanish when `X` is proper, and the automorphisms of the unit come from the point when
the global functions are constants.

## Main results

* `LanglandsSpectral.exists_classes_equiv`: classes are extensions.
* `LanglandsSpectral.class_eq_zero_of_lt`: classes above twice the dimension vanish.
* `LanglandsSpectral.exists_iso_of_unit_iso`: automorphisms of the unit.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack InfinityFoundations CategoryTheory.Abelian

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] ClassicalLanglands.hasExt_differentialOperatorSheaf

/-- Two shifts of the field on the point in the same degree are isomorphic. -/
theorem nonempty_iso_of_isShiftedField {n : ℤ}
    {u v : hoFunctor.obj (QCoh (deRham (point k)) : SSet.{u + 1})} (hu : IsShiftedField n u)
    (hv : IsShiftedField n v) : Nonempty (u ≅ v) := by
  have : (hoEvaluation k).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlyingEvaluation_groundDeRhamPoint k)
  obtain ⟨a⟩ := hu
  obtain ⟨b⟩ := hv
  exact ⟨(hoEvaluation k).preimageIso (a ≪≫ b.symm)⟩

/-- Semilinear bijections on classes pass to an equivalent prestack. -/
theorem exists_classes_equiv_of_equivalence {P Y : Prestack k} (ψ : P ⟶ Y)
    (hψ : IsPointwiseEquivalence ψ) {S : Prestack k} {t : Y ⟶ S} {t' : P ⟶ S} (ht : ψ ≫ t = t')
    {u : hoFunctor.obj (QCoh S : SSet.{u + 1})} {A : Type*} [AddCommGroup A] [Module k A] :
    letI := hoPreadditive (isStableCategory_qcoh (k := k) Y)
    letI := hoPreadditive (isStableCategory_qcoh (k := k) P)
    ∀ β : (unitSheaf P ⟶ (hoPullback t').obj u) →+ A, Function.Bijective β →
      ∃ β' : (unitSheaf Y ⟶ (hoPullback t).obj u) →+ A, Function.Bijective β' ∧
        ∀ (σ : u ⟶ u) (b : k), (∀ f, β (f ≫ (hoPullback t').map σ) = b • β f) →
          ∀ g, β' (g ≫ (hoPullback t).map σ) = b • β' g := by
  intro β hβ
  have hY := isStableCategory_qcoh (k := k) Y
  have hP := isStableCategory_qcoh (k := k) P
  let := hoPreadditive hY
  let := hoPreadditive hP
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) :=
    quasicategory_of_innerFibration (moduleFamilyProj k)
  have : (hoPullback ψ).IsEquivalence := hψ.isEquivalence_qcohHo_map
  have : (hoPullback ψ).Additive :=
    have := hY.quasicategory
    have := hP.quasicategory
    have := hasFiniteBiproducts_hoFunctor hY
    have := hasFiniteBiproducts_hoFunctor hP
    have := hasBinaryBiproducts_of_finite_biproducts (hoFunctor.obj (QCoh Y : SSet.{u + 1}))
    have := hasBinaryBiproducts_of_finite_biproducts (hoFunctor.obj (QCoh P : SSet.{u + 1}))
    have := preservesBinaryBiproducts_of_preservesBinaryProducts (hoPullback ψ)
    Functor.additive_of_preservesBinaryBiproducts _
  have hcomp : hoPullback t ⋙ hoPullback ψ = hoPullback t' := by rw [← hoPullback_comp, ht]
  let j := eqToIso (hoPullback_obj_unitSheaf ψ)
  let j' := eqToIso (hoPullback_obj_base ht u)
  let γ : (unitSheaf Y ⟶ (hoPullback t).obj u) →+ (unitSheaf P ⟶ (hoPullback t').obj u) :=
    { toFun := fun g => j.inv ≫ (hoPullback ψ).map g ≫ j'.hom
      map_zero' := by simp
      map_add' := fun g g' => by simp }
  refine ⟨β.comp γ, hβ.comp ?_, fun σ b hb g => (congrArg β ?_).trans (hb (γ g))⟩
  · exact ((Iso.homCongr j j').bijective).comp
      (Functor.FullyFaithful.ofFullyFaithful (hoPullback ψ)).homEquiv.bijective
  · change j.inv ≫ (hoPullback ψ).map (g ≫ (hoPullback t).map σ) ≫ j'.hom =
      (j.inv ≫ (hoPullback ψ).map g ≫ j'.hom) ≫ (hoPullback t').map σ
    have h : (hoPullback ψ).map ((hoPullback t).map σ) =
        j'.hom ≫ (hoPullback t').map σ ≫ j'.inv :=
      Functor.congr_hom hcomp σ
    rw [(hoPullback ψ).map_comp, h]
    simp

variable (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [Smooth X.hom]
  [IsSeparated X.hom] [QuasiCompact X.hom]
  (t : (functorDeRham k).obj ((Scheme.schemePoints (CommRingCat.of k)).obj X) ⟶ deRham (point k))

/-- Classes on the de Rham prestack of a prestack with underlying smooth scheme `X` over the
point are extensions. -/
theorem exists_classes_equiv_deRham {P : Prestack k}
    {e : (classicalPoints P.obj).left ⟶ schemePointsNerve X} (he : IsUnderlyingScheme P.obj X e)
    (n : ℕ) :
    letI := hoPreadditive (isStableCategory_qcoh (deRham P))
    ∃ u, IsShiftedField (k := k) n u ∧
      ∃ β : (unitSheaf (deRham P) ⟶ (hoPullback (deRhamMap (toPoint P))).obj u) →+
          Ext (structureModule X) (structureModule X) n,
        Function.Bijective β ∧ ∃ τ : k ≃+* k, ∀ (a : k) (σ : u ⟶ u),
          (hoEvaluation k).map σ = hoScalar a _ →
            ∀ f, β (f ≫ (hoPullback (deRhamMap (toPoint P))).map σ) = τ a • β f := by
  -- crystals on the scheme and on the point
  let B := AlgebraicGeometry.Spec (CommRingCat.of k)
  obtain ⟨F, η, hη⟩ := exists_schemeStacks k (smoothSeparatedFiniteType k).ι
  obtain ⟨Φ, Λ, hΛ, -, hloc⟩ := exists_isCrystalPointComparison_of_single η hη fun _ hΛ X =>
    exists_isLocalizationAt_single_of_isExtendedCrystal η hη hΛ X
  choose L hL using hloc
  choose o K heK hu using fun X : (smoothSeparatedFiniteType k).FullSubcategory =>
    exists_isUnitObject_of_isCompatibleLocalization (fun _ h => h.1) hΛ X (hL X)
  obtain ⟨X', rfl⟩ : ∃ X' : (smoothSeparatedFiniteType k).FullSubcategory, X'.obj = X :=
    ⟨⟨X, ‹_›, ‹_›, ‹_›⟩, rfl⟩
  have : Smooth (Over.mk (𝟙 B)).hom := inferInstanceAs (Smooth (𝟙 B))
  have : IsSeparated (Over.mk (𝟙 B)).hom := inferInstanceAs (IsSeparated (𝟙 B))
  have : QuasiCompact (Over.mk (𝟙 B)).hom := inferInstanceAs (QuasiCompact (𝟙 B))
  let X₀ : (smoothSeparatedFiniteType k).FullSubcategory := ⟨Over.mk (𝟙 B), ‹_›, ‹_›, ‹_›⟩
  have : IsIso X₀.obj.hom := inferInstanceAs (IsIso (𝟙 B))
  let f : X' ⟶ X₀ := ObjectProperty.homMk (Over.homMk X'.obj.hom (Category.comp_id _))
  obtain ⟨c, hc⟩ := exists_isPointwiseEquivalence_deRham_schemeStack (W := F.obj X')
    (isEquivalence_toAnimated k) he (η.app X') (hη X')
  have ht := isPointwiseEquivalence_deRhamMap_toPoint_of_final (W := F.obj X₀)
    (isEquivalence_toAnimated k) (η.app X₀) (hη X₀)
  exact exists_unitExt_equiv (Y := P) hc ht (hL X').1 (hL X₀).1 (heK X').some
    (SymmetricMonoidalInfinityCategory.IsUnitObject.isUnitVertex (hu X')) (heK X₀).some
    (SymmetricMonoidalInfinityCategory.IsUnitObject.isUnitVertex (hu X₀))
    (bijective_smul_id_structureModule_of_isIso k X₀.obj) rfl rfl
    (hΛ.exists_scalarPullbackIso (fun _ h => h.1) f (hL X') (hL X₀) (heK X') (heK X₀))
    (isUnitVertex_structureSheaf (deRham P)) n

/-- Classes are extensions on a prestack equivalent to the de Rham prestack of one with
underlying smooth scheme `X`. -/
theorem exists_classes_equiv_of_isUnderlyingScheme {P Y : Prestack k}
    {e : (classicalPoints P.obj).left ⟶ schemePointsNerve X} (he : IsUnderlyingScheme P.obj X e)
    (ψ : deRham P ⟶ Y) (hψ : IsPointwiseEquivalence ψ) (t : Y ⟶ deRham (point k)) (n : ℕ) :
    letI := hoPreadditive (isStableCategory_qcoh Y)
    ∃ u, IsShiftedField (k := k) n u ∧
      ∃ β : (unitSheaf Y ⟶ (hoPullback t).obj u) →+ Ext (structureModule X) (structureModule X) n,
        Function.Bijective β ∧ ∃ τ : k ≃+* k, ∀ (a : k) (σ : u ⟶ u),
          (hoEvaluation k).map σ = hoScalar a _ →
            ∀ f, β (f ≫ (hoPullback t).map σ) = τ a • β f := by
  obtain ⟨u, hu', β, hβ, τ, hτ⟩ := exists_classes_equiv_deRham X he n
  obtain ⟨β', hβ', h'⟩ :=
    exists_classes_equiv_of_equivalence ψ hψ (hom_ext_deRham_point (ψ ≫ t) _) β hβ
  exact ⟨u, hu', β', hβ', τ, fun a σ hσ g => h' σ (τ a) (hτ a σ hσ) g⟩

/-- **Classes on the de Rham prestack of a smooth scheme are extensions.** -/
theorem exists_classes_equiv (n : ℕ) :
    letI := hoPreadditive (isStableCategory_qcoh (k := k)
      ((functorDeRham k).obj ((Scheme.schemePoints (CommRingCat.of k)).obj X)))
    ∃ u, IsShiftedField (k := k) n u ∧
      ∃ β : (unitSheaf ((functorDeRham k).obj ((Scheme.schemePoints (CommRingCat.of k)).obj X)) ⟶
          (hoPullback t).obj u) →+ Ext (structureModule X) (structureModule X) n,
        Function.Bijective β ∧ ∃ τ : k ≃+* k, ∀ (a : k) (σ : u ⟶ u),
          (hoEvaluation k).map σ = hoScalar a _ →
            ∀ f, β (f ≫ (hoPullback t).map σ) = τ a • β f := by
  obtain ⟨ψ, hψ⟩ := exists_isPointwiseEquivalence_deRham_functorDeRham
    (isUnderlyingScheme_functorPrestack (X₀ := X))
  exact exists_classes_equiv_of_isUnderlyingScheme X (isUnderlyingScheme_functorPrestack (X₀ := X))
    ψ hψ t n

omit [IsSeparated X.hom] in
/-- **Classes above twice the dimension vanish.** -/
theorem class_eq_zero_of_lt [IsProper X.hom] (d : ℕ) [SmoothOfRelativeDimension d X.hom] {n : ℕ}
    (hn : 2 * d < n) :
    letI := suspensionHasShift (isStableCategory_qcoh (deRham (point k)))
    letI := hoPreadditive (isStableCategory_qcoh (k := k)
      ((functorDeRham k).obj ((Scheme.schemePoints (CommRingCat.of k)).obj X)))
    ∀ x : unitSheaf ((functorDeRham k).obj ((Scheme.schemePoints (CommRingCat.of k)).obj X)) ⟶
      (hoPullback t).obj ((unitSheaf (deRham (point k)))⟦(n : ℤ)⟧), x = 0 := by
  intro x
  let := hoPreadditive (isStableCategory_qcoh (k := k)
    ((functorDeRham k).obj ((Scheme.schemePoints (CommRingCat.of k)).obj X)))
  obtain ⟨u, hu, β, hβ, -⟩ := exists_classes_equiv X t n
  obtain ⟨i⟩ :=
    nonempty_iso_of_isShiftedField (isShiftedField_shift isShiftedField_structureSheaf n) hu
  have := ClassicalLanglands.subsingleton_ext_structureModule_of_lt (X := X) d hn
  rw [← cancel_mono ((hoPullback t).map i.hom), zero_comp]
  exact hβ.1 (Subsingleton.elim _ _)

/-- **Automorphisms of the unit come from the point** when the endomorphisms of `O` are the
constants. -/
theorem exists_iso_of_unit_iso
    (hk : Function.Bijective fun a : k => a • 𝟙 (structureModule X))
    (w : unitSheaf ((functorDeRham k).obj ((Scheme.schemePoints (CommRingCat.of k)).obj X)) ≅
      unitSheaf ((functorDeRham k).obj ((Scheme.schemePoints (CommRingCat.of k)).obj X))) :
    ∃ s : unitSheaf (deRham (point k)) ≅ unitSheaf (deRham (point k)),
      eqToHom (hoPullback_obj_unitSheaf t).symm ≫ (hoPullback t).map s.hom ≫
        eqToHom (hoPullback_obj_unitSheaf t) = w.hom := by
  let := hoPreadditive (isStableCategory_qcoh (k := k)
    ((functorDeRham k).obj ((Scheme.schemePoints (CommRingCat.of k)).obj X)))
  let := hoPreadditive (isStableCategory_qcoh (deRham (point k)))
  obtain ⟨u, hu, β, hβ, τ, hτ⟩ := exists_classes_equiv X t 0
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_end hu
  obtain ⟨i⟩ := nonempty_iso_of_isShiftedField (k := k) isShiftedField_structureSheaf hu
  let f₀ := (eqToIso (hoPullback_obj_unitSheaf t).symm ≪≫ (hoPullback t).mapIso i)
  obtain ⟨c₀, hc₀⟩ := hk.2 (Ext.linearEquiv₀ (R := k) (β f₀.hom))
  obtain ⟨c, hc⟩ := hk.2 (Ext.linearEquiv₀ (R := k) (β (w.hom ≫ f₀.hom)))
  rcases eq_or_ne c₀ 0 with h0 | h0
  · -- the unit is zero
    have hz : f₀.hom = 0 := hβ.1 ((Ext.linearEquiv₀ (R := k)).injective (hc₀.symm.trans (by
      rw [h0]; simp)))
    have hu0 : IsZero (unitSheaf ((functorDeRham k).obj
        ((Scheme.schemePoints (CommRingCat.of k)).obj X))) :=
      (IsZero.iff_id_eq_zero _).2 (f₀.hom_inv_id.symm.trans (by rw [hz, zero_comp]))
    exact ⟨Iso.refl _, hu0.eq_of_src _ _⟩
  · let a := τ.symm (c / c₀)
    have hw : f₀.hom ≫ (hoPullback t).map (σ a) = w.hom ≫ f₀.hom := by
      refine hβ.1 ((Ext.linearEquiv₀ (R := k)).injective ?_)
      rw [hτ a (σ a) (hσ a), map_smul]
      refine (congrArg (τ a • ·) hc₀.symm).trans (Eq.trans ?_ hc)
      rw [smul_smul, τ.apply_symm_apply, div_mul_cancel₀ c h0]
    have ha : IsIso (σ a : u ⟶ u) := by
      refine (isUnit_iff_isIso (σ a : u ⟶ u)).1 ((IsUnit.mk0 a fun ha => ?_).map σ)
      have hc0 : c = 0 := by
        simpa [a, h0] using (congrArg τ ha).trans (map_zero τ)
      have hz : w.hom ≫ f₀.hom = 0 :=
        hβ.1 ((Ext.linearEquiv₀ (R := k)).injective (hc.symm.trans (by rw [hc0]; simp)))
      exact h0 (hk.1 (hc₀.trans (by
        rw [(cancel_epi w.hom).1 (hz.trans comp_zero.symm)]
        simp)))
    refine ⟨i ≪≫ asIso (σ a : u ⟶ u) ≪≫ i.symm, ?_⟩
    rw [← cancel_mono f₀.hom, ← hw]
    simp [f₀]

end LanglandsSpectral

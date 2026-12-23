import Canon.ClassicalLanglands.ChernClass
import Canon.LanglandsStatement.CompactSupportDeRham
import Canon.Lemmas.LanglandsStatement.DimensionPart
import Canon.Lemmas.LanglandsStatement.SupportedExtUniv

/-!
# D-modules on a rational point

On a scheme `Y` isomorphic to its base field all functions are constants, the Chern class of
every line bundle is zero, and the identity of `O` gives a non-zero class of degree zero, which
stays non-zero when restricted to the whole point.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry
open DerivedGeometry ClassicalLanglands TopologicalSpace Opposite

namespace LanglandsStatement.RationalPoint

attribute [local instance] SheafOfModules.hasExt sectionsAlgebra

variable {k : Type u} [Field k] (Y : Over (Spec (CommRingCat.of k))) [IsIso Y.hom]

/-- A rational point has one point. -/
theorem subsingleton : Subsingleton Y.left := by
  have : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  exact (Scheme.homeoOfIso (asIso Y.hom)).injective.subsingleton

/-- And it has one. -/
theorem nonempty : Nonempty Y.left :=
  ⟨(Scheme.homeoOfIso (asIso Y.hom)).symm (IsLocalRing.closedPoint k)⟩

/-- All functions are constants. -/
theorem surjective_algebraMap (U : Y.left.Opens) :
    Function.Surjective (algebraMap k Γ(Y.left, U)) := by
  have := subsingleton Y
  by_cases h : U = ⊥
  · subst h
    exact fun a => ⟨0, Subsingleton.elim _ _⟩
  · obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty U).1 h
    obtain rfl : U = ⊤ :=
      Opens.ext (Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)
    have key : ∀ {S T : Scheme.{u}} (f : S ⟶ T) [IsIso f] (e : (⊤ : S.Opens) ≤ f ⁻¹ᵁ ⊤),
        IsIso (f.appLE ⊤ ⊤ e) := fun f _ e => by
      rw [show f.appLE ⊤ ⊤ e = f.app ⊤ from Scheme.Hom.appLE_eq_app (U := ⊤) f]
      exact (inferInstance : IsIso (f.app ⊤))
    have : IsIso (Y.hom.appLE ⊤ ⊤ le_top) := key _ _
    exact (ConcreteCategory.bijective_of_isIso (C := CommRingCat)
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Y.hom.appLE ⊤ ⊤ le_top)).surjective

/-- An operator that kills `1` is zero, so the class of every line bundle is zero. -/
theorem chernClass_eq_zero [CharZero k] (L : Y.left.Modules) (hL : HasFrames L) :
    chernClass Y L hL = 0 := by
  have hz : IsZero (augmentationIdeal Y) := by
    rw [IsZero.iff_id_eq_zero]
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
      (LinearMap.ext fun (P : augmentationSections Y U.unop) => ?_))
    refine Subtype.ext (Subtype.ext (funext fun V => LinearMap.ext fun (s : Γ(Y.left, V.1)) => ?_))
    obtain ⟨c, rfl⟩ := surjective_algebraMap Y V.1 s
    change (P.1.1 V) (algebraMap k Γ(Y.left, V.1) c) = 0
    rw [Algebra.algebraMap_eq_smul_one, map_smul, P.2 V, smul_zero]
  show (augmentationSequence_shortExact Y).extClass.comp
    (logSequence_shortExact Y L hL).extClass rfl = 0
  have h0 : (augmentationSequence_shortExact Y).extClass = 0 := by
    rw [← Ext.comp_mk₀_id (augmentationSequence_shortExact Y).extClass,
      show 𝟙 (augmentationSequence Y).X₁ = 0 from hz.eq_of_src _ _, Ext.mk₀_zero, Ext.comp_zero]
  rw [h0]
  exact (logSequence_shortExact Y L hL).extClass.zero_comp _ _ _ _

/-- The identity of the functions is not zero. -/
theorem id_structureModule_ne_zero : 𝟙 (structureModule Y) ≠ 0 := by
  intro h
  have h1 : (1 : Γ(Y.left, ⊤)) = 0 :=
    congrArg (fun f : structureModule Y ⟶ structureModule Y =>
      ((f.val.app (op ⊤)).hom (1 : Γ(Y.left, ⊤)) : Γ(Y.left, ⊤))) h
  have := nonempty Y
  have : Nonempty (⊤ : Y.left.Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  exact one_ne_zero h1

variable [CharZero k] [Smooth Y.hom]

/-- There is a non-zero class of degree zero. -/
theorem exists_degreeZero_ne_zero :
    ∃ x : (pointPushforward Y 0).obj (structureModule Y), x ≠ 0 := by
  let x : (pointPushforward Y 0).obj (structureModule Y) := fun p => fun m =>
    if hp : p = 0 then
      (show m.1 = 0 by have := m.2; omega) ▸
        Ext.mk₀ (sectionsSupportedInι (structureModule Y) (dimensionLocus Y p))
    else 0
  refine ⟨x, fun h => id_structureModule_ne_zero Y ?_⟩
  have h3 : Ext.mk₀ (sectionsSupportedInι (structureModule Y) (dimensionLocus Y 0)) = 0 :=
    congrFun (congrFun h 0) ⟨0, rfl⟩
  have := isIso_sectionsSupportedInι (structureModule Y) (dimensionLocus_eq_top Y 0)
  have h4 := Ext.addEquiv₀.symm.injective (h3.trans (map_zero _).symm)
  exact (IsIso.inv_hom_id (sectionsSupportedInι (structureModule Y) (dimensionLocus Y 0))).symm.trans
    ((congrArg (inv (sectionsSupportedInι (structureModule Y) (dimensionLocus Y 0)) ≫ ·) h4).trans
      Limits.comp_zero)

/-- Restriction to the whole point does not kill all classes of degree zero. -/
theorem exists_restriction_ne_zero [IsProper Y.hom] {Z : Set Y.left} (hZ : IsClosed Z)
    (h : Z = Set.univ) {e : ℤ} (he : e = 0) :
    ∃ (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) (x : (pointPushforward Y e).obj M),
      ((deRhamRestriction Y hZ e).app M).hom x ≠ 0 := by
  subst h he
  have := isIso_sectionsSupportedInι (structureModule Y) (dimensionLocus_eq_top Y 0)
  let ι := sectionsSupportedInι (structureModule Y) (dimensionLocus Y 0)
  have hO : 𝟙 (structureModuleOfDim Y 0) ≠ 0 := fun h0 => id_structureModule_ne_zero Y (calc
      𝟙 (structureModule Y) = inv ι ≫ 𝟙 _ ≫ ι :=
        (((inv ι) ≫= Category.id_comp ι).trans (IsIso.inv_hom_id ι)).symm
      _ = 0 := by rw [h0, Limits.zero_comp, Limits.comp_zero])
  obtain ⟨a, ha⟩ := supportDual_univ_ofExt_ne_zero.{u, u, u} (k := k)
    (R := differentialOperatorSheaf Y) hO
  refine ⟨structureModuleOfDim Y 0,
    (Pi.single 0 a : ∀ p : ℕ, IntExt (structureModuleOfDim Y p)
      (structureModuleOfDim Y 0) ((p : ℤ) + 0)), fun h0 => ?_⟩
  refine ha ((congrArg (SupportDual.ofExt (k := k) (structureModuleOfDim Y 0)
    (structureModuleOfDim Y 0) isClosed_univ 0 0)
      (Pi.single_eq_same (M := fun p : ℕ => IntExt (structureModuleOfDim Y p)
        (structureModuleOfDim Y 0) ((p : ℤ) + 0)) 0 a).symm).trans ?_)
  exact congrArg Subtype.val (congrFun h0 0)

end LanglandsStatement.RationalPoint

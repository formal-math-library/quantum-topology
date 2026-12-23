import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.SupportDualitySheaf
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

/-!
# Extensions of holonomic modules through their duals

Duality is an involution of the complexes with holonomic cohomology and places the dual of a
holonomic module in degree zero. So the extensions of a holonomic module `M` by a holonomic `Q`
vanish when those of the dual of `Q` by the dual of `M` do, and the dual of a module vanishes on
an open where the module does.

## Main results

* `LanglandsSatake.subsingleton_ext_one_of_dual`: the extensions of degree one.
* `LanglandsSatake.isZeroOn_dual`: the support of the dual.
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry ClassicalLanglands
  TopologicalSpace Abelian LanglandsStatement

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The dual of a holonomic module is one in degree zero. -/
theorem nonempty_single_homology_iso_duality
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M) :
    Nonempty ((DerivedCategory.singleFunctor _ 0).obj ((DerivedCategory.homologyFunctor _ 0).obj
        ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M)))) ≅
      (duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M))) := by
  let K := (duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M))
  have : K.IsGE 0 := (DerivedCategory.isGE_iff K 0).2 fun i hi =>
    isZero_homology_duality_single hM hi.ne
  have : K.IsLE 0 := (DerivedCategory.isLE_iff K 0).2 fun i hi =>
    isZero_homology_duality_single hM hi.ne'
  obtain ⟨T, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K 0
  let e' : (DerivedCategory.homologyFunctor _ 0).obj K ≅ T :=
    (DerivedCategory.homologyFunctor _ 0).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app T
  exact ⟨(DerivedCategory.singleFunctor _ 0).mapIso e' ≪≫ e.symm⟩

/-- **Extensions through duals.** The extensions of a holonomic `M` by a holonomic `Q` vanish when
those of the dual of `Q` by the dual of `M` do. -/
theorem subsingleton_ext_one_of_dual {M Q : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsHolonomicDModule M) (hQ : IsHolonomicDModule Q)
    (h : Subsingleton (Ext.{u}
      ((DerivedCategory.homologyFunctor _ 0).obj
        ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj Q))))
      ((DerivedCategory.homologyFunctor _ 0).obj
        ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M)))) 1)) :
    Subsingleton (Ext.{u} M Q 1) := by
  obtain ⟨eM⟩ := nonempty_single_homology_iso_duality hM
  obtain ⟨eQ⟩ := nonempty_single_homology_iso_duality hQ
  let A := (DerivedCategory.singleFunctor
    (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).obj M
  let B := (DerivedCategory.singleFunctor
    (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).obj Q
  obtain ⟨a⟩ := Pretriangulated.nonempty_iso_obj_shift (duality X)
    (exists_distinguished_duality_map X) B 1
  have hdual : Subsingleton
      (((duality X).obj (op B)) ⟶ ((duality X).obj (op A))⟦(1 : ℤ)⟧) := by
    have : Subsingleton ((DerivedCategory.singleFunctor _ 0).obj _ ⟶
        ((DerivedCategory.singleFunctor _ 0).obj _)⟦((1 : ℕ) : ℤ)⟧) :=
      (Ext.homEquiv (C := SheafOfModules.{u} (differentialOperatorSheaf X))).symm.subsingleton (β := Ext.{u}
        ((DerivedCategory.homologyFunctor _ 0).obj
          ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj Q))))
        ((DerivedCategory.homologyFunctor _ 0).obj
          ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M)))) 1)
    refine ⟨fun f g => ?_⟩
    rw [← cancel_epi eQ.hom, ← cancel_mono ((shiftFunctor _ (1 : ℤ)).map eM.inv)]
    exact this.elim _ _
  have hback : Subsingleton ((duality X).obj (op (B⟦(1 : ℤ)⟧)) ⟶ (duality X).obj (op A)) := by
    refine ⟨fun f g => ?_⟩
    rw [← cancel_epi a.inv]
    refine (shiftFunctor _ (1 : ℤ)).map_injective ?_
    exact (cancel_epi ((shiftEquiv _ (1 : ℤ)).counitIso.inv.app ((duality X).obj (op B)))).1
      (hdual.elim _ _)
  have hA : IsCoherentDModule M := (isHolonomicDModule_iff.1 hM).1
  have hB : IsIso ((biduality X).app (B⟦(1 : ℤ)⟧)) := by
    let e : B⟦(1 : ℤ)⟧ ≅ (DerivedCategory.singleFunctor
        (SheafOfModules.{u} (differentialOperatorSheaf X)) (-1)).obj Q :=
      ((DerivedCategory.singleFunctors _).shiftIso (1 : ℤ) (-1) 0 (by omega)).app Q
    exact (NatTrans.isIso_app_iff_of_iso _ e).2
      (isIso_biduality_app_single X (isHolonomicDModule_iff.1 hQ).1 (-1))
  refine @Equiv.subsingleton (Ext.{u} M Q 1) (A ⟶ B⟦((1 : ℕ) : ℤ)⟧) Ext.homEquiv ⟨fun f g => ?_⟩
  rw [← cancel_mono ((biduality X).app (B⟦(1 : ℤ)⟧))]
  refine ((biduality X).naturality f).trans (Eq.trans ?_ ((biduality X).naturality g).symm)
  exact congrArg (fun q => _ ≫ (duality X).map q.op) (hback.elim _ _)

/-- **The dual of a module vanishes where the module does.** -/
theorem isZeroOn_dual {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hhol : IsHolonomicDModule M) {W : X.left.Opens} (hM : IsZeroOn M W) :
    IsZeroOn ((DerivedCategory.homologyFunctor _ 0).obj
      ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M)))) W := by
  let R := differentialOperatorSheaf X
  let r := restrictModules W R
  let : HasDerivedCategory.{max (u + 1) u} (SheafOfModules.{u} (restrictSheafRing W R)) :=
    HasDerivedCategory.standard _
  have hr : IsZero (r.obj M) := by
    rw [IsZero.iff_id_eq_zero]
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ?_)
    ext s
    exact @Subsingleton.elim _ (hM ((openImage W).obj U.unop) (by rintro _ ⟨y, -, rfl⟩; exact y.2)) _ _
  have hA : supportOutside W R ((DerivedCategory.singleFunctor _ 0).obj M) :=
    ((DerivedCategory.singleFunctor _ 0).map_isZero hr).of_iso
      ((r.mapDerivedCategorySingleFunctor 0).app M)
  have hD := supportOutside_duality X W hA
  have hH : IsZero (r.obj ((DerivedCategory.homologyFunctor _ 0).obj
      ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M))))) :=
    ((DerivedCategory.homologyFunctor _ 0).map_isZero (hD.of_iso
      (((r.mapDerivedCategorySingleFunctor 0).app _).symm ≪≫
        r.mapDerivedCategory.mapIso (nonempty_single_homology_iso_duality hhol).some))).of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm
  intro V hV
  obtain ⟨V', rfl⟩ : ∃ V', (openImage W).obj V' = V :=
    ⟨(Opens.map W.inclusion').obj V,
      (TopologicalSpace.Opens.functor_map_eq_inf W V).trans (inf_eq_left.2 hV)⟩
  refine subsingleton_of_forall_eq 0 fun s => ?_
  exact congrArg (fun g => (SheafOfModules.Hom.val g).app (op V') s)
    (hH.eq_of_src (𝟙 _) 0)

end LanglandsSatake

end

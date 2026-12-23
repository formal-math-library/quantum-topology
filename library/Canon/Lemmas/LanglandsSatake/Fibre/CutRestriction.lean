import Canon.Lemmas.LanglandsSatake.Exact.CostalkSupport
import Canon.Lemmas.LanglandsSatake.Exact.DualityDegree
import Canon.Lemmas.LanglandsSatake.Exact.SupportPush
import Canon.Lemmas.LanglandsSatake.Fibre.CutVanishing
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

/-!
# Restriction of classes to a fibre through a short exact sequence

Let `0 ⟶ A ⟶ G ⟶ C ⟶ 0` be a short exact sequence of holonomic modules on `T`, as a localisation
at a fibre of `π : T ⟶ S` is: `C` vanishes off the fibre and `G` receives no classes from the
modules vanishing off it. If `A` is constant along `π` and `K` has constant direct image, the
connecting class carries the classes `Extⁿ(A, K)` bijectively to `Extⁿ⁺¹(C, K)`.

## Main results

* `LanglandsSatake.comesFrom_single`
* `LanglandsSatake.bijective_extClass_comp_of_constant_push`
-/

universe w w' u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry DerivedGeometry TopologicalSpace
  DerivedCategory Abelian ClassicalLanglands ClassicalLanglands.ProperComparison

noncomputable section

namespace LanglandsSatake

variable {k : Type u} [Field k]

/-- If a module receives no classes from those in `S`, in degree zero it receives nothing from
the bounded complexes with cohomology in `S`. -/
theorem hom_eq_zero_of_ext {M : Type*} [Category M] [Abelian M] [HasDerivedCategory.{w} M]
    [HasExt.{w'} M] (S : ObjectProperty M) [S.IsClosedUnderIsomorphisms] {G : M}
    (hE : ∀ C, S C → ∀ n, Subsingleton (Ext C G n)) (Z : DerivedCategory M) (a b : ℤ) [Z.IsGE a]
    [Z.IsLE b] (hZ : ∀ i, S ((homologyFunctor M i).obj Z)) (m : ℤ)
    (g : Z ⟶ ((singleFunctor M 0).obj G)⟦m⟧) : g = 0 := by
  let Q : ObjectProperty (DerivedCategory M) :=
    fun Z => ∀ (m : ℤ) (g : Z ⟶ ((singleFunctor M 0).obj G)⟦m⟧), g = 0
  have : Q.IsClosedUnderIsomorphisms :=
    ⟨fun e h m g => (cancel_epi e.hom).1 (by rw [h m (e.hom ≫ g), comp_zero])⟩
  refine prop_of_homology_mem_interval Q (fun Z hZ m g => hZ.eq_of_src g 0)
    (fun D hD h₁ h₃ m g => ?_) S (fun n _ _ Y hY m g => ?_) Z (a := a) (b := b)
    (fun i _ _ => hZ i) m g
  · obtain ⟨l, rfl⟩ := Triangle.yoneda_exact₂ D hD g (h₁ m _)
    rw [h₃ m l, comp_zero]
  · let e : (singleFunctor M n).obj Y ≅ ((singleFunctor M 0).obj Y)⟦-n⟧ :=
      (((singleFunctors M).shiftIso (-n) n 0 (by omega)).app Y).symm
    refine (cancel_epi e.inv).1 ((shiftFunctor _ n).map_injective ?_)
    rw [comp_zero, Functor.map_zero]
    have hsub : Subsingleton ((singleFunctor M 0).obj Y ⟶
        ((singleFunctor M 0).obj G)⟦m + n⟧) := by
      refine subsingleton_of_forall_eq 0 fun x => ?_
      by_cases h : m + n < 0
      · have : (((singleFunctor M 0).obj G)⟦m + n⟧).IsGE (-(m + n)) :=
          TStructure.t.isGE_shift _ 0 (m + n) _ (by omega)
        exact TStructure.t.zero x 0 (-(m + n)) (by omega)
      · obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = m + n := ⟨(m + n).toNat, by omega⟩
        clear h
        revert x
        rw [← hp]
        intro x
        exact Ext.homEquiv.symm.injective (@Subsingleton.elim _ (hE Y hY p) _ _)
    let d := (shiftFunctorCompIsoId (DerivedCategory M) (-n) n (by omega)).app
      ((singleFunctor M 0).obj Y)
    let s := (shiftFunctorAdd (DerivedCategory M) m n).app ((singleFunctor M 0).obj G)
    exact (cancel_epi d.inv).1 ((cancel_mono s.inv).1 (@Subsingleton.elim _ hsub _ _))

section Abstract

variable {M : Type*} [Category M] [Abelian M] [HasDerivedCategory.{w} M] [HasExt.{w'} M]
  (Q : ObjectProperty (DerivedCategory M)) [Q.IsTriangulated]
  {A : ShortComplex M} (hA : A.ShortExact) (h₁ : Q ((singleFunctor M 0).obj A.X₁))
  (h₂ : Q ((singleFunctor M 0).obj A.X₂)) (h₃ : Q ((singleFunctor M 0).obj A.X₃))

/-- A short exact sequence gives a triangle in a triangulated subcategory containing its terms. -/
theorem exists_singleTriangle :
    ∃ (δ : (⟨_, h₃⟩ : Q.FullSubcategory) ⟶ (⟨_, h₁⟩ : Q.FullSubcategory)⟦(1 : ℤ)⟧),
      Triangle.mk (ObjectProperty.homMk ((singleFunctor M 0).map A.f) :
          (⟨_, h₁⟩ : Q.FullSubcategory) ⟶ ⟨_, h₂⟩)
        (ObjectProperty.homMk ((singleFunctor M 0).map A.g) : _ ⟶ (⟨_, h₃⟩ : Q.FullSubcategory))
        δ ∈ distTriang _ ∧
      Q.ι.map δ = hA.extClass.hom ≫
        ((Q.ι.commShiftIso (1 : ℤ)).app (⟨_, h₁⟩ : Q.FullSubcategory)).inv := by
  rw [hA.extClass_hom]
  refine ⟨Q.ι.preimage (hA.singleδ ≫
    ((Q.ι.commShiftIso (1 : ℤ)).app (⟨_, h₁⟩ : Q.FullSubcategory)).inv), ?_, Q.ι.map_preimage _⟩
  rw [← Q.ι.map_distinguished_iff]
  refine isomorphic_distinguished _ hA.singleTriangle_distinguished _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · let X₁ : Q.FullSubcategory := ⟨_, h₁⟩
    change (Q.ι.map (Q.ι.preimage (hA.singleδ ≫ ((Q.ι.commShiftIso (1 : ℤ)).app X₁).inv :
        Q.ι.obj (⟨_, h₃⟩ : Q.FullSubcategory) ⟶ Q.ι.obj (X₁⟦(1 : ℤ)⟧))) ≫
      (Q.ι.commShiftIso (1 : ℤ)).hom.app X₁) ≫
        (shiftFunctor (DerivedCategory M) (1 : ℤ)).map (𝟙 _) = 𝟙 _ ≫ hA.singleδ
    rw [Q.ι.map_preimage, CategoryTheory.Functor.map_id]
    refine (Category.comp_id _).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (hA.singleδ ≫ ·) (Iso.inv_hom_id_app _ X₁)).trans ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A class of degree one whose map in the subcategory composes bijectively composes bijectively
with classes. -/
theorem bijective_comp_of_shift {B C K : M} (η : Ext B C 1) (hB : Q ((singleFunctor M 0).obj B))
    (hC : Q ((singleFunctor M 0).obj C)) (hK : Q ((singleFunctor M 0).obj K)) (n : ℕ)
    (δ : (⟨_, hB⟩ : Q.FullSubcategory) ⟶ (⟨_, hC⟩ : Q.FullSubcategory)⟦(1 : ℤ)⟧)
    (hδ : Q.ι.map δ = η.hom ≫
      ((Q.ι.commShiftIso (1 : ℤ)).app (⟨_, hC⟩ : Q.FullSubcategory)).inv)
    (hbij : Function.Bijective fun x : (⟨_, hC⟩ : Q.FullSubcategory) ⟶
        (⟨_, hK⟩ : Q.FullSubcategory)⟦(n : ℤ)⟧ => δ ≫ x⟦(1 : ℤ)⟧' ) :
    Function.Bijective fun x : Ext C K n => η.comp x (add_comm 1 n) := by
  let X₁ : Q.FullSubcategory := ⟨_, hC⟩
  let K₀ : Q.FullSubcategory := ⟨_, hK⟩
  let c : Q.ι.obj (K₀⟦(n : ℤ)⟧) ≅ ((singleFunctor M 0).obj K)⟦(n : ℤ)⟧ :=
    (Q.ι.commShiftIso (n : ℤ)).app K₀
  let e : (X₁ ⟶ K₀⟦(n : ℤ)⟧) ≃ Ext C K n :=
    (Q.fullyFaithfulι.homEquiv.trans ((Iso.refl _).homCongr c)).trans Ext.homEquiv.symm
  let a := (shiftFunctorAdd' (DerivedCategory M) (n : ℤ) 1 ((n + 1 : ℕ) : ℤ) (by omega)).app
    ((singleFunctor M 0).obj K)
  let e' : ((⟨_, hB⟩ : Q.FullSubcategory) ⟶ (K₀⟦(n : ℤ)⟧)⟦(1 : ℤ)⟧) ≃ Ext B K (n + 1) :=
    (Q.fullyFaithfulι.homEquiv.trans ((Iso.refl _).homCongr
      ((Q.ι.commShiftIso (1 : ℤ)).app (K₀⟦(n : ℤ)⟧) ≪≫
        (shiftFunctor _ (1 : ℤ)).mapIso c ≪≫ a.symm))).trans Ext.homEquiv.symm
  have he : (fun x : Ext C K n => η.comp x (add_comm 1 n)) =
      e' ∘ (fun x => δ ≫ x⟦(1 : ℤ)⟧' ) ∘ e.symm := funext fun x => by
    obtain ⟨y, rfl⟩ := e.surjective x
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    refine Ext.homEquiv.injective ?_
    simp only [e, e', Equiv.trans_apply, Equiv.apply_symm_apply]
    change (η.comp _ _).hom = _
    simp only [Ext.comp_hom, Functor.FullyFaithful.homEquiv_apply,
      Iso.homCongr_apply, Functor.map_comp, ShiftedHom.comp]
    rw [hδ]
    have hz : (Ext.homEquiv.symm ((Iso.refl (Q.ι.obj X₁)).inv ≫ Q.ι.map y ≫ c.hom)).hom =
        Q.ι.map y ≫ c.hom :=
      (Ext.homEquiv.apply_symm_apply _).trans (Category.id_comp _)
    rw [hz]
    have hnat : ∀ {Z : DerivedCategory M} (t : (Q.ι.obj (K₀⟦(n : ℤ)⟧))⟦(1 : ℤ)⟧ ⟶ Z),
        Q.ι.map (y⟦(1 : ℤ)⟧' ) ≫ (Q.ι.commShiftIso (1 : ℤ)).hom.app _ ≫ t =
          (Q.ι.commShiftIso (1 : ℤ)).hom.app X₁ ≫ (Q.ι.map y)⟦(1 : ℤ)⟧' ≫ t := fun t => by
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ t)
        ((Q.ι.commShiftIso (1 : ℤ)).hom.naturality y))).trans (Category.assoc _ _ _)
    simp only [Iso.refl_inv, Category.id_comp, Iso.trans_hom, Category.assoc, Iso.app_hom]
    erw [hnat]
    simp only [Iso.app_inv, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
    erw [Iso.inv_hom_id_app_assoc]
    simp [a]
  rw [he]
  exact e'.bijective.comp (hbij.comp e.symm.bijective)

end Abstract

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {T : SmoothVariety k}
  [HasExt.{w'} (SheafOfModules.{u} (differentialOperatorSheaf T.obj))]

include I in
omit [HasExt.{w'} (SheafOfModules.{u} (differentialOperatorSheaf T.obj))] in
/-- The cohomology of a holonomic complex vanishing on an open vanishes on it. -/
theorem isZeroOn_homology_of_vanishesOn {U : T.obj.left.Opens} {N : Hol.{w} T}
    (hN : I.operations.vanishesOn T U N) (i : ℤ) :
    IsZeroOn ((homologyFunctor _ i).obj N.obj) U := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf T.obj)))
  have h : supportOutside U (differentialOperatorSheaf T.obj) N.obj :=
    (isZero_shriekPullback_openInclusion_iff T U N.property).1
      ((holonomicComplexes _).ι.map_isZero hN)
  exact isZeroOn_of_isZero_restrictModules (((homologyFunctor _ i).map_isZero h).of_iso
    (((restrictModules U (differentialOperatorSheaf T.obj)).mapDerivedHomologyIso i).app _).symm)

include I in
/-- A module receiving no classes from the holonomic modules vanishing on `U` receives, in degree
zero, nothing from the holonomic complexes vanishing on `U`. -/
theorem comesFrom_single {U : T.obj.left.Opens}
    {G : SheafOfModules.{u} (differentialOperatorSheaf T.obj)} (hG : IsHolonomicDModule G)
    (hE : ∀ C, IsHolonomicDModule C → IsZeroOn C U → ∀ n, Subsingleton (Ext C G n)) :
    comesFrom I.operations U
      (⟨(singleFunctor _ 0).obj G, holonomicComplexes_single _ hG⟩ : Hol.{w} T) := by
  intro N hN f
  let S : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf T.obj)) :=
    fun C => IsHolonomicDModule C ∧ IsZeroOn C U
  have : S.IsClosedUnderIsomorphisms := ⟨fun e h =>
    ⟨IsHolonomicDModule.prop_of_iso e h.1, isZeroOn_of_isZero_restrictModules
      ((isZero_restrictModules_of_isZeroOn h.2).of_iso
        ((restrictModules U _).mapIso e.symm))⟩⟩
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hhol⟩ := N.property
  have hQ := hom_eq_zero_of_ext S (fun C hC => hE C hC.1 hC.2) N.obj a b
    (fun i => ⟨hhol i, isZeroOn_homology_of_vanishesOn I hN i⟩)
  refine (holonomicComplexes T.obj).ι.map_injective ?_
  rw [Functor.map_zero]
  exact (cancel_mono ((shiftFunctorZero _ ℤ).inv.app _)).1
    ((hQ 0 _).trans zero_comp.symm)

variable {T₀ S : SmoothVariety k} {U : T.obj.left.Opens}

include I in
/-- **The connecting class of a fibre.** -/
theorem bijective_extClass_comp_of_constant_push [(I.operations.pull (toPoint S)).Full]
    [(I.operations.pull (toPoint S)).Faithful] (i : T₀ ⟶ T) [IsClosedImmersion (toSchemeHom i)]
    (hi : toSchemeHom i ⁻¹ᵁ U = ⊥)
    (hcov : ∀ x : point ⟶ T, pointImage x ∉ U → ∃ x', x' ≫ i = x) (f' : T₀ ⟶ point)
    (π : T ⟶ S) (p : point ⟶ S)
    (h : IsPullback (toSchemeHom i) (toSchemeHom f') (toSchemeHom π) (toSchemeHom p)) (d : ℤ)
    (adj : I.operations.pull π ⋙ shiftFunctor (Hol.{w} T) d ⊣ I.operations.push π)
    (adj₀ : I.operations.pull f' ⋙ shiftFunctor (Hol.{w} T₀) d ⊣ I.operations.push f')
    {A : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf T.obj))} (hA : A.ShortExact)
    (h₁ : IsHolonomicDModule A.X₁) (h₂ : IsHolonomicDModule A.X₂) (h₃ : IsHolonomicDModule A.X₃)
    (hU : IsZeroOn A.X₃ U)
    (hE : ∀ C, IsHolonomicDModule C → IsZeroOn C U → ∀ n, Subsingleton (Ext C A.X₂ n))
    {A₀ : Hol.{w} S} (hA₀ : constantObjects I.operations S A₀)
    (eA : (⟨(singleFunctor _ 0).obj A.X₁, holonomicComplexes_single _ h₁⟩ : Hol.{w} T) ≅
      ((I.operations.pull π).obj A₀)⟦d⟧)
    {K : SheafOfModules.{u} (differentialOperatorSheaf T.obj)} (hK : IsHolonomicDModule K)
    (hKc : constantObjects I.operations S ((I.operations.push π).obj
      ⟨(singleFunctor _ 0).obj K, holonomicComplexes_single _ hK⟩))
    (n : ℕ) : Function.Bijective fun x : Ext A.X₁ K n =>
      hA.extClass.comp x (add_comm 1 n) := by
  let O := I.operations
  obtain ⟨δ, hD, hδ⟩ := exists_singleTriangle (holonomicComplexes T.obj) hA
    (holonomicComplexes_single _ h₁) (holonomicComplexes_single _ h₂)
    (holonomicComplexes_single _ h₃)
  refine bijective_comp_of_shift (holonomicComplexes T.obj) hA.extClass
    (holonomicComplexes_single _ h₃) (holonomicComplexes_single _ h₁)
    (holonomicComplexes_single _ hK) n δ hδ ?_
  let K₀ : Hol.{w} T := ⟨(singleFunctor _ 0).obj K, holonomicComplexes_single _ hK⟩
  have hC := (vanishesOn_single_iff I U
    (⟨_, holonomicComplexes_single _ h₃⟩ : Hol.{w} T) h₃.1.1 (Iso.refl _)).2 hU
  have hK' : constantObjects O S ((O.push π).obj (K₀⟦(n : ℤ)⟧)) := by
    obtain ⟨V, ⟨eV⟩⟩ := hKc
    exact ⟨V⟦(n : ℤ)⟧, ⟨((O.pull (toPoint S)).commShiftIso (n : ℤ)).app V ≪≫
      (shiftFunctor _ (n : ℤ)).mapIso eV ≪≫ (((O.push π).commShiftIso (n : ℤ)).app K₀).symm⟩⟩
  exact bijective_shift_precomp (K := K₀⟦(n : ℤ)⟧) _ hD hC (comesFrom_single I h₂ hE)
    fun a ha => bijective_precomp_of_constant_push i f' π p h d adj adj₀ hA₀ eA hK' (a := a) ha
      (isSupportPart_counit O i hi hcov (fun C hC' =>
        IsZero.of_full_of_faithful_of_isZero (holonomicComplexes T.obj).ι C
          (isZero_of_shriekPullback_at_points C.property fun x =>
            (holonomicComplexes (point (k := k)).obj).ι.map_isZero
              (X := (O.pull x).obj C) (hC' x))) _)

end LanglandsSatake

end

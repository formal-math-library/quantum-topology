import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedEquivalence
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LocalizationDeformation

/-!
# Semifree modules over an algebra in degree zero are complexes

For an algebra `A` in degree zero the homology in degree zero is `A`, so base change to it turns
semifree dg modules over `A` into complexes of `A`-modules, and the localisations of the two at
the quasi-isomorphisms are equivalent.

## Main definitions and results

* `FurtherTheory.DeRhamLine.zeroHomologyRingEquiv k A`: `A` is its own homology in degree zero;
* `FurtherTheory.DeRhamLine.plainComplex k A`: semifree modules to complexes of `A`-modules;
* `FurtherTheory.DeRhamLine.exists_isEquivalence_plainComplex`: the equivalence.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry CobordismGeneral.Localisation

namespace FurtherTheory.DeRhamLine

/-- Restriction of scalars respects quasi-isomorphisms of complexes. -/
theorem quasiIso_restrictScalars_map {B C : Type u} [Ring B] [Ring C] (f : B →+* C)
    {X Y : ChainComplex (ModuleCat.{u} C) ℤ} (φ : X ⟶ Y) [QuasiIso φ] :
    QuasiIso (((ModuleCat.restrictScalars.{u} f).mapHomologicalComplex
      (ComplexShape.down ℤ)).map φ) := by
  let G := ModuleCat.restrictScalars.{u} f
  have hexact : (∀ T : ShortComplex (ModuleCat.{u} C), T.Exact → (T.map G).Exact) ↔
      (Limits.PreservesFiniteLimits G ∧ Limits.PreservesFiniteColimits G) :=
    (Functor.exact_tfae _).out 1 3
  obtain ⟨_, _⟩ := hexact.1 fun T hT => by
    rw [ShortComplex.moduleCat_exact_iff] at hT ⊢
    exact hT
  infer_instance

/-- A localisation of the complexes over a ring localises those over an isomorphic ring. -/
theorem isLocalizationAt_restrictScalars {B C : Type u} [Ring B] [Ring C] (e : B ≃+* C)
    {D : SSet.{u + 1}} [Quasicategory D] {loc : nerve (ChainComplex (ModuleCat.{u} B) ℤ) ⟶ D}
    (h : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso (ModuleCat.{u} B)
      (ComplexShape.down ℤ))) loc) :
    IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso (ModuleCat.{u} C)
      (ComplexShape.down ℤ))) (nerveMap ((ModuleCat.restrictScalars.{u}
        e.toRingHom).mapHomologicalComplex (ComplexShape.down ℤ)) ≫ loc) := by
  let E := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).mapHomologicalComplex
    (ComplexShape.down ℤ)
  exact isLocalizationAt_nerveMap_comp_of_deformation h E.functor E.inverse
    (fun X Y f (hf : QuasiIso f) => quasiIso_restrictScalars_map e.toRingHom f)
    (fun X Y f (hf : QuasiIso f) => quasiIso_restrictScalars_map e.symm.toRingHom f)
    E.unit (fun X => inferInstanceAs (QuasiIso (E.unitIso.hom.app X)))
    E.counitInv fun X => inferInstanceAs (QuasiIso (E.counitIso.inv.app X))

/-- A map of complexes of modules that is bijective in every degree is a quasi-isomorphism. -/
theorem quasiIso_of_bijective {B : Type u} [Ring B] {X Y : ChainComplex (ModuleCat.{u} B) ℤ}
    (φ : X ⟶ Y) (h : ∀ n, Function.Bijective (φ.f n)) : QuasiIso φ := by
  have : ∀ n, IsIso (φ.f n) := fun n => (ConcreteCategory.isIso_iff_bijective _).2 (h n)
  have := HomologicalComplex.Hom.isIso_of_components φ
  infer_instance

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]

/-- The elements of an algebra in degree zero are cycles. -/
def toZeroCycles : A →+* CommDGAlgCat.zeroCycles (CommDGAlgCat.ofAlgebra k A) where
  toFun a := ⟨a, CommDGAlgCat.mem_degreeZeroDeg_zero a, rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- An algebra in degree zero maps to its homology in degree zero. -/
def toZeroHomologyRing : A →+* CommDGAlgCat.zeroHomology (CommDGAlgCat.ofAlgebra k A) :=
  (Ideal.Quotient.mk _).comp (toZeroCycles k A)

theorem bijective_toZeroHomologyRing : Function.Bijective (toZeroHomologyRing k A) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun x => ?_⟩
  · obtain ⟨c, -, hc⟩ := Ideal.Quotient.eq_zero_iff_mem.1 ha
    exact hc.symm
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨z.1, rfl⟩

/-- The homology in degree zero of an algebra in degree zero is the algebra. -/
def zeroHomologyRingEquiv : A ≃+* CommDGAlgCat.zeroHomology (CommDGAlgCat.ofAlgebra k A) :=
  RingEquiv.ofBijective (toZeroHomologyRing k A) (bijective_toZeroHomologyRing k A)

theorem deg_ofAlgebra_eq_bot : ∀ m < 0, (CommDGAlgCat.ofAlgebra k A).obj.deg m = ⊥ :=
  fun _ hm => (Submodule.eq_bot_iff _).2 fun _ hx =>
    CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm.ne hx

theorem homologyVanishes_ofAlgebra (i : ℤ) (hi : i ≠ 0) :
    (DGModule.self (CommDGAlgCat.ofAlgebra k A).obj).HomologyVanishes i :=
  fun x hx => ⟨0, zero_mem _, (map_zero (DGModule.self (CommDGAlgCat.ofAlgebra k A).obj).d).trans
    (CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k) (A := A) hi
      (show (show A from x) ∈ CommDGAlgCat.degreeZeroDeg k A i from hx.1)).symm⟩

/-- The projection to homology in degree zero is the identification of the algebra with it. -/
theorem toZeroHomologyHom_eq (a : A) :
    (toZeroHomologyHom (deg_ofAlgebra_eq_bot k A)).toAlgHom a = zeroHomologyRingEquiv k A a :=
  toZeroHomology_coe (deg_ofAlgebra_eq_bot k A) (toZeroCycles k A a)

/-- Complexes of modules over the homology in degree zero, as complexes over the algebra. -/
abbrev zeroHomologyToPlain :
    ChainComplex (ModuleCat.{u} (CommDGAlgCat.zeroHomology (CommDGAlgCat.ofAlgebra k A))) ℤ ⥤
      ChainComplex (ModuleCat.{u} A) ℤ :=
  (ModuleCat.restrictScalars.{u} (zeroHomologyRingEquiv k A).toRingHom).mapHomologicalComplex
    (ComplexShape.down ℤ)

/-- A localisation of complexes over the algebra localises those over its homology in degree
zero. -/
theorem isLocalizationAt_zeroHomologyToPlain {D : SSet.{u + 1}} [Quasicategory D]
    {loc : nerve (ChainComplex (ModuleCat.{u} A) ℤ) ⟶ D}
    (h : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso (ModuleCat.{u} A)
      (ComplexShape.down ℤ))) loc) :
    IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
      (ModuleCat.{u} (CommDGAlgCat.zeroHomology (CommDGAlgCat.ofAlgebra k A)))
        (ComplexShape.down ℤ))) (nerveMap (zeroHomologyToPlain k A) ≫ loc) :=
  isLocalizationAt_restrictScalars (zeroHomologyRingEquiv k A) h

/-- Semifree modules over an algebra in degree zero, as complexes of modules over it. -/
def plainComplex : SemifreeModuleCat (CommDGAlgCat.ofAlgebra k A).obj ⥤
    ChainComplex (ModuleCat.{u} A) ℤ :=
  zeroBaseChange (deg_ofAlgebra_eq_bot k A) ⋙ zeroHomologyToPlain k A

variable {k A}

/-- **Localised complexes over an algebra in degree zero are its localised semifree modules.** -/
theorem exists_isEquivalence_plainComplex {L D : SSet.{u + 1}} [Quasicategory L] [Quasicategory D]
    {i : nerve (SemifreeModuleCat (CommDGAlgCat.ofAlgebra k A).obj) ⟶ L}
    (hi : IsLocalizationAt (nerveEdges (SemifreeModuleCat.quasiIsomorphisms
      (CommDGAlgCat.ofAlgebra k A).obj)) i)
    {loc : nerve (ChainComplex (ModuleCat.{u} A) ℤ) ⟶ D}
    (hloc : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso (ModuleCat.{u} A)
      (ComplexShape.down ℤ))) loc) :
    ∃ Φ : D ⟶ L, InfinityCat.IsEquivalence Φ ∧
      NatEquiv (nerveMap (plainComplex k A) ≫ loc ≫ Φ) i := by
  obtain ⟨e, ⟨hQ, hQ', Φ, h₁, h₂⟩, hne⟩ := exists_isEquivalence_zeroBaseChange
    (deg_ofAlgebra_eq_bot k A) (homologyVanishes_ofAlgebra k A) hi
      (isLocalizationAt_zeroHomologyToPlain k A hloc)
  refine ⟨Φ, ⟨hQ', hQ, e, h₂.symm, h₁.symm⟩, ?_⟩
  have h := natEquiv_comp_right hne Φ
  have h' := natEquiv_comp_left i (natEquiv_of_areNaturallyEquivalent h₁)
  rw [Category.assoc] at h
  rw [Category.comp_id] at h'
  exact natEquiv_trans (natEquiv_symm h) (natEquiv_symm h')

end FurtherTheory.DeRhamLine

end

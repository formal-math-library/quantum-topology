/-
Complexes of free abelian groups with the same homology are homotopy equivalent.
-/
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Complexes of free abelian groups

If the cycles of a complex are projective and direct summands of its terms, then every family of
maps out of its homology comes from a map of complexes.  Over the integers this holds for free
groups of finite rank, so a complex of these that is bounded above is determined up to homotopy by
its homology.

* `FurtherTheory.FreeComplex.exists_homologyMap_eq`: maps with given maps of homology.
* `FurtherTheory.FreeComplex.nonempty_homotopyEquiv`: complexes of free abelian groups.
-/

open CategoryTheory Limits HomologicalComplex

namespace FurtherTheory.FreeComplex

/-- If the terms and the cycles of a complex are projective and the cycles are direct summands,
then every family of maps out of its homology comes from a map of complexes. -/
theorem exists_homologyMap_eq {C : Type*} [Category C] [Abelian C] {X Y : CochainComplex C ℤ}
    [∀ i, Projective (X.X i)] [∀ i, Projective (X.cycles i)]
    (r : ∀ i, X.X i ⟶ X.cycles i) (hr : ∀ i, X.iCycles i ≫ r i = 𝟙 _)
    (f : ∀ i, X.homology i ⟶ Y.homology i) : ∃ φ : X ⟶ Y, ∀ i, homologyMap φ i = f i := by
  choose g hg using fun i =>
    (⟨_, Projective.factorThru_comp (X.homologyπ i ≫ f i) (Y.homologyπ i)⟩ :
      ∃ g : X.cycles i ⟶ Y.cycles i, g ≫ Y.homologyπ i = X.homologyπ i ≫ f i)
  -- the differential followed by a map of cycles lifts to the terms
  have ht : ∀ i, ∃ t : X.X i ⟶ Y.X i,
      t ≫ Y.toCycles i (i + 1) = X.toCycles i (i + 1) ≫ g (i + 1) := fun i => by
    have hex := ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk _ _ (Y.toCycles_comp_homologyπ i (i + 1)))
      (Y.homologyIsCokernel i (i + 1) (by simp))
    exact ⟨hex.liftFromProjective (X.toCycles i (i + 1) ≫ g (i + 1)) (by simp [hg]),
      hex.liftFromProjective_comp _ _⟩
  choose t ht using ht
  let φ i : X.X i ⟶ Y.X i := t i + r i ≫ (g i ≫ Y.iCycles i - X.iCycles i ≫ t i)
  have hφ : ∀ i, X.iCycles i ≫ φ i = g i ≫ Y.iCycles i := fun i => by
    rw [Preadditive.comp_add, ← Category.assoc, hr, Category.id_comp]
    abel
  have hz : ∀ (Z : CochainComplex C ℤ) (i : ℤ), Z.iCycles i ≫ Z.toCycles i (i + 1) = 0 :=
    fun Z i => by simp [← cancel_mono (Z.iCycles (i + 1))]
  have hd : ∀ i, φ i ≫ Y.toCycles i (i + 1) = X.toCycles i (i + 1) ≫ g (i + 1) := fun i => by
    simp [φ, ht, hz, reassoc_of% hz X i]
  let Φ : X ⟶ Y :=
    { f := φ
      comm' := by
        rintro i _ rfl
        rw [← Y.toCycles_i, ← X.toCycles_i, ← Category.assoc, hd, Category.assoc, Category.assoc,
          hφ] }
  refine ⟨Φ, fun i => ?_⟩
  have hc : cyclesMap Φ i = g i := by
    rw [← cancel_mono (Y.iCycles i), cyclesMap_i]
    exact hφ i
  rw [← cancel_epi (X.homologyπ i), homologyπ_naturality, hc, hg]

/-- A free abelian group is projective. -/
theorem projective_of_free (G : AddCommGrpCat.{0}) [Module.Free ℤ G] : Projective G where
  factors {E Z} f e _ := by
    obtain ⟨h, hh⟩ := Module.projective_lifting_property e.hom.toIntLinearMap f.hom.toIntLinearMap
      ((AddCommGrpCat.epi_iff_surjective e).1 inferInstance)
    exact ⟨AddCommGrpCat.ofHom h.toAddMonoidHom, by
      ext x
      exact LinearMap.congr_fun hh x⟩

/-- A group that embeds into a free abelian group of finite rank is one. -/
theorem free_of_injective {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Module.Free ℤ H]
    [Module.Finite ℤ H] (f : G →+ H) (hf : Function.Injective f) :
    Module.Free ℤ G ∧ Module.Finite ℤ G := by
  have : Module.Finite ℤ G := Module.Finite.of_injective f.toIntLinearMap hf
  have : Module.IsTorsionFree ℤ G := hf.moduleIsTorsionFree _ fun n x => map_zsmul f n x
  exact ⟨inferInstance, inferInstance⟩

/-- A complex of projective objects that is bounded above is K-projective. -/
theorem isKProjective_of_bddAbove {C : Type*} [Category C] [Abelian C] {X : CochainComplex C ℤ}
    [∀ i, Projective (X.X i)] (h : BddAbove {i | ¬ IsZero (X.X i)}) : X.IsKProjective := by
  obtain ⟨a, ha⟩ := h
  have : X.IsStrictlyLE a := (CochainComplex.isStrictlyLE_iff X a).2 fun i hi =>
    not_not.1 fun h => hi.not_ge (ha h)
  exact CochainComplex.isKProjective_of_projective X a

/-- **Complexes of free abelian groups.**  Two complexes of free abelian groups of finite rank that
are bounded above and have isomorphic homology are homotopy equivalent. -/
theorem nonempty_homotopyEquiv {X Y : CochainComplex AddCommGrpCat.{0} ℤ}
    (hX : ∀ i, Module.Free ℤ (X.X i) ∧ Module.Finite ℤ (X.X i))
    (hY : ∀ i, Module.Free ℤ (Y.X i)) (hX' : BddAbove {i | ¬ IsZero (X.X i)})
    (hY' : BddAbove {i | ¬ IsZero (Y.X i)})
    (h : ∀ i, Nonempty (X.homology i ≅ Y.homology i)) : Nonempty (HomotopyEquiv X Y) := by
  have := fun i => (hX i).1
  have := fun i => (hX i).2
  have := fun i => projective_of_free (X.X i)
  have := fun i => projective_of_free (Y.X i)
  have : ∀ i, Projective (X.cycles i) := fun i => by
    have := (free_of_injective (X.iCycles i).hom
      ((AddCommGrpCat.mono_iff_injective _).1 inferInstance)).1
    exact projective_of_free _
  have hr : ∀ i, ∃ r : X.X i ⟶ X.cycles i, X.iCycles i ≫ r = 𝟙 _ := fun i => by
    let d := (X.d i (i + 1)).hom.toIntLinearMap
    have := (hX (i + 1)).1
    have := (hX (i + 1)).2
    have := (free_of_injective (LinearMap.range d).subtype.toAddMonoidHom
      Subtype.val_injective).1
    obtain ⟨s, hs⟩ := Module.projective_lifting_property d.rangeRestrict LinearMap.id
      d.surjective_rangeRestrict
    let p : X.X i ⟶ X.X i := AddCommGrpCat.ofHom (s.comp d.rangeRestrict).toAddMonoidHom
    have hp : p ≫ X.d i (i + 1) = X.d i (i + 1) := by
      ext x
      exact congrArg Subtype.val (LinearMap.congr_fun hs (d.rangeRestrict x))
    have hp' : X.iCycles i ≫ p = 0 := by
      ext x
      have hx : d.rangeRestrict (X.iCycles i x) = 0 :=
        Subtype.ext (ConcreteCategory.congr_hom (X.iCycles_d i (i + 1)) x)
      exact (congrArg s hx).trans (map_zero s)
    refine ⟨X.liftCycles (𝟙 _ - p) (i + 1) (by simp) (by simp [hp]), ?_⟩
    rw [← cancel_mono (X.iCycles i), Category.assoc, liftCycles_i, Preadditive.comp_sub, hp']
    simp
  choose r hr using hr
  obtain ⟨φ, hφ⟩ := exists_homologyMap_eq r hr fun i => (h i).some.hom
  have := isKProjective_of_bddAbove hX'
  have := isKProjective_of_bddAbove hY'
  have : QuasiIso φ := ⟨fun i => by
    rw [quasiIsoAt_iff_isIso_homologyMap, hφ]
    infer_instance⟩
  obtain ⟨e, -⟩ := (CochainComplex.IsKProjective.quasiIso_iff φ).1 this
  exact ⟨e⟩

end FurtherTheory.FreeComplex

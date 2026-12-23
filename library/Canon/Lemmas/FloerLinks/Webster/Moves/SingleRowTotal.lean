/-
The totalisation of a functor placed in one degree.
-/
import Canon.Lemmas.Algebra.Homology.RowBicomplex
import Canon.Lemmas.FloerLinks.Webster.TotalAdjunction
import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# The totalisation of a functor placed in one degree

A functor `S` with values placed in degree `-q` totalises to `S` applied termwise to the shifted
complex `X⟦q⟧`, up to the sign `(-1)^(n q)` in degree `n`.

## Main definitions

* `FloerLinks.Webster.singleTotalIso`: the natural isomorphism.
-/

open CategoryTheory Limits ComplexShape HomologicalComplex₂

noncomputable section

namespace FloerLinks.Webster

universe v u v' u'

variable {A : Type u'} [Category.{v'} A] [Preadditive A] {B : Type u} [Category.{v} B]
  [Preadditive B] [HasZeroObject B] (S : A ⥤ B) [S.Additive] (q : ℤ)

/-- The functor `S` placed in degree `-q`. -/
abbrev placedAt : A ⥤ CochainComplex B ℤ := S ⋙ HomologicalComplex.single B (up ℤ) (-q)

section Hom

variable {S q} {Φ : A ⥤ CochainComplex B ℤ} (c : ∀ M, S.obj M ⟶ (Φ.obj M).X (-q))
  (hc : ∀ M j, -q + 1 = j → c M ≫ (Φ.obj M).d (-q) j = 0)
  (hn : ∀ (M N : A) (g : M ⟶ N), S.map g ≫ c N = c M ≫ (Φ.map g).f (-q))

set_option backward.isDefEq.respectTransparency false in
include hn in
/-- Natural maps to the cycles of degree `-q` give a map out of the functor placed there. -/
def placedHom : placedAt S q ⟶ Φ where
  app M := HomologicalComplex.mkHomFromSingle (c M) (hc M)
  naturality M N g := HomologicalComplex.from_single_hom_ext (by
    simp only [Functor.comp_map, HomologicalComplex.comp_f,
      HomologicalComplex.single_map_f_self, HomologicalComplex.mkHomFromSingle_f,
      Category.assoc, Iso.inv_hom_id_assoc, hn])

omit [Preadditive A] [S.Additive] in
/-- The map in degree `-q`. -/
theorem placedHom_app_f (M : A) : ((placedHom c hc hn).app M).f (-q) =
    (HomologicalComplex.singleObjXSelf (up ℤ) (-q) (S.obj M)).hom ≫ c M :=
  HomologicalComplex.mkHomFromSingle_f _ (hc M)

end Hom

variable [HasTotals (placedAt S q)]

/-- The projection of a summand of the totalisation to the shifted row. -/
def placedDesc (X : CochainComplex A ℤ) (p r n : ℤ) (h : p + r = n) :
    ((HomologicalComplex.single B (up ℤ) (-q)).obj (S.obj (X.X p))).X r ⟶ S.obj (X.X (n + q)) :=
  if hr : r = -q then
    (n * q).negOnePow • ((HomologicalComplex.singleObjXIsoOfEq (up ℤ) (-q) (S.obj (X.X p)) r
      hr).hom ≫ S.map (X.XIsoOfEq (show p = n + q by omega)).hom)
  else 0

omit [S.Additive] [HasTotals (placedAt S q)] in
/-- The projection at the row of `S`. -/
theorem placedDesc_self (X : CochainComplex A ℤ) (p n : ℤ) (h : p + -q = n) :
    placedDesc S q X p (-q) n h = (n * q).negOnePow •
      ((HomologicalComplex.singleObjXSelf (up ℤ) (-q) (S.obj (X.X p))).hom ≫
        S.map (X.XIsoOfEq (show p = n + q by omega)).hom) := by
  rw [placedDesc, dif_pos rfl]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The totalisation in degree `n` is the row in degree `n + q`. -/
def singleTotalIsoX (X : CochainComplex A ℤ) (n : ℤ) :
    (total (((placedAt S q).mapHomologicalComplex (up ℤ)).obj X) (up ℤ)).X n ≅
      S.obj (X.X (n + q)) where
  hom := totalDesc _ fun p r h => placedDesc S q X p r n h
  inv := (n * q).negOnePow •
    ((HomologicalComplex.singleObjXSelf (up ℤ) (-q) (S.obj (X.X (n + q)))).inv ≫
      ιTotal (((placedAt S q).mapHomologicalComplex (up ℤ)).obj X) (up ℤ) (n + q) (-q) n
        (show n + q + -q = n by omega))
  hom_inv_id := by
    refine total.hom_ext _ fun p r h => ?_
    change p + r = n at h
    by_cases hr : r = -q
    · subst hr
      obtain rfl : p = n + q := by omega
      rw [ι_totalDesc_assoc, Category.comp_id, placedDesc_self]
      simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, S.map_id, Category.comp_id]
      rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul]
      exact Iso.hom_inv_id_assoc _ _
    · exact (HomologicalComplex.isZero_single_obj_X (up ℤ) (-q) (S.obj (X.X p)) r hr).eq_of_src _ _
  inv_hom_id := by
    rw [Linear.units_smul_comp]
    erw [Category.assoc, ι_totalDesc, placedDesc_self]
    simp [Linear.comp_units_smul, smul_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The total complex of the values placed in degree `-q` is the complex of the values, shifted by
`q`. -/
def singleTotalIsoObj (X : CochainComplex A ℤ) :
    total (((placedAt S q).mapHomologicalComplex (up ℤ)).obj X) (up ℤ) ≅
      (CategoryTheory.shiftFunctor (CochainComplex A ℤ) q ⋙ S.mapHomologicalComplex (up ℤ)).obj X :=
  HomologicalComplex.Hom.isoOfComponents (singleTotalIsoX S q X) fun n m hnm => by
    change n + 1 = m at hnm
    refine total.hom_ext _ fun p r h => ?_
    change p + r = n at h
    by_cases hr : r = -q
    · subst hr
      obtain rfl : p = n + q := by omega
      simp only [singleTotalIsoX, total_d, Preadditive.add_comp, Preadditive.comp_add,
        ι_D₁_assoc, ι_D₂_assoc, ι_totalDesc_assoc]
      rw [d₁_eq _ _ (show (up ℤ).Rel (n + q) (m + q) from by
          show n + q + 1 = m + q; omega) (-q) m (show m + q + -q = m by omega),
        d₂_eq' _ _ (n + q) (show (up ℤ).Rel (-q) (-q + 1) from rfl)]
      subst hnm
      simp [placedDesc_self, HomologicalComplex.single_map_f_self,
        Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Functor.map_units_smul,
        ← Int.negOnePow_add, add_mul,
        show ((((placedAt S q).mapHomologicalComplex (up ℤ)).obj X).X (n + q)).d (-q) (-q + 1) =
          0 from rfl]
      rw [add_comm q]
    · exact (HomologicalComplex.isZero_single_obj_X (up ℤ) (-q) (S.obj (X.X p)) r
        hr).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphisms of the total complexes are natural. -/
theorem singleTotalIsoObj_naturality {X Y : CochainComplex A ℤ} (f : X ⟶ Y) :
    total.map (((placedAt S q).mapHomologicalComplex (up ℤ)).map f) (up ℤ) ≫
        (singleTotalIsoObj S q Y).hom =
      (singleTotalIsoObj S q X).hom ≫ (CategoryTheory.shiftFunctor (CochainComplex A ℤ) q ⋙
        S.mapHomologicalComplex (up ℤ)).map f := by
  ext n : 1
  refine total.hom_ext _ fun p r h => ?_
  change p + r = n at h
  by_cases hr : r = -q
  · subst hr
    obtain rfl : p = n + q := by omega
    simp [singleTotalIsoObj, singleTotalIsoX, placedDesc_self,
      HomologicalComplex.single_map_f_self, Linear.units_smul_comp, Linear.comp_units_smul]
  · exact (HomologicalComplex.isZero_single_obj_X (up ℤ) (-q) (S.obj (X.X p)) r
      hr).eq_of_src _ _

/-- The totalisation of a functor placed in degree `-q` is the functor applied to the complex
shifted by `q`. -/
def singleTotalIso : finTot (placedAt S q) ≅
    CategoryTheory.shiftFunctor (CochainComplex A ℤ) q ⋙ S.mapHomologicalComplex (up ℤ) :=
  NatIso.ofComponents (singleTotalIsoObj S q) (singleTotalIsoObj_naturality S q)

end FloerLinks.Webster

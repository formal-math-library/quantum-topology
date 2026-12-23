import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Elements of the cohomology of complexes of functors

Let `L` be a complex of functors with values in abelian groups. The elements of the value of the
cohomology functor `L.homology n` at an object `E` are the classes of cocycles in `(L.X n).obj E`
modulo coboundaries.

## Main definitions

* `functorClass`: the cohomology class of a cocycle.
-/

universe w

open CategoryTheory

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {D : Type*} [Category* D] (L : CochainComplex (D ⥤ AddCommGrpCat.{w}) ℤ) (n : ℤ) (E : D)

/-- Every cocycle comes from exactly one element of the functor of cycles. -/
theorem existsUnique_iCycles_eq {z : (L.X n).obj E} (hz : (L.d n (n + 1)).app E z = 0) :
    ∃! c, (L.iCycles n).app E c = z := by
  have h₁ : (ShortComplex.mk _ _ (L.iCycles_d n (n + 1))).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (L.cyclesIsKernel n (n + 1) (by simp))
  obtain ⟨c, hc⟩ := (ShortComplex.ab_exact_iff _).1 (h₁.map ((evaluation _ _).obj E)) z hz
  exact ⟨c, hc, fun c' hc' ↦ (AddCommGrpCat.mono_iff_injective ((L.iCycles n).app E)).1
    inferInstance (hc'.trans hc.symm)⟩

/-- The cohomology class of a cocycle. -/
def functorClass : ((L.d n (n + 1)).app E).hom.ker →+ (L.homology n).obj E :=
  ((L.homologyπ n).app E).hom.comp <| .mk' (fun z ↦ (existsUnique_iCycles_eq L n E z.2).choose)
    fun z z' ↦ (existsUnique_iCycles_eq L n E (z + z').2).unique
      (existsUnique_iCycles_eq L n E (z + z').2).choose_spec.1 (by
        rw [map_add, (existsUnique_iCycles_eq L n E z.2).choose_spec.1,
          (existsUnique_iCycles_eq L n E z'.2).choose_spec.1]
        rfl)

variable {L n E}

/-- The class of a cocycle is the class of the corresponding element of the functor of cycles. -/
theorem functorClass_eq {z : ((L.d n (n + 1)).app E).hom.ker} {c : (L.cycles n).obj E}
    (hc : (L.iCycles n).app E c = z.1) : functorClass L n E z = (L.homologyπ n).app E c :=
  congrArg ((L.homologyπ n).app E) ((existsUnique_iCycles_eq L n E z.2).unique
    (existsUnique_iCycles_eq L n E z.2).choose_spec.1 hc)

/-- Every cohomology class is the class of a cocycle. -/
theorem surjective_functorClass : Function.Surjective (functorClass L n E) := fun c ↦ by
  obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective ((L.homologyπ n).app E)).1 inferInstance c
  exact ⟨⟨(L.iCycles n).app E z,
    ConcreteCategory.congr_hom (NatTrans.congr_app (L.iCycles_d n (n + 1)) E) z⟩,
      functorClass_eq rfl⟩

/-- The class of a cocycle is zero if and only if it is a coboundary. -/
theorem functorClass_eq_zero_iff {z : ((L.d n (n + 1)).app E).hom.ker} {m : ℤ} (hm : m + 1 = n) :
    functorClass L n E z = 0 ↔ ∃ w, (L.d m n).app E w = z.1 := by
  obtain ⟨c, hc, -⟩ := existsUnique_iCycles_eq L n E z.2
  have h₁ : (ShortComplex.mk _ _ (L.toCycles_comp_homologyπ m n)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (L.homologyIsCokernel m n (by simp [← hm]))
  have h₂ (w : (L.X m).obj E) : (L.iCycles n).app E ((L.toCycles m n).app E w) =
      (L.d m n).app E w :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (L.toCycles_i m n) E) w
  have h₃ : Function.Injective ((L.iCycles n).app E) :=
    (AddCommGrpCat.mono_iff_injective _).1 inferInstance
  rw [functorClass_eq hc, ← hc]
  exact ((ShortComplex.ab_exact_iff_function_exact _).1 (h₁.map ((evaluation _ _).obj E)) c).trans
    (exists_congr fun w ↦ h₃.eq_iff.symm.trans (Eq.congr_left (h₂ w)))

/-- Classes of cocycles are natural in the complex. -/
theorem homologyMap_functorClass {L' : CochainComplex (D ⥤ AddCommGrpCat.{w}) ℤ} (φ : L ⟶ L')
    {z : ((L.d n (n + 1)).app E).hom.ker} {z' : ((L'.d n (n + 1)).app E).hom.ker}
    (h : (φ.f n).app E z.1 = z'.1) :
    (HomologicalComplex.homologyMap φ n).app E (functorClass L n E z) = functorClass L' n E z' := by
  obtain ⟨c, hc, -⟩ := existsUnique_iCycles_eq L n E z.2
  rw [functorClass_eq hc, functorClass_eq (c := (HomologicalComplex.cyclesMap φ n).app E c)]
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (HomologicalComplex.homologyπ_naturality φ n) E) c
  · rw [← h, ← hc]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (HomologicalComplex.cyclesMap_i φ n) E) c

/-- Classes of cocycles are natural in the object. -/
theorem map_functorClass {E' : D} (f : E ⟶ E') {z : ((L.d n (n + 1)).app E).hom.ker}
    {z' : ((L.d n (n + 1)).app E').hom.ker} (h : (L.X n).map f z.1 = z'.1) :
    (L.homology n).map f (functorClass L n E z) = functorClass L n E' z' := by
  obtain ⟨c, hc, -⟩ := existsUnique_iCycles_eq L n E z.2
  rw [functorClass_eq hc, functorClass_eq (c := (L.cycles n).map f c)]
  · exact (NatTrans.naturality_apply (L.homologyπ n) f c).symm
  · rw [← h, ← hc]
    exact NatTrans.naturality_apply (L.iCycles n) f c

end ComparisonTheorems.GeometricCanonicalBasis

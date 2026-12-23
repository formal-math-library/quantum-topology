import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Truncations of bounded below complexes

Facts on the canonical t-structure of the bounded below derived category of an abelian category: the
degrees of a complex are those of its cohomology, truncation keeps the cohomology in low degrees,
and a complex with cohomology in one degree comes from one object.
-/

open CategoryTheory Limits DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- If the truncation of `K` to the degrees less than `n` maps to `K` by zero, then `K` lies in
degrees at least `n`. -/
theorem isGE_of_truncLTι_eq_zero {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (t : Triangulated.TStructure D) {n : ℤ} {K : D} (h : (t.truncLTι n).app K = 0) :
    t.IsGE K n :=
  (t.isGE_iff_isZero_truncLT_obj n K).2 ((IsZero.iff_id_eq_zero _).2
    (t.to_truncLT_obj_ext (by rw [h, comp_zero, comp_zero])))

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] (K : Plus C)

/-- A bounded below complex lies in degrees at most `n` if and only if its cohomology does. -/
theorem plus_isLE_iff (n : ℤ) :
    K.IsLE n ↔ ∀ i, n < i → IsZero ((Plus.homologyFunctor C i).obj K) := by
  rw [← Plus.isLE_ι_obj_iff, DerivedCategory.isLE_iff]
  rfl

/-- A bounded below complex lies in degrees at least `n` if and only if its cohomology does. -/
theorem plus_isGE_iff (n : ℤ) :
    K.IsGE n ↔ ∀ i, i < n → IsZero ((Plus.homologyFunctor C i).obj K) := by
  rw [← Plus.isGE_ι_obj_iff, DerivedCategory.isGE_iff]
  rfl

open Plus.TStructure in
/-- Truncation does not change the cohomology in low degrees. -/
theorem isIso_homologyMap_truncLTι {n i : ℤ} (h : i < n) :
    IsIso ((Plus.homologyFunctor C i).map ((t.truncLTι n).app K)) := by
  have hT := t.triangleLTGE_distinguished n K
  have hz (j : ℤ) (hj : j < n) : IsZero (((Plus.homologyFunctor C 0).shift j).obj
      ((t.truncGE n).obj K)) := (plus_isGE_iff _ n).1 inferInstance j hj
  let F := Plus.homologyFunctor C 0
  have h₁ : Epi ((F.shift i).map ((t.truncLTι n).app K)) :=
    (F.homologySequence_epi_shift_map_mor₁_iff _ hT i).2 ((hz i h).eq_of_tgt _ _)
  have h₂ : Mono ((F.shift i).map ((t.truncLTι n).app K)) :=
    (F.homologySequence_mono_shift_map_mor₁_iff _ hT (i - 1) i (by lia)).2
      ((hz (i - 1) (by lia)).eq_of_src _ _)
  exact isIso_of_mono_of_epi ((F.shift i).map ((t.truncLTι n).app K))

/-- A bounded below complex with cohomology in one degree comes from one object. -/
theorem exists_iso_plusSingleFunctor_obj (n : ℤ) [K.IsGE n] [K.IsLE n] :
    ∃ A, Nonempty (K ≅ (Plus.singleFunctor C n).obj A) := by
  obtain ⟨A, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE (Plus.ι.obj K) n
  exact ⟨A, ⟨Plus.ι.preimageIso (e ≪≫ ((Plus.singleFunctorιIso C n).app A).symm)⟩⟩

end ComparisonTheorems.GeometricCanonicalBasis

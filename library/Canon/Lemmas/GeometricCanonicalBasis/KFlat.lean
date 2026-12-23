import Canon.Algebra.Homology.DerivedCategory.Perfect
import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.Homology.MapBifunctorCone
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Tensor products with K-flat complexes

Let `C` be a braided abelian category with countable coproducts. The tensor product with a K-flat
complex preserves quasi-isomorphisms. So the class of a tensor product of K-flat complexes in the
derived category depends only on the classes of the factors.

## Main results

* `tensorComplexBraiding`: the symmetry of the tensor product of complexes.
* `nonempty_tensorObj_iso`: invariance of the tensor product with K-flat complexes under
  isomorphisms in the derived category.
* `isKFlat_tensorUnit`, `isKFlat_shift`, `isKFlat_biprod`: examples of K-flat complexes.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory HomologicalComplex

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]

section

variable (C) in
/-- The complex with the unit object in degree zero is K-flat. -/
theorem isKFlat_tensorUnit :
    CochainComplex.IsKFlat (HomologicalComplex.tensorUnit C (ComplexShape.up ℤ)) := by
  intro L _ hL n
  exact (hL n).of_iso (HomologicalComplex.leftUnitor L).symm

end

variable [HasCountableCoproducts C] {K K' L L' : CochainComplex C ℤ}

/-- Shifts of K-flat complexes are K-flat. -/
theorem isKFlat_shift (hK : K.IsKFlat) (n : ℤ) : CochainComplex.IsKFlat (K⟦n⟧) := by
  intro L _ hL i
  refine ExactAt.of_iso ?_ (CochainComplex.mapBifunctorShift₁Iso K L (curriedTensor C) n).symm
  have h := hK L hL (n + i)
  rw [exactAt_iff_isZero_homology] at h ⊢
  exact h.of_iso ((CochainComplex.ShiftSequence.shiftIso C n i (n + i) rfl).app _)

/-- The tensor product of morphisms of complexes is additive in the first factor. -/
theorem tensorHom_add_id (f g : K ⟶ K') :
    tensorHom (f + g) (𝟙 L) = tensorHom f (𝟙 L) + tensorHom g (𝟙 L) := by
  refine HomologicalComplex.hom_ext _ _ fun n => mapBifunctor.hom_ext fun p q h => ?_
  rw [HomologicalComplex.add_f_apply, Preadditive.comp_add]
  simp

instance (L : CochainComplex C ℤ) :
    ((curriedTensor C).map₂CochainComplex.flip.obj L).Additive where
  map_add := tensorHom_add_id _ _

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

/-- The tensor product of complexes commutes with direct sums in the first factor. -/
def tensorObjBiprodIso (K K' L : CochainComplex C ℤ) :
    tensorObj (K ⊞ K') L ≅ tensorObj K L ⊞ tensorObj K' L :=
  ((curriedTensor C).map₂CochainComplex.flip.obj L).mapBiprod K K'

/-- A direct sum of two K-flat complexes is K-flat. -/
theorem isKFlat_biprod (hK : K.IsKFlat) (hL : L.IsKFlat) : CochainComplex.IsKFlat (K ⊞ L) := by
  intro M _ hM n
  refine ExactAt.of_iso ?_ (tensorObjBiprodIso K L M).symm
  have h₁ := hK M hM n
  have h₂ := hL M hM n
  rw [exactAt_iff_isZero_homology] at h₁ h₂ ⊢
  exact ((biprod_isZero_iff _ _).2 ⟨h₁, h₂⟩).of_iso
    ((homologyFunctor C (ComplexShape.up ℤ) n).mapBiprod _ _)

variable [BraidedCategory C]

/-- The symmetry, with Koszul signs, of the tensor product of cochain complexes. -/
def tensorComplexBraiding (K L : CochainComplex C ℤ) :
    tensorObj K L ≅ tensorObj L K :=
  HomologicalComplex₂.total.mapIso
      (Hom.isoOfComponents
        (fun p ↦ Hom.isoOfComponents (fun q ↦ β_ (K.X p) (L.X q))
          fun q q' _ ↦ (BraidedCategory.braiding_naturality_right (K.X p) (L.d q q')).symm)
        fun p p' _ ↦ by
          ext q : 1
          exact (BraidedCategory.braiding_naturality_left (K.d p p') (L.X q)).symm :
        (((curriedTensor C).mapBifunctorHomologicalComplex _ _).obj K).obj L ≅
          (((curriedTensor C).flip.mapBifunctorHomologicalComplex
            (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L)
      (ComplexShape.up ℤ) ≪≫
    mapBifunctorFlipIso L K (curriedTensor C) (ComplexShape.up ℤ)

/-- Tensor product with a K-flat complex preserves quasi-isomorphisms. -/
theorem quasiIso_tensorHom_id (hL : L.IsKFlat) (g : K ⟶ K') [QuasiIso g] :
    QuasiIso (tensorHom g (𝟙 L)) := by
  rw [CochainComplex.quasiIso_iff_acyclic_mappingCone]
  have hg := (CochainComplex.quasiIso_iff_acyclic_mappingCone g).1 inferInstance
  exact fun n => ((hL _ hg n).of_iso (tensorComplexBraiding _ _)).of_iso
    (CochainComplex.mapBifunctorConeIso _ L g).symm

variable [HasDerivedCategory.{w} C]

/-- Complexes that are isomorphic in the derived category stay so after a tensor product with a
K-flat complex. -/
theorem nonempty_tensorObj_iso (hL : L.IsKFlat)
    (e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj K') :
    Nonempty (DerivedCategory.Q.obj (tensorObj K L) ≅ DerivedCategory.Q.obj (tensorObj K' L)) := by
  obtain ⟨X, s, hs, g, hg⟩ := DerivedCategory.right_fac e.hom
  have hg' : IsIso (DerivedCategory.Q.map g) := by
    rw [← (IsIso.eq_inv_comp _).1 hg]
    infer_instance
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso] at hs hg'
  have := quasiIso_tensorHom_id hL s
  have := quasiIso_tensorHom_id hL g
  exact ⟨(asIso (DerivedCategory.Q.map (tensorHom s (𝟙 L)))).symm ≪≫
    asIso (DerivedCategory.Q.map (tensorHom g (𝟙 L)))⟩

/-- In the derived category, the tensor product of K-flat complexes depends only on the factors. -/
theorem nonempty_tensorObj_iso₂ (hL : L.IsKFlat) (hK' : K'.IsKFlat)
    (e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj K')
    (f : DerivedCategory.Q.obj L ≅ DerivedCategory.Q.obj L') :
    Nonempty (DerivedCategory.Q.obj (tensorObj K L) ≅
      DerivedCategory.Q.obj (tensorObj K' L')) := by
  obtain ⟨a⟩ := nonempty_tensorObj_iso hL e
  obtain ⟨b⟩ := nonempty_tensorObj_iso hK' f
  exact ⟨a ≪≫ DerivedCategory.Q.mapIso (tensorComplexBraiding K' L) ≪≫ b ≪≫
    DerivedCategory.Q.mapIso (tensorComplexBraiding L' K')⟩

end ComparisonTheorems.GeometricCanonicalBasis

import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Triangulated
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# The kernel of a localisation

Let `F ⊣ G` be an adjunction between triangulated categories with `G` fully faithful. The inclusion
of the kernel of `F` has a right adjoint, which sends `K` to the fibre of the unit `K ⟶ G (F K)`.
-/

open CategoryTheory Limits Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

instance : ObjectProperty.IsClosedUnderIsomorphisms (IsZero (C := C)) := ⟨fun e h ↦ h.of_iso e.symm⟩

instance : ObjectProperty.IsTriangulated (IsZero (C := C)) where
  isStableUnderShiftBy n := ⟨fun _ h ↦ (shiftFunctor C n).map_isZero h⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ Triangle.isZero₂_of_isZero₁₃ T hT h₁ h₃

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ] [F.IsTriangulated] [G.Full]
  [G.Faithful] [G.CommShift ℤ]

include adj in
/-- The kernel of the left adjoint is a coreflective subcategory. -/
theorem isLeftAdjoint_kernel_ι : F.kernel.ι.IsLeftAdjoint := by
  refine Functor.isLeftAdjoint_of_rightAdjointObjIsDefined_eq_top (funext fun K ↦ eq_true ?_)
  obtain ⟨X, f, g, hT⟩ := distinguished_cocone_triangle₁ (adj.unit.app K)
  exact Functor.RepresentableBy.isRepresentable (Y := ⟨X, isZero_fibre adj hT⟩)
    { homEquiv := fun {M} ↦ F.kernel.fullyFaithfulι.homEquiv.trans
        (Equiv.ofBijective _ (bijective_comp_fibre adj hT M.property))
      homEquiv_comp := fun {M M'} k k' ↦ by
        simp [Functor.FullyFaithful.homEquiv] }

variable {R : C ⥤ F.kernel.FullSubcategory} (adj' : F.kernel.ι ⊣ R)

/-- The exact triangle of the coreflection. -/
theorem exists_distTriang_counit (K : C) :
    ∃ δ, Triangle.mk (adj'.counit.app K) (adj.unit.app K) δ ∈ distTriang C := by
  obtain ⟨X, f, g, hT⟩ := distinguished_cocone_triangle₁ (adj.unit.app K)
  obtain ⟨e, he⟩ := (bijective_comp_fibre adj hT (R.obj K).property).2 (adj'.counit.app K)
  let X' : F.kernel.FullSubcategory := ⟨X, isZero_fibre adj hT⟩
  let k : X' ⟶ R.obj K := adj'.homEquiv X' K f
  have hk : k.hom ≫ adj'.counit.app K = f :=
    (adj'.homEquiv_counit X' K k).symm.trans (Equiv.symm_apply_apply _ _)
  have : IsIso e := by
    refine ⟨k.hom, ?_, (bijective_comp_fibre adj hT X'.property).1 ?_⟩
    · have : F.kernel.homMk e ≫ k = 𝟙 _ := (adj'.homEquiv _ _).symm.injective (by
        rw [adj'.homEquiv_counit, adj'.homEquiv_counit, Functor.map_comp, Category.assoc,
          CategoryTheory.Functor.map_id, Category.id_comp]
        exact (congrArg (e ≫ ·) hk).trans he)
      exact congrArg (·.hom) this
    · change (k.hom ≫ e) ≫ f = 𝟙 X ≫ f
      rw [Category.assoc, Category.id_comp]
      exact (congrArg (k.hom ≫ ·) he).trans hk
  obtain ⟨δ, hδ⟩ := exists_distTriang_of_iso hT (asIso e)
  exact ⟨δ, by rwa [← he]⟩

include adj adj' in
/-- The coreflection is surjective on morphisms `K ⟶ K'` if there are no morphisms from
`G (F K)⟦-1⟧` to `K'`. -/
theorem surjective_map_coreflection {K K' : C}
    (h : ∀ g : (G.obj (F.obj K))⟦(-1 : ℤ)⟧ ⟶ K', g = 0) :
    Function.Surjective (R.map : (K ⟶ K') → (R.obj K ⟶ R.obj K')) := by
  intro f
  obtain ⟨δ, hT⟩ := exists_distTriang_counit adj adj' K
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT)
    (F.kernel.ι.map f ≫ adj'.counit.app K') (h _)
  refine ⟨g, (adj'.homEquiv _ _).symm.injective ?_⟩
  rw [adj'.homEquiv_counit, adj'.homEquiv_counit]
  exact (adj'.counit.naturality g).trans hg.symm

end ComparisonTheorems.GeometricCanonicalBasis

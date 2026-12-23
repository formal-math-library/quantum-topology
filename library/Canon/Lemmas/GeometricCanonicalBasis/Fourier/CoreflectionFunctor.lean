import Canon.Lemmas.GeometricCanonicalBasis.Fourier.Connecting
import Canon.Lemmas.GeometricCanonicalBasis.Fourier.FibreComparison
import Canon.Lemmas.GeometricCanonicalBasis.FrameTransport

/-!
# The coreflection of a full subcategory

Let `F ⊣ G` be an adjunction between triangulated categories with `G` fully faithful, and let `R` be
the coreflection onto the kernel of `F`. We compose `R` with the inclusion `i` of a reflective
subcategory for which `F` is a left inverse, for instance with the direct image along a section of a
line. We also compare the coreflections of two objects under a functor that preserves the kernel of
`F` and the image of `G`.
-/

open CategoryTheory Limits Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A right adjoint of a linear functor is linear. -/
theorem linear_rightAdjoint (k : Type*) [Semiring k] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [F.Additive] [F.Linear k] : G.Linear k where
  map_smul {X Y} f r := by
    apply (adj.homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, F.map_smul, Linear.smul_comp,
      adj.counit_naturality, adj.counit_naturality, Linear.comp_smul]

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ]
  [F.IsTriangulated] [G.Full] [G.Faithful] [G.CommShift ℤ] {R : C ⥤ F.kernel.FullSubcategory}
  (adj' : F.kernel.ι ⊣ R)

include adj adj'

/-- Let `i` be full with the left adjoint `L`. If `F` is a left inverse of `i` and `L` is a left
inverse of `G` up to the shift by `2`, then the coreflection of `i` is full on morphisms of degree
`n` between two objects if there are none of degree `n - 1`. -/
theorem isFullFrom_coreflection [R.CommShift ℤ] {i : D ⥤ C} [i.Full] [i.Additive] [i.CommShift ℤ]
    {L : C ⥤ D} [L.CommShift ℤ] (adj₀ : L ⊣ i) (h₁ : i ⋙ F ≅ 𝟭 D)
    (h₂ : G ⋙ L ≅ shiftFunctor D (2 : ℤ)) : IsFullFrom (i ⋙ R) := by
  intro N N' n h g
  let a : L.obj ((G.obj (F.obj (i.obj N)))⟦(-1 : ℤ)⟧) ≅ N⟦(1 : ℤ)⟧ :=
    (L.commShiftIso (-1 : ℤ)).app _ ≪≫ (shiftFunctor D (-1 : ℤ)).mapIso (h₂.app _) ≪≫
      (shiftFunctorAdd' D (2 : ℤ) (-1) 1 (by simp)).symm.app _ ≪≫
        (shiftFunctor D (1 : ℤ)).mapIso (h₁.app N)
  have h' (f : (G.obj (F.obj (i.obj N)))⟦(-1 : ℤ)⟧ ⟶ i.obj (N'⟦n⟧)) : f = 0 := by
    let b := (shiftFunctorAdd' D (n - 1) 1 n (by simp)).app N'
    obtain ⟨f', hf'⟩ := (shiftFunctor D (1 : ℤ)).map_surjective
      (a.inv ≫ (adj₀.homEquiv _ _).symm f ≫ b.hom)
    rw [h f', Functor.map_zero] at hf'
    have h₀ : (adj₀.homEquiv _ _).symm f = 0 := by
      rw [← cancel_mono b.hom, ← cancel_epi a.inv, ← hf', zero_comp, comp_zero]
    rw [← (adj₀.homEquiv _ _).apply_symm_apply f, h₀, adj₀.homEquiv_unit, i.map_zero, comp_zero]
  obtain ⟨f', hf'⟩ := surjective_map_coreflection adj adj' h'
    (g ≫ ((i ⋙ R).commShiftIso n).inv.app N')
  obtain ⟨f, rfl⟩ := i.map_surjective f'
  refine ⟨f, ?_⟩
  rw [Functor.comp_map, hf', Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id g

/-- Let `Φ` be a functor that preserves the kernel of `F` and the image of `G`. If `Φ K` and `L`
differ by an object in the image of `G`, then `Φ` sends the coreflection of `K` to the coreflection
of `L`. -/
theorem nonempty_iso_coreflection_obj [IsTriangulated C] [G.IsTriangulated] {Φ : C ⥤ C}
    [Φ.CommShift ℤ] [Φ.IsTriangulated] (h₁ : ∀ K, F.kernel K → F.kernel (Φ.obj K))
    (h₂ : ∀ N, G.essImage (Φ.obj (G.obj N))) {K L : C} {T : Triangle C} (hT : T ∈ distTriang C)
    (e₁ : G.essImage T.obj₁) (e₂ : T.obj₂ ≅ Φ.obj K) (e₃ : T.obj₃ ≅ L) :
    Nonempty (Φ.obj (R.obj K).obj ≅ (R.obj L).obj) := by
  obtain ⟨δ, hδ⟩ := exists_distTriang_counit adj adj' K
  obtain ⟨ε, hε⟩ := exists_distTriang_counit adj adj' L
  exact nonempty_iso_of_distTriang_unit adj h₁ h₂ hδ hε hT e₁ e₂ e₃

end ComparisonTheorems.GeometricCanonicalBasis

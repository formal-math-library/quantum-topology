import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Triangulated
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Two localisations of a triangulated category

Let `F ⊣ G` be an adjunction between triangulated categories with `G` fully faithful. The fibre of
the unit `K ⟶ G (F K)` does not change if `K` is replaced by the fibre of a morphism from `K` to an
object `G M`. We apply this to two such adjunctions.
-/

open CategoryTheory Limits Pretriangulated Triangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C D D' : Type*} [Category* C] [Category* D] [Category* D'] [Preadditive C]
  [Preadditive D] [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

section

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ] [F.IsTriangulated] [G.Full]
  [G.Faithful]

/-- If the left adjoint sends the fibre of a morphism from `K` to an object in the image of the
right adjoint to zero, then it is the fibre of the unit. -/
theorem exists_distTriang_unit_of_isZero {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : IsZero (F.obj T.obj₁)) (h₃ : G.essImage T.obj₃) :
    ∃ δ, Triangle.mk T.mor₁ (adj.unit.app T.obj₂) δ ∈ distTriang C := by
  have : IsIso (adj.unit.app T.obj₃) := (adj.isIso_unit_app_iff_mem_essImage).2 h₃
  have : IsIso (F.map T.mor₂) := (Triangle.isZero₁_iff_isIso₂ _ (F.map_distinguished _ hT)).1 h₁
  refine ⟨G.map (F.map T.mor₂) ≫ inv (adj.unit.app T.obj₃) ≫ T.mor₃,
    isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
      (G.mapIso (asIso (F.map T.mor₂)) ≪≫ (asIso (adj.unit.app T.obj₃)).symm) ?_ ?_ ?_)⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change adj.unit.app T.obj₂ ≫ G.map (F.map T.mor₂) ≫ inv (adj.unit.app T.obj₃) = 𝟙 _ ≫ T.mor₂
    refine (adj.unit.naturality_assoc T.mor₂ _).symm.trans ?_
    rw [IsIso.hom_inv_id, Category.comp_id, Category.id_comp, Functor.id_map]
  · change (G.map (F.map T.mor₂) ≫ inv (adj.unit.app T.obj₃) ≫ T.mor₃) ≫ (𝟙 T.obj₁)⟦(1 : ℤ)⟧' =
      (G.map (F.map T.mor₂) ≫ inv (adj.unit.app T.obj₃)) ≫ T.mor₃
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc]

variable [IsTriangulated C] [G.CommShift ℤ] [G.IsTriangulated]

/-- The fibre of the unit does not change if an object is replaced by the fibre of a morphism to an
object in the image of the right adjoint. -/
theorem exists_distTriang_unit {K K' B : C} {M : D} {u : B ⟶ K} {v : K ⟶ G.obj M}
    {w : G.obj M ⟶ B⟦(1 : ℤ)⟧} (hB : Triangle.mk u v w ∈ distTriang C) {i : K' ⟶ K}
    {δ : G.obj (F.obj K) ⟶ K'⟦(1 : ℤ)⟧} (hK : Triangle.mk i (adj.unit.app K) δ ∈ distTriang C) :
    ∃ (j : K' ⟶ B) (δ' : G.obj (F.obj B) ⟶ K'⟦(1 : ℤ)⟧),
      Triangle.mk j (adj.unit.app B) δ' ∈ distTriang C := by
  have h₀ := isZero_fibre adj hK
  obtain ⟨j, hj⟩ : ∃ j : K' ⟶ B, i = j ≫ u := Triangle.coyoneda_exact₂ _ hB i
    ((adj.homEquiv _ _).symm.injective (h₀.eq_of_src _ _))
  obtain ⟨B', m, δ₁, hm⟩ := distinguished_cocone_triangle j
  let o := someOctahedron (u₁₃ := i) hj.symm hm hB hK
  exact ⟨j, exists_distTriang_unit_of_isZero adj hm h₀ (G.essImage.ext_of_isTriangulatedClosed₁ _
    o.mem (G.obj_mem_essImage _) (G.obj_mem_essImage _))⟩

end

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ] [F.IsTriangulated] [G.CommShift ℤ]
  [G.IsTriangulated] [G.Full] [G.Faithful] {F' : C ⥤ D'} {G' : D' ⥤ C} (adj' : F' ⊣ G')
  [IsTriangulated C] (S : ObjectProperty C) [S.IsTriangulatedClosed₂] [S.IsClosedUnderIsomorphisms]

/-- Let `S` be closed under extensions and under the fibres of the units of two adjunctions `F ⊣ G`
and `F' ⊣ G'`. If `S` contains `G K` and `G (F (G' (F' (G K))))⟦-1⟧`, then it contains
`G' (F' (G K))⟦-1⟧`. -/
theorem prop_shift_obj_obj_obj
    (h : ∀ ⦃E' E : C⦄ (i : E' ⟶ E) (δ : G.obj (F.obj E) ⟶ E'⟦(1 : ℤ)⟧),
      Triangle.mk i (adj.unit.app E) δ ∈ distTriang C → S E → S E')
    (h' : ∀ ⦃E' E : C⦄ (i : E' ⟶ E) (δ : G'.obj (F'.obj E) ⟶ E'⟦(1 : ℤ)⟧),
      Triangle.mk i (adj'.unit.app E) δ ∈ distTriang C → S E → S E') {K : D} (hK : S (G.obj K))
    (hE : S ((G.obj (F.obj (G'.obj (F'.obj (G.obj K)))))⟦(-1 : ℤ)⟧)) :
    S ((G'.obj (F'.obj (G.obj K)))⟦(-1 : ℤ)⟧) := by
  obtain ⟨E, i, δ, hi⟩ := distinguished_cocone_triangle₁ (adj'.unit.app (G.obj K))
  obtain ⟨E₁, i₁, δ₁, h₁⟩ := distinguished_cocone_triangle₁ (adj.unit.app E)
  obtain ⟨j, δ', hj⟩ := exists_distTriang_unit adj (M := K) (inv_rot_of_distTriang _ hi) h₁
  exact S.ext_of_isTriangulatedClosed₂ _ hj (h _ _ h₁ (h' _ _ hi hK))
    (S.prop_of_iso (((F ⋙ G).commShiftIso (-1 : ℤ)).symm.app (G'.obj (F'.obj (G.obj K)))) hE)

end ComparisonTheorems.GeometricCanonicalBasis

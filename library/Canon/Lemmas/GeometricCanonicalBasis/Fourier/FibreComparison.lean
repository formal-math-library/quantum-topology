import Canon.Lemmas.GeometricCanonicalBasis.Fourier.Localisation

/-!
# Functors compatible with a localisation

Let `F ⊣ G` be an adjunction between triangulated categories with `G` fully faithful. We compare the
fibres of the units under a functor that preserves the kernel of `F` and the image of `G`.
-/

open CategoryTheory Limits Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- The first object of a distinguished triangle is determined by the second morphism. -/
theorem nonempty_iso_fibre {X X' Y Z : C} {f : X ⟶ Y} {f' : X' ⟶ Y} {g : Y ⟶ Z}
    {h : Z ⟶ X⟦(1 : ℤ)⟧} {h' : Z ⟶ X'⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
    (hT' : Triangle.mk f' g h' ∈ distTriang C) : Nonempty (X ≅ X') := by
  obtain ⟨a, ha, ha'⟩ := complete_distinguished_triangle_morphism₁ _ _ hT hT' (𝟙 Y) (𝟙 Z)
    ((Category.comp_id g).trans (Category.id_comp g).symm)
  exact ⟨@asIso _ _ _ _ a (isIso₁_of_isIso₂₃ (Triangle.homMk (.mk f g h) (.mk f' g h') a (𝟙 Y)
    (𝟙 Z) ha ((Category.comp_id g).trans (Category.id_comp g).symm) ha') hT hT' (.id Y) (.id Z))⟩

variable [IsTriangulated C] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ] [F.IsTriangulated]
  [G.CommShift ℤ] [G.IsTriangulated] [G.Full] [G.Faithful]

/-- Let `Φ` be a functor that preserves the objects that the left adjoint sends to zero and the
objects in the image of the right adjoint. If `Φ K` and `L` differ by an object in the image of the
right adjoint, then `Φ` sends the fibre of the unit of `K` to the fibre of the unit of `L`. -/
theorem nonempty_iso_of_distTriang_unit {Φ : C ⥤ C} [Φ.CommShift ℤ] [Φ.IsTriangulated]
    (h₁ : ∀ K, IsZero (F.obj K) → IsZero (F.obj (Φ.obj K)))
    (h₂ : ∀ N, G.essImage (Φ.obj (G.obj N))) {K L K' L' : C} {i : K' ⟶ K} {j : L' ⟶ L}
    {δ : G.obj (F.obj K) ⟶ K'⟦(1 : ℤ)⟧} (hK : Triangle.mk i (adj.unit.app K) δ ∈ distTriang C)
    {ε : G.obj (F.obj L) ⟶ L'⟦(1 : ℤ)⟧} (hL : Triangle.mk j (adj.unit.app L) ε ∈ distTriang C)
    {T : Triangle C} (hT : T ∈ distTriang C) (e₁ : G.essImage T.obj₁) (e₂ : T.obj₂ ≅ Φ.obj K)
    (e₃ : T.obj₃ ≅ L) : Nonempty (Φ.obj K' ≅ L') := by
  obtain ⟨δ₁, hδ₁⟩ := exists_distTriang_unit_of_isZero adj (Φ.map_distinguished _ hK)
    (h₁ _ (isZero_fibre adj hK)) (h₂ _)
  obtain ⟨M, ⟨e⟩⟩ := e₁
  let e' : T.obj₁⟦(1 : ℤ)⟧ ≅ G.obj (M⟦(1 : ℤ)⟧) :=
    (shiftFunctor C (1 : ℤ)).mapIso e.symm ≪≫ ((G.commShiftIso (1 : ℤ)).app M).symm
  have hB := isomorphic_distinguished _ (rot_of_distTriang _ hT)
    (.mk (e₂.inv ≫ T.mor₂ ≫ e₃.hom) (e₃.inv ≫ T.mor₃ ≫ e'.hom) (e'.inv ≫ (-T.mor₁⟦(1 : ℤ)⟧' ) ≫
      e₂.hom⟦(1 : ℤ)⟧' )) (Triangle.isoMk _ _ e₂.symm e₃.symm e'.symm ?_ ?_ ?_)
  · obtain ⟨j', δ₂, hδ₂⟩ := exists_distTriang_unit adj hB hL
    exact nonempty_iso_fibre hδ₁ hδ₂
  · change (e₂.inv ≫ T.mor₂ ≫ e₃.hom) ≫ e₃.inv = e₂.inv ≫ T.mor₂
    simp
  · change (e₃.inv ≫ T.mor₃ ≫ e'.hom) ≫ e'.inv = e₃.inv ≫ T.mor₃
    simp
  · change (e'.inv ≫ (-T.mor₁⟦(1 : ℤ)⟧' ) ≫ e₂.hom⟦(1 : ℤ)⟧' ) ≫ e₂.inv⟦(1 : ℤ)⟧' =
      e'.inv ≫ (-T.mor₁⟦(1 : ℤ)⟧' )
    simp

end ComparisonTheorems.GeometricCanonicalBasis

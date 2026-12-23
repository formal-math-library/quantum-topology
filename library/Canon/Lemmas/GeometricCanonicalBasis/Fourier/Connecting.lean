import Canon.Lemmas.GeometricCanonicalBasis.Fourier.Coreflection

/-!
# The connecting morphism of a coreflection

Let `F ⊣ G` be an adjunction between triangulated categories with `G` fully faithful, and let `R` be
the coreflection onto the kernel of `F`. The connecting morphisms `G (F K) ⟶ (R K)⟦1⟧` are natural
in `K`. A functor that sends `K` to zero sends them to isomorphisms.
-/

open CategoryTheory Limits Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ]
  [F.IsTriangulated] [G.Full] [G.Faithful] {R : C ⥤ F.kernel.FullSubcategory}
  (adj' : F.kernel.ι ⊣ R)

/-- The connecting morphisms of the triangles of the coreflection are natural. -/
theorem exists_connecting [G.CommShift ℤ] : ∃ δ : F ⋙ G ⟶ R ⋙ F.kernel.ι ⋙ shiftFunctor C (1 : ℤ),
    ∀ K, Triangle.mk (adj'.counit.app K) (adj.unit.app K) (δ.app K) ∈ distTriang C := by
  choose δ hδ using exists_distTriang_counit adj adj'
  refine ⟨{ app := δ, naturality := fun K K' f ↦ ?_ }, hδ⟩
  obtain ⟨a, ha, ha'⟩ := complete_distinguished_triangle_morphism₁ _ _ (hδ K) (hδ K') f
    (G.map (F.map f)) (adj.unit.naturality f).symm
  have e : a = (R.map f).hom := (bijective_comp_fibre adj (hδ K') (R.obj K).property).1
    (ha.symm.trans (adj'.counit.naturality f).symm)
  rw [e] at ha'
  exact ha'.symm

include adj adj' in
/-- If a functor sends the objects `i N` to zero, then it does not distinguish their coreflections
from the objects `G (F (i N))⟦-1⟧`. -/
theorem nonempty_iso_connecting [G.CommShift ℤ] {D' E : Type*} [Category* D'] [Category* E]
    [Preadditive E] [HasZeroObject E] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive]
    [Pretriangulated E] (i : D' ⥤ C) (e : C ⥤ E) [e.CommShift ℤ] [e.IsTriangulated]
    (h : ∀ N, IsZero (e.obj (i.obj N))) :
    Nonempty (i ⋙ F ⋙ G ⋙ e ≅ i ⋙ R ⋙ F.kernel.ι ⋙ shiftFunctor C (1 : ℤ) ⋙ e) := by
  obtain ⟨δ, hδ⟩ := exists_connecting adj adj'
  have hi (N : D') : IsIso (e.map (δ.app (i.obj N))) := by
    have : IsIso (e.map (δ.app (i.obj N)) ≫ (e.commShiftIso (1 : ℤ)).hom.app _) :=
      (Triangle.isZero₂_iff_isIso₃ _ (e.map_distinguished _ (hδ (i.obj N)))).1 (h N)
    exact .of_isIso_comp_right _ ((e.commShiftIso (1 : ℤ)).hom.app _)
  exact ⟨NatIso.ofComponents (fun N ↦ @asIso _ _ _ _ (e.map (δ.app (i.obj N))) (hi N)) fun f ↦ by
    simpa using (congrArg e.map (δ.naturality (i.map f)))⟩

include adj adj' in
/-- Let `i` and `e` be functors such that `F` is a left inverse of `i` and `e` is a left inverse of
`G` up to the shift by `2`. If `e` sends the objects `i N` to zero, then `e` is a left inverse of
the coreflection of `i` up to the shift by `1`. -/
theorem nonempty_leftInverse_coreflection [G.CommShift ℤ] {i : D ⥤ C} {e : C ⥤ D} [e.CommShift ℤ]
    [e.IsTriangulated] (h : ∀ N, IsZero (e.obj (i.obj N))) (h₁ : i ⋙ F ≅ 𝟭 D)
    (h₂ : G ⋙ e ≅ shiftFunctor D (2 : ℤ)) :
    Nonempty ((i ⋙ R) ⋙ F.kernel.ι ⋙ e ⋙ shiftFunctor D (-1 : ℤ) ≅ 𝟭 D) := by
  obtain ⟨a⟩ := nonempty_iso_connecting adj adj' i e h
  let b : i ⋙ R ⋙ F.kernel.ι ⋙ e ⋙ shiftFunctor D (1 : ℤ) ≅ shiftFunctor D (2 : ℤ) :=
    Functor.isoWhiskerLeft (i ⋙ R ⋙ F.kernel.ι) (e.commShiftIso (1 : ℤ)).symm ≪≫ a.symm ≪≫
      Functor.isoWhiskerRight h₁ (G ⋙ e) ≪≫ Functor.leftUnitor _ ≪≫ h₂
  exact ⟨Functor.isoWhiskerLeft (i ⋙ R ⋙ F.kernel.ι ⋙ e)
    (shiftFunctorAdd' D (1 : ℤ) (-2) (-1) (by simp)) ≪≫
      Functor.isoWhiskerRight b (shiftFunctor D (-2 : ℤ)) ≪≫
        shiftFunctorCompIsoId D (2 : ℤ) (-2) (by simp)⟩

end ComparisonTheorems.GeometricCanonicalBasis

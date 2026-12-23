import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Split exact triangles

An exact triangle splits if its first morphism has a section. We use this for the image of a
triangle under two functors, and for another triangle whose third morphism is a composition with the
third morphism of the first one.

## Main results

* `isIso_biprod_desc`: the third object of a split triangle is a sum.
* `isIso_biprod_desc_map`: the same for the image of a triangle.
-/

open CategoryTheory Limits Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A morphism between the first two maps of two exact triangles is a morphism of triangles if there
are no morphisms from the shift of the first object to the third one. -/
theorem mor₃_comp_eq {T T' : Triangle D} (hT : T ∈ distTriang D) (hT' : T' ∈ distTriang D)
    {a : T.obj₁ ⟶ T'.obj₁} {b : T.obj₂ ⟶ T'.obj₂} {c : T.obj₃ ⟶ T'.obj₃}
    (h₁ : T.mor₁ ≫ b = a ≫ T'.mor₁) (h₂ : T.mor₂ ≫ c = b ≫ T'.mor₂)
    (h : ∀ f : T.obj₁⟦(1 : ℤ)⟧ ⟶ T'.obj₃, f = 0) : T.mor₃ ≫ a⟦(1 : ℤ)⟧' = c ≫ T'.mor₃ := by
  obtain ⟨c', h₂', h₃⟩ := complete_distinguished_triangle_morphism _ _ hT hT' a b h₁
  obtain ⟨f, hf⟩ := Triangle.yoneda_exact₃ _ hT (c' - c)
    (by rw [Preadditive.comp_sub, h₂, h₂', sub_self])
  rw [h f, comp_zero, sub_eq_zero] at hf
  rw [h₃, hf]

/-- The third morphism of an exact triangle that maps to another one. -/
theorem mor₃_eq_comp {A E B H H' : D} {α : A ⟶ E} {β : E ⟶ B} {c : B ⟶ A⟦(1 : ℤ)⟧} {u : A ⟶ H}
    {φ : H ⟶ H'} {δ : H' ⟶ A⟦(1 : ℤ)⟧} (h₁ : Triangle.mk α β c ∈ distTriang D)
    (h₂ : Triangle.mk u φ δ ∈ distTriang D) {e : E ⟶ H} {w : B ⟶ H'} (hα : α ≫ e = u)
    (hβ : β ≫ w = e ≫ φ) (h : ∀ f : A⟦(1 : ℤ)⟧ ⟶ H', f = 0) : c = w ≫ δ := by
  have : c ≫ (𝟙 A)⟦(1 : ℤ)⟧' = w ≫ δ :=
    mor₃_comp_eq h₁ h₂ (hα.trans (Category.id_comp u).symm) hβ h
  simpa using this

/-- An exact triangle splits if the first morphism has a section. -/
theorem isIso_biprod_desc {L M A H H' : D} {u : A ⟶ H} {φ : H ⟶ H'} {δ : H' ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u φ δ ∈ distTriang D) (i : L ⟶ A) [IsIso (i ≫ u)] (j : M ⟶ H') [IsIso j] :
    IsIso (biprod.desc (i⟦(1 : ℤ)⟧' ) (j ≫ δ)) := by
  have hφ : φ = 0 := by
    rw [← cancel_epi (i ≫ u), comp_zero, Category.assoc]
    exact (congrArg (i ≫ ·) (comp_distTriang_mor_zero₁₂ _ hT)).trans comp_zero
  have h₁ : i⟦(1 : ℤ)⟧' ≫ u⟦(1 : ℤ)⟧' = (i ≫ u)⟦(1 : ℤ)⟧' := (Functor.map_comp _ _ _).symm
  have h₂ : δ ≫ u⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  have h₃ : biprod.snd ≫ (-(i ≫ u)⟦(1 : ℤ)⟧' ) =
      biprod.desc (j ≫ δ) (i⟦(1 : ℤ)⟧' ) ≫ (-u⟦(1 : ℤ)⟧' ) := by
    refine biprod.hom_ext' _ _ ?_ ?_ <;> simp [← h₁, h₂]
  have h₄ : IsIso (-(i ≫ u)⟦(1 : ℤ)⟧' ) := ⟨-inv ((i ≫ u)⟦(1 : ℤ)⟧' ),
    by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, IsIso.hom_inv_id],
    by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, IsIso.inv_hom_id]⟩
  let f : binaryBiproductTriangle M (L⟦(1 : ℤ)⟧) ⟶ (Triangle.mk u φ δ).rotate.rotate :=
    { hom₁ := j
      hom₂ := biprod.desc (j ≫ δ) (i⟦(1 : ℤ)⟧' )
      hom₃ := -(i ≫ u)⟦(1 : ℤ)⟧'
      comm₁ := biprod.inl_desc _ _
      comm₂ := h₃
      comm₃ := by
        refine zero_comp.trans (Eq.symm ?_)
        have : φ⟦(1 : ℤ)⟧' = 0 := by rw [hφ, Functor.map_zero]
        exact (congrArg (_ ≫ ·) ((congrArg (- ·) this).trans neg_zero)).trans comp_zero }
  have hf : IsIso (biprod.desc (j ≫ δ) (i⟦(1 : ℤ)⟧' )) :=
    isIso₂_of_isIso₁₃ f (binaryBiproductTriangle_distinguished _ _)
      (rot_of_distTriang _ (rot_of_distTriang _ hT)) ‹_› h₄
  have : biprod.desc (i⟦(1 : ℤ)⟧' ) (j ≫ δ) =
      (biprod.braiding' _ _).hom ≫ biprod.desc (j ≫ δ) (i⟦(1 : ℤ)⟧' ) := by
    refine biprod.hom_ext' _ _ ?_ ?_ <;> simp
  rw [this]
  infer_instance

section Map

variable {D₁ D₂ : Type*} [Category* D₁] [Preadditive D₁] [HasShift D₁ ℤ] [HasZeroObject D₁]
  [∀ n : ℤ, (shiftFunctor D₁ n).Additive] [Pretriangulated D₁]
  [Category* D₂] [Preadditive D₂] [HasShift D₂ ℤ] [HasZeroObject D₂]
  [∀ n : ℤ, (shiftFunctor D₂ n).Additive] [Pretriangulated D₂]

/-- Let `(u, φ, δ)` be an exact triangle and let `c` be the third morphism of an exact triangle that
maps to the inverse image of the first one under `P`. If the image of `u` under `T` has a section,
then `c` and the section give a decomposition of the image of the third object. -/
theorem isIso_biprod_desc_map {P : D ⥤ D₁} [P.CommShift ℤ] [P.IsTriangulated] {T : D₁ ⥤ D₂}
    [T.CommShift ℤ] [T.IsTriangulated] {A H E : D} {u : A ⟶ H} {φ : H ⟶ H} {δ : H ⟶ A⟦(1 : ℤ)⟧}
    (h₁ : Triangle.mk u φ δ ∈ distTriang D) {α : A ⟶ E} {β : E ⟶ A} {e : E ⟶ H} (hα : α ≫ e = u)
    (hβ : β ≫ u = e ≫ φ) {L : D₁} (ι : P.obj A ≅ L) {c : L ⟶ L⟦(1 : ℤ)⟧}
    (h₂ : Triangle.mk (ι.inv ≫ P.map α) (P.map β ≫ ι.hom) c ∈ distTriang D₁)
    (h : ∀ f : L⟦(1 : ℤ)⟧ ⟶ P.obj H, f = 0) {M : D₂} (i : M ⟶ T.obj L)
    (hi : IsIso (i ≫ T.map (ι.inv ≫ P.map u))) :
    IsIso (biprod.desc (i⟦(1 : ℤ)⟧' ) (i ≫ T.map c ≫ (T.commShiftIso (1 : ℤ)).hom.app L)) := by
  let δ' : P.obj H ⟶ L⟦(1 : ℤ)⟧ := P.map δ ≫ (P.commShiftIso (1 : ℤ)).hom.app A ≫ ι.hom⟦(1 : ℤ)⟧'
  have h₃ : Triangle.mk (ι.inv ≫ P.map u) (P.map φ) δ' ∈ distTriang D₁ := by
    refine isomorphic_distinguished _ (P.map_distinguished _ h₁) _
      (Triangle.isoMk _ _ ι.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
    · exact Category.comp_id _
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · have h₀ : ι.hom⟦(1 : ℤ)⟧' ≫ ι.inv⟦(1 : ℤ)⟧' = 𝟙 _ := by
        rw [← Functor.map_comp, ι.hom_inv_id, CategoryTheory.Functor.map_id]
      change (P.map δ ≫ (P.commShiftIso (1 : ℤ)).hom.app A ≫ ι.hom⟦(1 : ℤ)⟧' ) ≫ ι.inv⟦(1 : ℤ)⟧' =
        𝟙 (P.obj H) ≫ P.map δ ≫ (P.commShiftIso (1 : ℤ)).hom.app A
      rw [Category.id_comp, Category.assoc, Category.assoc, h₀]
      exact congrArg (P.map δ ≫ ·) (Category.comp_id _)
  have h₄ : c = (ι.inv ≫ P.map u) ≫ δ' := by
    refine mor₃_eq_comp h₂ h₃ (e := P.map e) ?_ ?_ h
    · rw [Category.assoc, ← P.map_comp, hα]
    · rw [Category.assoc, ι.hom_inv_id_assoc, ← P.map_comp, hβ, P.map_comp]
  have h₅ : Triangle.mk (T.map (ι.inv ≫ P.map u)) (T.map (P.map φ))
    (T.map δ' ≫ (T.commShiftIso (1 : ℤ)).hom.app L) ∈ distTriang D₂ := T.map_distinguished _ h₃
  have h₆ : (i ≫ T.map (ι.inv ≫ P.map u)) ≫ T.map δ' ≫ (T.commShiftIso (1 : ℤ)).hom.app L =
      i ≫ T.map c ≫ (T.commShiftIso (1 : ℤ)).hom.app L := by
    rw [h₄, T.map_comp _ δ', Category.assoc, Category.assoc]
  rw [← h₆]
  exact isIso_biprod_desc h₅ i (i ≫ T.map (ι.inv ≫ P.map u))

end Map

end ComparisonTheorems.GeometricCanonicalBasis

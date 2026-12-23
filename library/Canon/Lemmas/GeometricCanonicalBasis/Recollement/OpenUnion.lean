import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Triangulated categories of spaces that are the union of two open parts

Let a space be the union of two open parts. We consider the restrictions `R₁` and `R₂` of complexes
of sheaves to the two parts and the extension by zero from the first part.

## Main definitions

* `IsOpenUnion`: the properties of these functors that we need.

## Main results

* `IsOpenUnion.surjective_map`: the extension of morphisms from the first part to the whole space.
* `IsOpenUnion.comp_eq_zero`: a composition of two morphisms that vanish on one part each is zero.
* `IsOpenUnion.isNilpotent`: endomorphisms that are nilpotent because their restriction to the first
  part is.
-/

open CategoryTheory Limits Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C C₁ C₂ C₁₂ : Type*} [Category* C] [Category* C₁] [Category* C₂] [Category* C₁₂]

/-- The restrictions `R₁` and `R₂` to two open parts of a space of which it is the union, the
extension by zero `E` from the first part, and the restriction `R₁₂` from the second part to the
intersection. Morphisms from an object that vanishes on the first part are determined on the second
part, and morphisms on the second part from an object that is extended by zero from the first part
are determined on the intersection. -/
structure IsOpenUnion [HasZeroMorphisms C] [HasZeroMorphisms C₂] [HasZeroMorphisms C₁₂]
    {E : C₁ ⥤ C} {R₁ : C ⥤ C₁} (adj : E ⊣ R₁) (R₂ : C ⥤ C₂) (R₁₂ : C₂ ⥤ C₁₂) : Prop where
  isIso_map_counit (K : C) : IsIso (R₁.map (adj.counit.app K))
  isIso_map_map_counit (K : C) : IsIso (R₁₂.map (R₂.map (adj.counit.app K)))
  eq_zero_of_isZero {K K' : C} (f : K ⟶ K') : IsZero (R₁.obj K) → R₂.map f = 0 → f = 0
  eq_zero_of_map {V : C₁} {M : C₂} (f : R₂.obj (E.obj V) ⟶ M) : R₁₂.map f = 0 → f = 0

variable [Preadditive C] [Preadditive C₁] [Preadditive C₂] [HasZeroObject C] [HasZeroObject C₁]
  [HasZeroObject C₂] [HasShift C ℤ] [HasShift C₁ ℤ] [HasShift C₂ ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C₁ n).Additive]
  [∀ n : ℤ, (shiftFunctor C₂ n).Additive] [Pretriangulated C] [Pretriangulated C₁]
  [Pretriangulated C₂] {E : C₁ ⥤ C} {R₁ : C ⥤ C₁} {R₂ : C ⥤ C₂} {R₁₂ : C₂ ⥤ C₁₂}

section

variable [R₂.CommShift ℤ] [R₂.IsTriangulated]

omit [Preadditive C₁] [HasZeroObject C₁] [HasShift C₁ ℤ] [∀ n : ℤ, (shiftFunctor C₁ n).Additive]
  [Pretriangulated C₁] in
/-- Let `N` be an object that is not zero on the intersection of the two parts. A morphism to `N` is
not zero on the second part if its cone `Q` has no morphisms to `N` on the intersection. -/
theorem map_ne_zero_of_distTriang (adj : E ⊣ R₁) {L N Q : C} {f : L ⟶ N} {g : N ⟶ Q}
    {δ : Q ⟶ L⟦(1 : ℤ)⟧} (hT : Triangle.mk f g δ ∈ distTriang C)
    (hN : R₂.map (adj.counit.app N) ≠ 0)
    (hQ : ∀ k : R₂.obj (E.obj (R₁.obj Q)) ⟶ R₂.obj N, k = 0) : R₂.map f ≠ 0 := by
  intro h₀
  obtain ⟨ρ, hρ⟩ : ∃ ρ : R₂.obj Q ⟶ R₂.obj N, 𝟙 (R₂.obj N) = R₂.map g ≫ ρ :=
    Triangle.yoneda_exact₂ _ (R₂.map_distinguished _ hT) (𝟙 (R₂.obj N))
      ((Category.comp_id _).trans h₀)
  have h₁ : adj.counit.app N ≫ g = E.map (R₁.map g) ≫ adj.counit.app Q :=
    (adj.counit_naturality g).symm
  have h₂ : R₂.map (adj.counit.app N) ≫ R₂.map g ≫ ρ = 0 := by
    rw [← Category.assoc, ← R₂.map_comp]
    refine (congrArg (R₂.map · ≫ ρ) h₁).trans ?_
    rw [R₂.map_comp, Category.assoc, hQ (R₂.map (adj.counit.app Q) ≫ ρ), comp_zero]
  exact hN ((Category.comp_id _).symm.trans
    ((congrArg (R₂.map (adj.counit.app N) ≫ ·) hρ).trans h₂))

end

namespace IsOpenUnion

variable [Preadditive C₁₂] {adj : E ⊣ R₁} (h : IsOpenUnion adj R₂ R₁₂) [R₁.CommShift ℤ]
  [R₁.IsTriangulated]

include h

omit [HasZeroObject C₂] [HasShift C₂ ℤ] [∀ n : ℤ, (shiftFunctor C₂ n).Additive]
  [Pretriangulated C₂] in
/-- A morphism that vanishes on the first part factors through an object that vanishes there. -/
theorem exists_eq_comp {K K' : C} (f : K ⟶ K') (hf : R₁.map f = 0) :
    ∃ (A : C) (g : K ⟶ A) (δ : A ⟶ (E.obj (R₁.obj K))⟦(1 : ℤ)⟧) (ψ : A ⟶ K'),
      Triangle.mk (adj.counit.app K) g δ ∈ distTriang C ∧ IsZero (R₁.obj A) ∧ f = g ≫ ψ := by
  obtain ⟨A, g, δ, hT⟩ := distinguished_cocone_triangle (adj.counit.app K)
  have := h.isIso_map_counit K
  have hA : IsZero (R₁.obj A) := (Triangle.isZero₃_iff_isIso₁ _ (R₁.map_distinguished _ hT)).2
    (inferInstanceAs (IsIso (R₁.map (adj.counit.app K))))
  have h₀ : adj.counit.app K ≫ f = 0 := (adj.homEquiv _ _).injective (by
    rw [adj.homEquiv_naturality_right, hf, comp_zero, adj.homEquiv_unit, R₁.map_zero, comp_zero])
  obtain ⟨ψ, hψ⟩ : ∃ ψ : A ⟶ K', f = g ≫ ψ := Triangle.yoneda_exact₂ _ hT f h₀
  exact ⟨A, g, δ, ψ, hT, hA, hψ⟩

omit [HasZeroObject C₂] [HasShift C₂ ℤ] [∀ n : ℤ, (shiftFunctor C₂ n).Additive]
  [Pretriangulated C₂] in
/-- The composition of a morphism that vanishes on the first part with one that vanishes on the
second part is zero. -/
theorem comp_eq_zero {K K' K'' : C} (f : K ⟶ K') (g : K' ⟶ K'') (hf : R₁.map f = 0)
    (hg : R₂.map g = 0) : f ≫ g = 0 := by
  obtain ⟨A, a, -, ψ, -, hA, rfl⟩ := h.exists_eq_comp f hf
  rw [Category.assoc, h.eq_zero_of_isZero (ψ ≫ g) hA (by rw [R₂.map_comp, hg, comp_zero]),
    comp_zero]

omit [HasZeroObject C₂] [HasShift C₂ ℤ] [∀ n : ℤ, (shiftFunctor C₂ n).Additive]
  [Pretriangulated C₂] in
/-- An endomorphism is nilpotent if its restriction to the first part is and if the endomorphisms on
the second part are determined on the intersection. -/
theorem isNilpotent {F : C₁ ⥤ C₁₂}
    [F.Additive] (e : R₁ ⋙ F ≅ R₂ ⋙ R₁₂) {K : C} [R₁₂.Additive]
    (h₂ : Function.Injective (R₁₂.map : (R₂.obj K ⟶ R₂.obj K) → _)) {g : End K}
    (hg : IsNilpotent (R₁.mapEnd K g)) : IsNilpotent g := by
  obtain ⟨n, hn⟩ := hg
  have h₁ : R₁.map (g ^ n) = 0 := (map_pow (R₁.mapEnd K) g n).trans hn
  have h₀ : R₂.map (g ^ n) = 0 := by
    refine h₂ ?_
    rw [R₁₂.map_zero, ← cancel_epi (e.hom.app K)]
    refine (e.hom.naturality (g ^ n)).symm.trans ?_
    rw [Functor.comp_map, h₁, F.map_zero, zero_comp, comp_zero]
  exact ⟨n + n, (pow_add g n n).trans (h.comp_eq_zero (g ^ n) (g ^ n) h₁ h₀)⟩

/-- A morphism that vanishes on both parts is zero if there are no morphisms of degree `-1` on the
intersection. -/
theorem eq_zero [R₂.CommShift ℤ] [R₂.IsTriangulated] {K K' : C} (f : K ⟶ K') (h₁ : R₁.map f = 0)
    (h₂ : R₂.map f = 0)
    (h₁₂ : ∀ k : (R₂.obj (E.obj (R₁.obj K)))⟦(1 : ℤ)⟧ ⟶ R₂.obj K', k = 0) : f = 0 := by
  obtain ⟨A, a, δ, ψ, hT, hA, rfl⟩ := h.exists_eq_comp f h₁
  rw [R₂.map_comp] at h₂
  obtain ⟨k, hk⟩ : ∃ k : (R₂.obj (E.obj (R₁.obj K)))⟦(1 : ℤ)⟧ ⟶ R₂.obj K',
      R₂.map ψ = (R₂.map δ ≫ (R₂.commShiftIso (1 : ℤ)).hom.app _) ≫ k :=
    Triangle.yoneda_exact₃ _ (R₂.map_distinguished _ hT) (R₂.map ψ) h₂
  rw [h.eq_zero_of_isZero ψ hA (hk.trans (by rw [h₁₂ k, comp_zero])), comp_zero]

omit [HasZeroObject C₂] [HasShift C₂ ℤ] [∀ n : ℤ, (shiftFunctor C₂ n).Additive]
  [Pretriangulated C₂] in
/-- If morphisms extend from the intersection to the second part, then morphisms extend from the
first part to the whole space. -/
theorem surjective_map [R₂.Additive] [R₁₂.Additive] {K K' : C}
    (hs : Function.Surjective (R₁₂.map : (R₂.obj K ⟶ R₂.obj K') → _)) :
    Function.Surjective (R₁.map : (K ⟶ K') → _) := by
  intro f
  let f' : E.obj (R₁.obj K) ⟶ K' := (adj.homEquiv _ _).symm f
  obtain ⟨F, i, δ, hT⟩ := distinguished_cocone_triangle₁ (adj.counit.app K)
  have := h.isIso_map_counit K
  have hF : IsZero (R₁.obj F) := (Triangle.isZero₁_iff_isIso₂ _ (R₁.map_distinguished _ hT)).2
    (inferInstanceAs (IsIso (R₁.map (adj.counit.app K))))
  have := h.isIso_map_map_counit K
  obtain ⟨f₂, hf₂⟩ := hs (inv (R₁₂.map (R₂.map (adj.counit.app K))) ≫ R₁₂.map (R₂.map f'))
  have h₂ : R₂.map f' = R₂.map (adj.counit.app K) ≫ f₂ := by
    refine sub_eq_zero.1 (h.eq_zero_of_map _ ?_)
    rw [R₁₂.map_sub, R₁₂.map_comp, hf₂, IsIso.hom_inv_id_assoc, sub_self]
  have h₀ : i ≫ f' = 0 := by
    refine h.eq_zero_of_isZero _ hF ?_
    have h₁ : i ≫ adj.counit.app K = 0 := comp_distTriang_mor_zero₁₂ _ hT
    rw [R₂.map_comp, h₂, ← Category.assoc, ← R₂.map_comp]
    exact (congrArg (R₂.map · ≫ f₂) h₁).trans (by rw [R₂.map_zero, zero_comp])
  obtain ⟨k, hk⟩ : ∃ k, f' = adj.counit.app K ≫ k := Triangle.yoneda_exact₂ _ hT f' h₀
  refine ⟨k, (adj.homEquiv _ _).symm.injective ?_⟩
  rw [adj.homEquiv_counit, adj.counit_naturality]
  exact hk.symm

end IsOpenUnion

end ComparisonTheorems.GeometricCanonicalBasis

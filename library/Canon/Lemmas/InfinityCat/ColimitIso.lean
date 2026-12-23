import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.Slice

/-!
# Colimit cocones and isomorphisms of simplicial sets

A map `F : C ⟶ C'` of simplicial sets induces a map from the alternative slice under a
diagram `p : K ⟶ C` to the alternative slice under `p ≫ F`, by composition with `F`.  For an
isomorphism it is an isomorphism, so that isomorphisms of simplicial sets carry colimit
cocones to colimit cocones.

* `InfinityCat.altSlice.postcomp`: the map of slices given by composition with `F`.
* `InfinityCat.altSlice.isIso_postcomp`: it is an isomorphism when `F` is one.
* `InfinityCat.IsColimitCocone.comp_iso`: a colimit cocone composed with an isomorphism is a
  colimit cocone; `InfinityCat.isColimitCocone_comp_iso_iff` is the equivalence.
* `InfinityCat.HasColimitsOfShape.of_iso`, `InfinityCat.PreservesColimitsOfShape.iso_comp_iso`:
  admitting `K`-indexed colimits and preserving them are invariant under isomorphisms of
  simplicial sets.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K C C' : SSet.{u}}

namespace altSlice

/-- The map from the slice under `p` to the slice under `p'` given by composition with a map
`F` such that `p ≫ F = p'`: it sends a simplex `(G, v)` to `(G ≫ F, v ≫ F)`. -/
noncomputable def postcomp {p : K ⟶ C} (F : C ⟶ C') {p' : K ⟶ C'} (hp : p ≫ F = p') :
    altSlice p ⟶ altSlice p' where
  app n := ↾fun s ↦ ⟨⟨s.1.1 ≫ F, s.1.2 ≫ F⟩, by
    obtain ⟨⟨G, v⟩, h₀, h₁⟩ := s
    dsimp at h₀ h₁ ⊢
    constructor
    · rw [← Category.assoc, h₀, Category.assoc, hp]
    · rw [← Category.assoc, h₁, Category.assoc]⟩
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext (Prod.ext ?_ ?_)
    · change ((K ◁ stdSimplex.map φ.unop) ▷ Δ[1]) ≫ s.1.1 ≫ F =
        (((K ◁ stdSimplex.map φ.unop) ▷ Δ[1]) ≫ s.1.1) ≫ F
      rw [Category.assoc]
    · change stdSimplex.map φ.unop ≫ s.1.2 ≫ F = (stdSimplex.map φ.unop ≫ s.1.2) ≫ F
      rw [Category.assoc]

/-- The first component of the image of a simplex under composition with `F`. -/
lemma postcomp_app_fst {p : K ⟶ C} (F : C ⟶ C') {p' : K ⟶ C'} (hp : p ≫ F = p')
    {n : SimplexCategoryᵒᵖ} (s : (altSlice p).obj n) :
    ((postcomp F hp).app n s).1.1 = s.1.1 ≫ F :=
  rfl

/-- The second component of the image of a simplex under composition with `F`. -/
lemma postcomp_app_snd {p : K ⟶ C} (F : C ⟶ C') {p' : K ⟶ C'} (hp : p ≫ F = p')
    {n : SimplexCategoryᵒᵖ} (s : (altSlice p).obj n) :
    ((postcomp F hp).app n s).1.2 = s.1.2 ≫ F :=
  rfl

/-- Composition with an isomorphism is an isomorphism of slices. -/
theorem isIso_postcomp {p : K ⟶ C} (F : C ⟶ C') [IsIso F] {p' : K ⟶ C'} (hp : p ≫ F = p') :
    IsIso (postcomp F hp) := by
  have hp' : p' ≫ inv F = p := by rw [← hp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨postcomp (inv F) hp', ?_, ?_⟩
  · ext n s
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change (s.1.1 ≫ F) ≫ inv F = s.1.1
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    · change (s.1.2 ≫ F) ≫ inv F = s.1.2
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · ext n s
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change (s.1.1 ≫ inv F) ≫ F = s.1.1
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    · change (s.1.2 ≫ inv F) ≫ F = s.1.2
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Composition with `F` sends the vertex of the slice given by a cocone `h` with vertex `x`
to the vertex given by the cocone `h ≫ F` with vertex `F x`. -/
theorem postcomp_app_coconeVertex (F : C ⟶ C') (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌)
    (hx : ι₁ ≫ h = const x) (hx' : ι₁ ≫ h ≫ F = const (F.app _ x)) :
    (postcomp F (Category.assoc ι₀ h F)).app _ (coconeVertex h x hx) =
      coconeVertex (h ≫ F) (F.app _ x) hx' := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change ((fst K Δ[0] ▷ Δ[1]) ≫ h) ≫ F = (fst K Δ[0] ▷ Δ[1]) ≫ h ≫ F
    rw [Category.assoc]
  · exact const_comp x F

end altSlice

/-- A cocone composed with a map `F` is constant at the image of its vertex over the vertex
`1` of `Δ[1]`. -/
theorem ι₁_comp_comp_eq_const (F : C ⟶ C') {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    (hx : ι₁ ≫ h = const x) : ι₁ ≫ h ≫ F = const (F.app _ x) := by
  rw [← Category.assoc, hx, const_comp]

/-- A colimit cocone composed with an isomorphism of simplicial sets is a colimit cocone, and
conversely. -/
theorem isColimitCocone_comp_iso_iff (F : C ⟶ C') [IsIso F] (h : K ⊗ Δ[1] ⟶ C)
    (x : C _⦋0⦌) : IsColimitCocone (h ≫ F) (F.app _ x) ↔ IsColimitCocone h x := by
  have hiso := altSlice.isIso_postcomp F (Category.assoc ι₀ h F)
  constructor
  · rintro ⟨hx', hi⟩
    have hx : ι₁ ≫ h = const x := by
      have h1 : (ι₁ ≫ h) ≫ F = (const x : K ⟶ C) ≫ F := by
        rw [Category.assoc, hx', const_comp]
      exact (cancel_mono F).1 h1
    refine ⟨hx, ?_⟩
    rw [← altSlice.postcomp_app_coconeVertex F h x hx hx'] at hi
    exact (isStronglyInitial_app_iff_of_isIso _ _).1 hi
  · rintro ⟨hx, hi⟩
    refine ⟨ι₁_comp_comp_eq_const F hx, ?_⟩
    rw [← altSlice.postcomp_app_coconeVertex F h x hx]
    exact (isStronglyInitial_app_iff_of_isIso _ _).2 hi

/-- A colimit cocone composed with an isomorphism of simplicial sets is a colimit cocone. -/
theorem IsColimitCocone.comp_iso (e : C ≅ C') {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    (hh : IsColimitCocone h x) : IsColimitCocone (h ≫ e.hom) (e.hom.app _ x) :=
  (isColimitCocone_comp_iso_iff e.hom h x).2 hh

/-- A simplicial set isomorphic to one that admits `K`-indexed colimits admits them. -/
theorem HasColimitsOfShape.of_iso (e : C ≅ C') (H : HasColimitsOfShape K C) :
    HasColimitsOfShape K C' := by
  intro p
  obtain ⟨h, x, h₀, hc⟩ := H (p ≫ e.inv)
  exact ⟨h ≫ e.hom, e.hom.app _ x,
    by rw [← Category.assoc, h₀, Category.assoc, e.inv_hom_id, Category.comp_id],
    hc.comp_iso e⟩

/-- A map that preserves `K`-indexed colimits still preserves them after composition with
isomorphisms of simplicial sets on both sides. -/
theorem PreservesColimitsOfShape.iso_comp_iso {C₁ D D₁ : SSet.{u}} (e : C₁ ≅ C) (e' : D ≅ D₁)
    {F : C ⟶ D} (hF : PreservesColimitsOfShape K F) :
    PreservesColimitsOfShape K (e.hom ≫ F ≫ e'.hom) := by
  intro h x hc
  have h2 := (hF (h ≫ e.hom) (e.hom.app _ x) (hc.comp_iso e)).comp_iso e'
  rw [Category.assoc, Category.assoc] at h2
  exact h2

end InfinityCat

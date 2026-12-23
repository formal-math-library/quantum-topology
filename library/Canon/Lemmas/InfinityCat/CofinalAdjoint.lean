import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.Collage
import Canon.Lemmas.InfinityCat.RightAnodyne
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-!
# Right adjoints are cofinal

The nerve of a functor `G : C ⥤ D` that has a left adjoint is a cofinal map of simplicial
sets.  The proof factors the nerve of `G` through the nerve of the collage of `G`: the nerve of
`C` is a deformation retract of it in the sense of `InfinityCat.isCofinal_of_retraction`, by
the unit of the adjunction, and the retraction onto the nerve of `D` has a section with a
homotopy over the nerve of `D`, so that restriction along it is a homotopy equivalence for
every map to the nerve of `D`.

As a consequence the nerve of a nonempty category with binary coproducts is sifted: its
diagonal functor is right adjoint to the coproduct functor.

## Main results

* `InfinityCat.restrict_comp_precomp_of_section`: restriction along a map with a section and a
  fibrewise homotopy to the identity has a retraction that is a homotopy inverse.
* `InfinityCat.isCofinal_of_factorization`: cofinality of a composite of a deformation retract
  and such a map.
* `InfinityCat.isCofinal_nerveMap_of_adjunction`: the nerve of a right adjoint is cofinal.
* `InfinityCat.isSifted_nerve_of_hasBinaryCoproducts`: the nerve of a nonempty category with
  binary coproducts is sifted.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

section Factorization

variable {S T X B : SSet.{u}}

/-- Let `ρ : T ⟶ B` have a section `i` and a homotopy `K` from `ρ ≫ i` to the identity of `T`
that lies over `B`.  Then, for every `q : X ⟶ B`, composition with `i` is a retraction of the
restriction map `Map_B(B, X) ⟶ Map_B(T, X)` and a homotopy inverse of it. -/
theorem restrict_comp_precomp_of_section (ρ : T ⟶ B) (i : B ⟶ T) (hi : i ≫ ρ = 𝟙 B)
    (K : T ⊗ Δ[1] ⟶ T) (k₀ : ι₀ ≫ K = ρ ≫ i) (k₁ : ι₁ ≫ K = 𝟙 T)
    (hK : K ≫ ρ = fst _ _ ≫ ρ) (q : X ⟶ B) :
    mapOver.restrict ρ q ≫ mapOver.precomp i hi q = 𝟙 _ ∧
      Nonempty (Homotopy (mapOver.precomp i hi q ≫ mapOver.restrict ρ q) (𝟙 _)) := by
  constructor
  · apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_restrict_ev, ← comp_whiskerRight_assoc, hi,
      id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · let N := mapOver ρ q
    let c : T ⊗ (N ⊗ Δ[1]) ⟶ (T ⊗ Δ[1]) ⊗ N :=
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _)) (snd _ _ ≫ fst _ _)
    have hc₀ : (T ◁ (ι₀ : N ⟶ N ⊗ Δ[1])) ≫ c = (ι₀ : T ⟶ T ⊗ Δ[1]) ▷ N := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [c]
      · simp [c]
    have hc₁ : (T ◁ (ι₁ : N ⟶ N ⊗ Δ[1])) ≫ c = (ι₁ : T ⟶ T ⊗ Δ[1]) ▷ N := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [c]
      · simp [c]
    let Ψ : T ⊗ (N ⊗ Δ[1]) ⟶ X := c ≫ (K ▷ N) ≫ mapOver.ev ρ q
    have hΨ : Ψ ≫ q = fst _ _ ≫ ρ := by
      change (c ≫ (K ▷ N) ≫ mapOver.ev ρ q) ≫ q = _
      rw [Category.assoc, Category.assoc, mapOver.ev_comp, whiskerRight_fst_assoc, hK,
        lift_fst_assoc, lift_fst_assoc]
    refine ⟨homotopyMk (mapOver.curry ρ q Ψ hΨ) ?_ ?_⟩
    · apply mapOver.hom_ext
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev]
      change _ ≫ c ≫ (K ▷ N) ≫ mapOver.ev ρ q = _
      rw [reassoc_of% hc₀, ← comp_whiskerRight_assoc, k₀, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, mapOver.whiskerLeft_restrict_ev, whisker_exchange_assoc,
        mapOver.whiskerLeft_precomp_ev, comp_whiskerRight, Category.assoc]
    · apply mapOver.hom_ext
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev]
      change _ ≫ c ≫ (K ▷ N) ≫ mapOver.ev ρ q = _
      rw [reassoc_of% hc₁, ← comp_whiskerRight_assoc, k₁, id_whiskerRight, Category.id_comp,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Cofinality through a cylinder.  Let `p : S ⟶ T` factor as `j : S ⟶ M` followed by
`ρ : M ⟶ T`, where `j` has a retraction `r` with a homotopy from the identity of `M` to `r ≫ j`
that is stationary on `S`, and `ρ` has a section `i` with a homotopy from `ρ ≫ i` to the
identity of `M` that lies over `T`.  Then `p` is cofinal. -/
theorem isCofinal_of_factorization (p : S ⟶ T) {M : SSet.{u}} (j : S ⟶ M) (ρ : M ⟶ T)
    (hp : j ≫ ρ = p) (r : M ⟶ S) (hr : j ≫ r = 𝟙 S) (H : M ⊗ Δ[1] ⟶ M) (h₀ : ι₀ ≫ H = 𝟙 M)
    (h₁ : ι₁ ≫ H = r ≫ j) (hH : (j ▷ Δ[1]) ≫ H = fst _ _ ≫ j) (i : T ⟶ M) (hi : i ≫ ρ = 𝟙 T)
    (K : M ⊗ Δ[1] ⟶ M) (k₀ : ι₀ ≫ K = ρ ≫ i) (k₁ : ι₁ ≫ K = 𝟙 M)
    (hK : K ≫ ρ = fst _ _ ≫ ρ) : IsCofinal p := by
  subst hp
  intro X q hq
  obtain ⟨e₁, ⟨w₁⟩⟩ := restrict_comp_precomp_of_section ρ i hi K k₀ k₁ hK q
  obtain ⟨g₂, e₂, ⟨w₂⟩⟩ := exists_section_of_hasLiftingProperty_boundary _
    (hasLiftingProperty_boundary_precomp hq j (rfl : j ≫ ρ = j ≫ ρ) r hr H h₀ h₁ hH)
  rw [← mapOver.restrict_comp_precomp]
  refine ⟨g₂ ≫ mapOver.precomp i hi q,
    ⟨homotopyMk ((mapOver.restrict ρ q ▷ Δ[1]) ≫ w₂.h ≫ mapOver.precomp i hi q) ?_ ?_⟩,
    ⟨homotopyMk ((g₂ ▷ Δ[1]) ≫ w₁.h ≫ mapOver.precomp j rfl q) ?_ ?_⟩⟩
  · rw [ι₀_comp_assoc, w₂.h₀_assoc, Category.assoc, Category.assoc]
  · rw [ι₁_comp_assoc, w₂.h₁_assoc, Category.id_comp, e₁]
  · rw [ι₀_comp_assoc, w₁.h₀_assoc, Category.assoc, Category.assoc]
  · rw [ι₁_comp_assoc, w₁.h₁_assoc, Category.id_comp, e₂]

end Factorization

section NerveHomotopy

variable {J J' D D' : Type u} [Category.{v} J] [Category.{v} J'] [Category.{v} D]
  [Category.{v} D']

/-- The functor of an identity natural transformation is the second projection followed by
the functor. -/
lemma transformationFunctor_id (F : J ⥤ D) :
    transformationFunctor (𝟙 F) = CategoryTheory.Prod.snd (Fin 2) J ⋙ F := by
  have h : ComposableArrows.mk₁ (𝟙 F) = (Functor.const (Fin 2)).obj F :=
    ComposableArrows.ext₁ rfl rfl (by
      change 𝟙 F = 𝟙 F ≫ 𝟙 F ≫ 𝟙 F
      rw [Category.id_comp, Category.id_comp])
  unfold transformationFunctor
  rw [h]
  exact Functor.hext (fun _ ↦ rfl) (fun X Y f ↦ heq_of_eq (Category.id_comp (F.map f.2)))

/-- The functor of a natural transformation, restricted along a functor `A`, is the functor of
the whiskering of the transformation by `A`. -/
lemma prod_comp_transformationFunctor (A : J' ⥤ J) {F F' : J ⥤ D} (α : F ⟶ F') :
    (𝟭 (Fin 2)).prod A ⋙ transformationFunctor α =
      transformationFunctor (Functor.whiskerLeft A α) := by
  have h : ComposableArrows.mk₁ (Functor.whiskerLeft A α) =
      ComposableArrows.mk₁ α ⋙ (Functor.whiskeringLeft J' J D).obj A :=
    ComposableArrows.ext₁ rfl rfl (by
      change A.whiskerLeft α = 𝟙 _ ≫ A.whiskerLeft α ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id])
  unfold transformationFunctor
  rw [h]
  rfl

/-- The functor of a natural transformation, followed by a functor `B`, is the functor of the
whiskering of the transformation by `B`. -/
lemma transformationFunctor_comp {F F' : J ⥤ D} (α : F ⟶ F') (B : D ⥤ D') :
    transformationFunctor α ⋙ B = transformationFunctor (Functor.whiskerRight α B) := by
  have h : ComposableArrows.mk₁ (Functor.whiskerRight α B) =
      ComposableArrows.mk₁ α ⋙ (Functor.whiskeringRight J D D').obj B :=
    ComposableArrows.ext₁ rfl rfl (by
      change Functor.whiskerRight α B = 𝟙 _ ≫ Functor.whiskerRight α B ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id])
  unfold transformationFunctor
  rw [h]
  exact Functor.hext (fun _ ↦ rfl) (fun X Y f ↦ heq_of_eq (B.map_comp _ _))

/-- The map of an identity natural transformation is the projection followed by the nerve. -/
lemma nerveHomotopy_id (F : J ⥤ D) : nerveHomotopy (𝟙 F) = fst _ _ ≫ nerveMap F := by
  ext n σt
  exact congrArg (fun Φ ↦ Functor.prod'
    (SimplexCategory.toCat.map (stdSimplex.objEquiv σt.2)).toFunctor σt.1 ⋙ Φ)
    (transformationFunctor_id F)

/-- The map of a natural transformation, restricted along the nerve of a functor `A`, is the
map of the whiskering of the transformation by `A`. -/
lemma whiskerRight_nerveMap_comp_nerveHomotopy (A : J' ⥤ J) {F F' : J ⥤ D} (α : F ⟶ F') :
    (nerveMap A ▷ Δ[1]) ≫ nerveHomotopy α = nerveHomotopy (Functor.whiskerLeft A α) := by
  ext n σt
  exact congrArg (fun Φ ↦ Functor.prod'
    (SimplexCategory.toCat.map (stdSimplex.objEquiv σt.2)).toFunctor σt.1 ⋙ Φ)
    (prod_comp_transformationFunctor A α)

/-- The map of a natural transformation, followed by the nerve of a functor `B`, is the map of
the whiskering of the transformation by `B`. -/
lemma nerveHomotopy_comp_nerveMap_eq_whiskerRight {F F' : J ⥤ D} (α : F ⟶ F') (B : D ⥤ D') :
    nerveHomotopy α ≫ nerveMap B = nerveHomotopy (Functor.whiskerRight α B) := by
  ext n σt
  exact congrArg (fun Φ ↦ Functor.prod'
    (SimplexCategory.toCat.map (stdSimplex.objEquiv σt.2)).toFunctor σt.1 ⋙ Φ)
    (transformationFunctor_comp α B)

end NerveHomotopy

section Adjunction

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- The nerve of a product of two categories is the product of their nerves. -/
def nerveProdIso (C D : Type u) [Category.{v} C] [Category.{v} D] :
    nerve (C × D) ≅ nerve C ⊗ nerve D where
  hom := lift (nerveMap (CategoryTheory.Prod.fst C D)) (nerveMap (CategoryTheory.Prod.snd C D))
  inv :=
    { app := fun _ ↦ ↾fun xy ↦ Functor.prod' xy.1 xy.2
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The nerve of a functor that has a left adjoint, followed by an isomorphism, is cofinal. -/
theorem isCofinal_nerveMap_comp_iso_of_adjunction {L : D ⥤ C} {G : C ⥤ D} (adj : L ⊣ G)
    {T : SSet.{max u v}} (e : nerve D ≅ T) : IsCofinal (nerveMap G ≫ e.hom) := by
  refine isCofinal_of_factorization (nerveMap G ≫ e.hom) (nerveMap (Collage.inr G))
    (nerveMap (Collage.retraction G) ≫ e.hom) rfl (nerveMap (Collage.reflection adj)) rfl
    (nerveHomotopy (Collage.unit adj)) (ι₀_nerveHomotopy _) (ι₁_nerveHomotopy _) ?_
    (e.inv ≫ nerveMap (Collage.inl G)) ?_ (nerveHomotopy (Collage.counit G)) ?_
    (ι₁_nerveHomotopy _) ?_
  · rw [whiskerRight_nerveMap_comp_nerveHomotopy, Collage.whiskerLeft_inr_unit]
    exact nerveHomotopy_id _
  · rw [Category.assoc, ← Category.assoc (nerveMap (Collage.inl G))]
    exact (congrArg (e.inv ≫ ·) (Category.id_comp e.hom)).trans e.inv_hom_id
  · rw [ι₀_nerveHomotopy, Category.assoc, e.hom_inv_id_assoc]
    rfl
  · rw [← Category.assoc, nerveHomotopy_comp_nerveMap_eq_whiskerRight,
      Collage.whiskerRight_counit_retraction]
    exact congrArg (· ≫ e.hom) (nerveHomotopy_id _)

/-- The nerve of a functor that has a left adjoint is cofinal. -/
theorem isCofinal_nerveMap_of_adjunction {L : D ⥤ C} {G : C ⥤ D} (adj : L ⊣ G) :
    IsCofinal (nerveMap G) := by
  have h := isCofinal_nerveMap_comp_iso_of_adjunction adj (Iso.refl (nerve D))
  rwa [Iso.refl_hom, Category.comp_id] at h

/-- The nerve of a nonempty category whose diagonal functor has a left adjoint is sifted. -/
theorem isSifted_nerve_of_adjunction_diag [Nonempty C] {L : C × C ⥤ C}
    (adj : L ⊣ Functor.diag C) : IsSifted (nerve C) :=
  ⟨⟨nerveEquiv.symm (Classical.arbitrary C)⟩,
    isCofinal_nerveMap_comp_iso_of_adjunction adj (nerveProdIso C C)⟩

/-- In a category with binary coproducts, the coproduct functor `C × C ⥤ C`. -/
noncomputable def coprodFunctor (C : Type u) [Category.{v} C] [HasBinaryCoproducts C] :
    C × C ⥤ C where
  obj X := X.1 ⨿ X.2
  map f := coprod.map f.1 f.2

/-- In a category with binary coproducts, the coproduct functor is left adjoint to the
diagonal functor. -/
noncomputable def coprodAdjunction (C : Type u) [Category.{v} C] [HasBinaryCoproducts C] :
    coprodFunctor C ⊣ Functor.diag C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun f ↦ (coprod.inl ≫ f, coprod.inr ≫ f)
          invFun := fun g ↦ coprod.desc g.1 g.2
          left_inv := fun _ ↦ coprod.hom_ext (coprod.inl_desc _ _) (coprod.inr_desc _ _)
          right_inv := fun _ ↦ Prod.ext (coprod.inl_desc _ _) (coprod.inr_desc _ _) }
      homEquiv_naturality_left_symm := fun _ _ ↦ (coprod.map_desc _ _ _ _).symm
      homEquiv_naturality_right := fun _ _ ↦
        Prod.ext (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm }

/-- The nerve of a nonempty category with binary coproducts is sifted. -/
theorem isSifted_nerve_of_hasBinaryCoproducts (C : Type u) [Category.{v} C] [Nonempty C]
    [HasBinaryCoproducts C] : IsSifted (nerve C) :=
  isSifted_nerve_of_adjunction_diag (coprodAdjunction C)

end Adjunction

end InfinityCat

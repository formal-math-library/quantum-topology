import Canon.Lemmas.InfinityCat.AdjunctionTranspose
import Canon.Lemmas.InfinityCat.MappingSpaceInvertible
import Canon.Lemmas.InfinityCat.TerminalObject

/-!
# Composition of mapping spaces with edges, on classes

The class of a map into a mapping space of a quasicategory is a morphism of the homotopy category
of maps.  A functor acts on these classes, edges act on them by composition on either side, and a
map of mapping spaces given by triangles with a constant first side is composition with that side.
Composition with invertible edges on both sides is a homotopy equivalence of mapping spaces.

## Main definitions and results

* `InfinityCat.MapEdge.postcompHom`: the action of a functor on classes.
* `InfinityCat.MapSpace.exists_conjugation`,
  `InfinityCat.MapSpace.isHomotopyEquivalence_of_conjugation`: composition with two edges.
* `InfinityCat.MapSpace.cls_comp_of_triangle`: maps of mapping spaces given by triangles.
* `InfinityCat.MapSpace.nonempty_compStruct_of_constCls_eq`: classes over the point.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  SimplicialCategory

noncomputable section

namespace InfinityCat

variable {C D K : SSet.{u}}

namespace MapEdge

/-- A map, as an object of the homotopy category of maps. -/
abbrev mapObj (f : K ⟶ C) : ((truncation 2).obj (sHom K C)).HomotopyCategory :=
  Truncated.HomotopyCategory.mk (mapVertex f)

/-- The image of a class under a functor, the images of the ends being named. -/
def postcompHom (F : C ⟶ D) {f g : K ⟶ C} {f' g' : K ⟶ D} (hf : f ≫ F = f') (hg : g ≫ F = g')
    (m : mapObj f ⟶ mapObj g) : mapObj f' ⟶ mapObj g' :=
  eqToHom (congrArg mapObj hf.symm) ≫
    (Truncated.mapHomotopyCategory ((truncation 2).map (MappingClass.postcomp F))).map m ≫
      eqToHom (congrArg mapObj hg)

/-- With the canonical names of the ends it is the functor of homotopy categories. -/
theorem postcompHom_rfl (F : C ⟶ D) {f g : K ⟶ C} (m : mapObj f ⟶ mapObj g) :
    postcompHom F rfl rfl m =
      (Truncated.mapHomotopyCategory ((truncation 2).map (MappingClass.postcomp F))).map m :=
  (Category.id_comp _).trans (Category.comp_id _)

/-- The image of the class of a homotopy is the class of its image. -/
theorem postcompHom_cls (F : C ⟶ D) {f g : K ⟶ C} {f' g' : K ⟶ D} (hf : f ≫ F = f')
    (hg : g ≫ F = g') (h : K ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) :
    postcompHom F hf hg (cls h h₀ h₁) = cls (h ≫ F) (by rw [← Category.assoc, h₀, hf])
      (by rw [← Category.assoc, h₁, hg]) := by
  subst hf hg
  exact postcompHom_rfl F _

/-- The action of a functor respects composites. -/
theorem postcompHom_comp (F : C ⟶ D) {f g h : K ⟶ C} {f' g' h' : K ⟶ D} (hf : f ≫ F = f')
    (hg : g ≫ F = g') (hh : h ≫ F = h') (m : mapObj f ⟶ mapObj g) (n : mapObj g ⟶ mapObj h) :
    postcompHom F hf hh (m ≫ n) = postcompHom F hf hg m ≫ postcompHom F hg hh n := by
  subst hf hg hh
  rw [postcompHom_rfl, postcompHom_rfl, postcompHom_rfl]
  exact (Truncated.mapHomotopyCategory ((truncation 2).map (MappingClass.postcomp F))).map_comp m n

/-- The image of the constant class of an edge is that of its image. -/
theorem postcompHom_constCls (F : C ⟶ D) {x y : C _⦋0⦌} {x' y' : D _⦋0⦌} (hx : F.app _ x = x')
    (hy : F.app _ y = y') (e : Edge x y) (e' : Edge x' y') (he : F.app _ e.edge = e'.edge) :
    postcompHom F ((const_comp x F).trans (congrArg SSet.const hx))
        ((const_comp y F).trans (congrArg SSet.const hy)) (constCls K e) = constCls K e' := by
  rw [constCls, postcompHom_cls]
  refine cls_congr ?_
  rw [constEdge, constEdge, Category.assoc, ← he]
  refine congrArg (snd K Δ[1] ≫ ·) (SSet.yonedaEquiv.injective ?_)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end MapEdge

namespace MapSpace

variable {x y : C _⦋0⦌}

/-- The family of a map into a mapping space is its family of arrows. -/
theorem family_eq_arrows (g : K ⟶ SSet.mapSpace C x y) :
    family g = (β_ K Δ[1]).hom ≫ mapSpace.arrows g := by
  rw [family_eq, mapSpace.arrows, MonoidalClosed.uncurry_eq, toArrows]
  ext m p
  rfl

/-- A map of mapping spaces given by triangles with a constant first side composes classes, after
the functor that gives the second sides, with that side. -/
theorem cls_comp_of_triangle [Quasicategory D] {x₀ x₁ y₁ : D _⦋0⦌} (h : C ⟶ D)
    (hx : h.app _ x = x₁) (hy : h.app _ y = y₁) (e : Edge x₀ x₁)
    (φ : SSet.mapSpace C x y ⟶ SSet.mapSpace D x₀ y₁) (s : Δ[2] ⊗ SSet.mapSpace C x y ⟶ D)
    (h₂ : stdSimplex.δ 2 ▷ _ ≫ s = fst _ _ ≫ SSet.yonedaEquiv.symm e.edge)
    (h₀ : stdSimplex.δ 0 ▷ _ ≫ s = mapSpace.arrows (𝟙 _) ≫ h)
    (h₁ : stdSimplex.δ 1 ▷ _ ≫ s = mapSpace.arrows φ) (g : K ⟶ SSet.mapSpace C x y) :
    cls (g ≫ φ) = constCls K e ≫ MapEdge.cls (f := SSet.const x₁) (g := SSet.const y₁)
      (family g ≫ h) (by rw [ι₀_family_assoc, const_comp, hx])
      (by rw [ι₁_family_assoc, const_comp, hy]) := by
  refine ((MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
    ⟨(β_ K Δ[2]).hom ≫ Δ[2] ◁ g ≫ s, ?_, ?_, ?_⟩).symm
  · rw [BraidedCategory.braiding_naturality_right_assoc, ← whisker_exchange_assoc, h₂,
      whiskerLeft_fst_assoc, braiding_hom_fst_assoc]
    rfl
  · rw [BraidedCategory.braiding_naturality_right_assoc, ← whisker_exchange_assoc, h₀,
      ← Category.assoc (Δ[1] ◁ g), ← mapSpace.arrows_comp, Category.comp_id, family_eq_arrows,
      Category.assoc]
  · rw [BraidedCategory.braiding_naturality_right_assoc, ← whisker_exchange_assoc, h₁,
      family_eq_arrows, ← mapSpace.arrows_comp]

variable [Quasicategory C] {x' y' : C _⦋0⦌}

/-- Composition with two edges is a map of mapping spaces. -/
theorem exists_conjugation (α : Edge x' x) (β : Edge y y') :
    ∃ κ : SSet.mapSpace C x y ⟶ SSet.mapSpace C x' y', ∀ (K : SSet.{u})
      (g : K ⟶ SSet.mapSpace C x y), cls (g ≫ κ) = constCls K α ≫ cls g ≫ constCls K β := by
  let M := SSet.mapSpace C x y
  obtain ⟨h, h₀, h₁, hh⟩ := MapEdge.exists_cls_eq (constCls M α ≫ cls (𝟙 M) ≫ constCls M β)
  obtain ⟨κ, rfl⟩ := exists_family_eq h h₀ h₁
  refine ⟨κ, fun K g => ?_⟩
  obtain ⟨k, k₀, k₁, hk⟩ := MapEdge.exists_cls_eq (cls (𝟙 M) ≫ constCls M β)
  have e₁ := MapEdge.cls_comp_precomp g hk.symm
  have e₂ := MapEdge.cls_comp_precomp g ((congrArg (constCls M α ≫ ·) hk).trans hh.symm)
  refine Eq.trans ?_ (e₂.symm.trans (congrArg (constCls K α ≫ ·) (e₁.symm.trans ?_)))
  · exact MapEdge.cls_congr (family_comp g κ)
  · exact congrArg (· ≫ constCls K β) (MapEdge.cls_congr (by rw [← family_comp, Category.comp_id]))

/-- Composition with two invertible edges is a homotopy equivalence of mapping spaces. -/
theorem isHomotopyEquivalence_of_conjugation {α : Edge x' x} {β : Edge y y'}
    (hα : IsInvertibleEdge α) (hβ : IsInvertibleEdge β)
    {κ : SSet.mapSpace C x y ⟶ SSet.mapSpace C x' y'} (hκ : ∀ (K : SSet.{u})
      (g : K ⟶ SSet.mapSpace C x y), cls (g ≫ κ) = constCls K α ≫ cls g ≫ constCls K β) :
    InfinityFoundations.IsHomotopyEquivalence κ := by
  refine isHomotopyEquivalence_of_homotopy κ (fun K g g' hg => ?_) fun K k => ?_
  · have := MappingClass.isIso_constCls K hα
    have := MappingClass.isIso_constCls K hβ
    refine (nonempty_homotopy_iff g g').2 ?_
    have e := (nonempty_homotopy_iff _ _).1 hg
    rw [hκ, hκ] at e
    exact (cancel_mono (constCls K β)).1 ((cancel_epi (constCls K α)).1 e)
  · have := MappingClass.isIso_constCls K hα
    have := MappingClass.isIso_constCls K hβ
    obtain ⟨h, h₀, h₁, hh⟩ :=
      MapEdge.exists_cls_eq (inv (constCls K α) ≫ cls k ≫ inv (constCls K β))
    obtain ⟨g, rfl⟩ := exists_family_eq h h₀ h₁
    refine ⟨g, (nonempty_homotopy_iff _ _).2 ?_⟩
    rw [hκ, show cls g = _ from hh]
    simp

/-- The class of a point of a mapping space is that of its edge. -/
theorem cls_eq_constCls_edge (g : (Δ[0] : SSet.{u}) ⟶ SSet.mapSpace C x y) :
    cls g = constCls Δ[0] (mapSpace.edge g) := by
  refine MapEdge.cls_congr ?_
  have h : (β_ (Δ[0] : SSet.{u}) Δ[1]).hom =
      snd _ _ ≫ lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [family_eq_arrows, h, Category.assoc]
  exact congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv.symm_apply_apply _).symm

/-- Edges whose constant classes over the point compose are the sides of a triangle. -/
theorem nonempty_compStruct_of_constCls_eq {z : C _⦋0⦌} {e : Edge x y} {e' : Edge y z}
    {v : Edge x z} (h : constCls (Δ[0] : SSet.{u}) e ≫ constCls Δ[0] e' = constCls Δ[0] v) :
    Nonempty (Edge.CompStruct e e' v) := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 h
  let k : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component
    (a₀ := ι₀_constEdge e) (a₁ := ι₁_constEdge e) (b₀ := ι₀_constEdge e') (b₁ := ι₁_constEdge e')
    (c₀ := ι₀_constEdge v) (c₁ := ι₁_constEdge v) h₂ h₀ h₁ k
  exact ⟨Edge.CompStruct.mk s.simplex (s.d₂.trans (component_constEdge_edge e k))
    (s.d₀.trans (component_constEdge_edge e' k)) (s.d₁.trans (component_constEdge_edge v k))⟩

end MapSpace

end InfinityCat

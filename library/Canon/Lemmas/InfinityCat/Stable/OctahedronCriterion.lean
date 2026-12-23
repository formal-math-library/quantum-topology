import Mathlib.CategoryTheory.Triangulated.Triangulated

/-!
# Octahedra from functorial triangles

Let `T` send the objects of a category, thought of as arrows, functorially to distinguished
triangles.  Suppose every object `x` has a natural map `ρ x` to an object `B x` whose triangle
starts at zero and whose second object is the third one of the triangle of `x`, in such a way
that the second map of `T x` is the one induced by `ρ x`.  Then the third component of `T (ρ x)`
is determined, and composable maps of arrows `f ⟶ h ⟶ g` extend to an octahedron as soon as
`h ⟶ g` composed with a map `g ⟶ a`, invertible on third objects, factors through `ρ h`, the
arrow `a` being the map of the third objects of `f` and `h`.

## Main results

* `InfinityCat.hom₃_map_unit`: the third component of the unit.
* `InfinityCat.exists_octahedron_of_functorial`: the octahedron.
-/

universe v u v' u'

open CategoryTheory Limits Pretriangulated Triangulated

namespace InfinityCat

variable {P : Type u'} [Category.{v'} P] {D : Type u} [Category.{v} D] [HasZeroObject D]
  [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (T : P ⥤ Triangle D) (hT : ∀ x, T.obj x ∈ distTriang D) (B : P ⥤ P) (ρ : 𝟭 P ⟶ B)
  (ψ : ∀ x, (T.obj (B.obj x)).obj₂ ≅ (T.obj x).obj₃)
  (hψ : ∀ {x y : P} (m : x ⟶ y),
    (T.map (B.map m)).hom₂ ≫ (ψ y).hom = (ψ x).hom ≫ (T.map m).hom₃)
  (hρ : ∀ x, (T.obj x).mor₂ = (T.map (ρ.app x)).hom₂ ≫ (ψ x).hom)
  (hB : ∀ x, IsIso (B.map (ρ.app x))) (hzero : ∀ x, IsZero (T.obj (B.obj x)).obj₁)

include hT hψ hρ hB hzero

/-- The third component of the unit is the second map of the triangle of its target. -/
theorem hom₃_map_unit (x : P) :
    (ψ x).hom ≫ (T.map (ρ.app x)).hom₃ = (T.obj (B.obj x)).mor₂ := by
  have nat : ∀ {a b : P} (m : a ⟶ b), m ≫ ρ.app b = ρ.app a ≫ B.map m := fun m => ρ.naturality m
  have := hB x
  have h₁ : B.map (B.map (ρ.app x)) = B.map (ρ.app (B.obj x)) := by
    rw [← cancel_epi (B.map (ρ.app x)), ← B.map_comp, ← B.map_comp]
    exact congrArg B.map (nat (ρ.app x)).symm
  have h₂ : B.map (ρ.app x) ≫ ρ.app (B.obj (B.obj x)) =
      ρ.app (B.obj x) ≫ ρ.app (B.obj (B.obj x)) :=
    (nat _).trans ((congrArg (_ ≫ ·) h₁).trans (nat _).symm)
  have : IsIso (T.map (ρ.app (B.obj (B.obj x)))).hom₂ := by
    have := (Triangle.isZero₁_iff_isIso₂ _ (hT (B.obj (B.obj x)))).1 (hzero _)
    rw [hρ] at this
    exact IsIso.of_isIso_comp_right _ (ψ _).hom
  have h₃ : (T.map (B.map (ρ.app x))).hom₂ = (T.map (ρ.app (B.obj x))).hom₂ := by
    rw [← cancel_mono (T.map (ρ.app (B.obj (B.obj x)))).hom₂, ← comp_hom₂, ← comp_hom₂,
      ← T.map_comp, ← T.map_comp, h₂]
  rw [hρ, ← h₃, hψ]
  rfl

/-- **The octahedron of two composable maps of arrows.** -/
theorem exists_octahedron_of_functorial {f h g a : P} (p₁ : f ⟶ h) (p₃ : h ⟶ g) (q : g ⟶ a)
    (t : B.obj h ⟶ a) (φ : (T.obj f).obj₂ ≅ (T.obj g).obj₁)
    (μ : (T.obj f).obj₃ ≅ (T.obj a).obj₁)
    (hp₁ : IsIso (T.map p₁).hom₁) (hp₃ : IsIso (T.map p₃).hom₂) (ht : IsIso (T.map t).hom₂)
    (hq : IsIso (T.map q).hom₃)
    (h₁ : (T.map p₁).hom₁ ≫ (T.map p₃).hom₁ = (T.obj f).mor₁ ≫ φ.hom)
    (h₂ : (T.map p₁).hom₂ ≫ (T.map p₃).hom₂ = φ.hom ≫ (T.obj g).mor₁)
    (h₃ : φ.hom ≫ (T.map q).hom₁ = (T.obj f).mor₂ ≫ μ.hom)
    (h₄ : μ.hom ≫ (T.obj a).mor₁ = (T.map p₁).hom₃ ≫ (ψ h).inv ≫ (T.map t).hom₂)
    (hrel : p₃ ≫ q = ρ.app h ≫ t) :
    ∃ (Z₁₂ Z₂₃ Z₁₃ : D) (v₁₂ : (T.obj f).obj₂ ⟶ Z₁₂) (w₁₂ : Z₁₂ ⟶ (T.obj f).obj₁⟦(1 : ℤ)⟧)
      (h₁₂ : Triangle.mk (T.obj f).mor₁ v₁₂ w₁₂ ∈ distTriang D)
      (v₂₃ : (T.obj g).obj₂ ⟶ Z₂₃) (w₂₃ : Z₂₃ ⟶ (T.obj f).obj₂⟦(1 : ℤ)⟧)
      (h₂₃ : Triangle.mk (φ.hom ≫ (T.obj g).mor₁) v₂₃ w₂₃ ∈ distTriang D)
      (v₁₃ : (T.obj g).obj₂ ⟶ Z₁₃) (w₁₃ : Z₁₃ ⟶ (T.obj f).obj₁⟦(1 : ℤ)⟧)
      (h₁₃ : Triangle.mk ((T.obj f).mor₁ ≫ φ.hom ≫ (T.obj g).mor₁) v₁₃ w₁₃ ∈ distTriang D),
      Nonempty (Octahedron rfl h₁₂ h₂₃ h₁₃) := by
  have e₁₃ : (T.obj f).mor₁ ≫ φ.hom ≫ (T.obj g).mor₁ =
      (T.map p₁).hom₁ ≫ (T.obj h).mor₁ ≫ (T.map p₃).hom₂ := by
    rw [← reassoc_of% h₁, (T.map p₃).comm₁]
  have h₂₃ : Triangle.mk (φ.hom ≫ (T.obj g).mor₁) (T.obj g).mor₂
      ((T.obj g).mor₃ ≫ (shiftFunctor D (1 : ℤ)).map φ.inv) ∈ distTriang D :=
    isomorphic_distinguished _ (hT g) _ (Triangle.isoMk _ _ φ (Iso.refl _) (Iso.refl _)
      (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) ?_)
  rotate_left
  · refine ((Category.assoc _ _ _).trans ?_).trans (Category.id_comp _).symm
    change (T.obj g).mor₃ ≫ φ.inv⟦(1 : ℤ)⟧' ≫ φ.hom⟦(1 : ℤ)⟧' = _
    rw [← Functor.map_comp, Iso.inv_hom_id]
    exact (congrArg ((T.obj g).mor₃ ≫ ·) ((shiftFunctor D (1 : ℤ)).map_id _)).trans
      (Category.comp_id _)
  have := hp₁; have := hp₃; have := ht; have := hq
  have h₁₃ : Triangle.mk ((T.obj f).mor₁ ≫ φ.hom ≫ (T.obj g).mor₁)
      (inv (T.map p₃).hom₂ ≫ (T.obj h).mor₂)
      ((T.obj h).mor₃ ≫ (shiftFunctor D (1 : ℤ)).map (inv (T.map p₁).hom₁)) ∈
        distTriang D :=
    isomorphic_distinguished _ (hT h) _ (Triangle.isoMk _ _ (@asIso _ _ _ _ _ hp₁)
      (asIso (T.map p₃).hom₂).symm (Iso.refl _) ?_ (Category.comp_id _) ?_)
  rotate_left
  · change ((T.obj f).mor₁ ≫ φ.hom ≫ (T.obj g).mor₁) ≫ inv (T.map p₃).hom₂ =
      (T.map p₁).hom₁ ≫ (T.obj h).mor₁
    rw [IsIso.comp_inv_eq, e₁₃, Category.assoc]
  · refine ((Category.assoc _ _ _).trans ?_).trans (Category.id_comp _).symm
    change (T.obj h).mor₃ ≫ (inv (T.map p₁).hom₁)⟦(1 : ℤ)⟧' ≫ (T.map p₁).hom₁⟦(1 : ℤ)⟧' = _
    rw [← Functor.map_comp, IsIso.inv_hom_id]
    exact (congrArg ((T.obj h).mor₃ ≫ ·) ((shiftFunctor D (1 : ℤ)).map_id _)).trans
      (Category.comp_id _)
  refine ⟨_, _, _, _, _, hT f, _, _, h₂₃, _, _, h₁₃,
    ⟨⟨(T.map p₁).hom₃, (T.map p₃).hom₃, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · rw [(T.map p₁).comm₂, Category.assoc, ← cancel_epi φ.inv, Iso.inv_hom_id_assoc,
      ← Category.assoc φ.inv]
    have e : φ.inv ≫ (T.map p₁).hom₂ = (T.obj g).mor₁ ≫ inv (T.map p₃).hom₂ := by
      rw [IsIso.eq_comp_inv, Category.assoc, h₂, Iso.inv_hom_id_assoc]
    rw [e, Category.assoc]
  · rw [← reassoc_of% (T.map p₁).comm₃, ← Functor.map_comp, IsIso.hom_inv_id]
    exact (congrArg ((T.obj f).mor₃ ≫ ·) ((shiftFunctor D (1 : ℤ)).map_id _)).trans
      (Category.comp_id _)
  · rw [Category.assoc, (T.map p₃).comm₂, IsIso.inv_hom_id_assoc]
  · have e : inv (T.map p₁).hom₁ ≫ (T.obj f).mor₁ = (T.map p₃).hom₁ ≫ φ.inv := by
      rw [IsIso.inv_comp_eq, ← Category.assoc, h₁, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [Category.assoc, ← Functor.map_comp, e, Functor.map_comp,
      reassoc_of% (T.map p₃).comm₃]
  · refine isomorphic_distinguished _ (hT a) _ (Triangle.isoMk _ _ μ
      ((ψ h).symm ≪≫ asIso (T.map t).hom₂) (@asIso _ _ _ _ _ hq) ?_ ?_ ?_)
    · change (T.map p₁).hom₃ ≫ (ψ h).inv ≫ (T.map t).hom₂ = μ.hom ≫ (T.obj a).mor₁
      rw [h₄]
    · change (T.map p₃).hom₃ ≫ (T.map q).hom₃ =
        ((ψ h).inv ≫ (T.map t).hom₂) ≫ (T.obj a).mor₂
      have hb := hom₃_map_unit T hT B ρ ψ hψ hρ hB hzero h
      rw [Category.assoc, ← (T.map t).comm₂, ← hb, Category.assoc, Iso.inv_hom_id_assoc,
        ← comp_hom₃, ← comp_hom₃, ← T.map_comp, ← T.map_comp, hrel]
    · change (((T.obj g).mor₃ ≫ (shiftFunctor D (1 : ℤ)).map φ.inv) ≫
          (shiftFunctor D (1 : ℤ)).map (T.obj f).mor₂) ≫ μ.hom⟦(1 : ℤ)⟧' =
        (T.map q).hom₃ ≫ (T.obj a).mor₃
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← h₃,
        Iso.inv_hom_id_assoc, (T.map q).comm₃]

end InfinityCat

import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Powers of a simplicial set by the vertices of a simplex

The power `(vertexPower.obj a).obj A` of a simplicial set `A` by the set of vertices of a simplex
has projections to `A` and receives a map from every family of maps to `A`. Consequently powers
of Kan complexes are Kan complexes, the power functor respects simplicial homotopy, and powers
of weak homotopy equivalences between Kan complexes are weak homotopy equivalences.

The last section records the projection of a homotopy fibre product along a weak homotopy
equivalence of Kan complexes.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite

namespace HigherCat

variable (a : SimplexCategoryᵒᵖ) {K L A B : SSet.{u}}

/-- The projection of the power of `A` by the vertices of `a` to `A` at the vertex `v`. -/
def vertexPower.π (A : SSet.{u}) (v : Fin (a.unop.len + 1)) : (vertexPower.obj a).obj A ⟶ A where
  app d := ↾fun s => s v

/-- The map into the power of `A` by the vertices of `a` with given components. -/
def vertexPower.lift (g : Fin (a.unop.len + 1) → (K ⟶ A)) : K ⟶ (vertexPower.obj a).obj A where
  app d := ↾fun x v => (g v).app d x
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => funext fun v => ?_
    exact congrArg (fun t => (ConcreteCategory.hom t) x) ((g v).naturality θ)

variable {a}

/-- The components of the map into a power with given components. -/
theorem vertexPower.lift_π (g : Fin (a.unop.len + 1) → (K ⟶ A)) (v : Fin (a.unop.len + 1)) :
    vertexPower.lift a g ≫ vertexPower.π a A v = g v :=
  rfl

/-- Two maps into a power with the same components are equal. -/
theorem vertexPower.hom_ext {φ ψ : K ⟶ (vertexPower.obj a).obj A}
    (h : ∀ v, φ ≫ vertexPower.π a A v = ψ ≫ vertexPower.π a A v) : φ = ψ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => funext fun v => ?_)
  exact congrArg (fun t => (ConcreteCategory.hom (t.app d)) x) (h v)

/-- The components of the power of a map. -/
theorem vertexPower.map_π (φ : A ⟶ B) (v : Fin (a.unop.len + 1)) :
    (vertexPower.obj a).map φ ≫ vertexPower.π a B v = vertexPower.π a A v ≫ φ :=
  rfl

/-- A map followed by the map into a power with given components. -/
theorem vertexPower.comp_lift (k : L ⟶ K) (g : Fin (a.unop.len + 1) → (K ⟶ A)) :
    k ≫ vertexPower.lift a g = vertexPower.lift a fun v => k ≫ g v :=
  rfl

/-- The power of a map has the projections followed by the map as components. -/
theorem vertexPower.lift_π_comp (φ : A ⟶ B) :
    vertexPower.lift a (fun v => vertexPower.π a A v ≫ φ) = (vertexPower.obj a).map φ :=
  rfl

/-- A power of a Kan complex by the vertices of a simplex is a Kan complex: horns are filled
component by component. -/
theorem kanComplex_vertexPower (a : SimplexCategoryᵒᵖ) (A : SSet.{u}) [SSet.KanComplex A] :
    SSet.KanComplex ((vertexPower.obj a).obj A) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  have hc : ∀ v, SSet.horn.IsCompatible (fun j hj => f j hj ≫ vertexPower.π a A v) := by
    intro v
    obtain _ | n := n
    · trivial
    · rw [SSet.horn.isCompatible_iff] at hf ⊢
      intro j k hj hk hjk
      rw [← Category.assoc, ← Category.assoc, hf j k hj hk hjk]
  choose φ hφ using fun v => (hc v).exists_lift_of_kanComplex
  refine ⟨vertexPower.lift a φ, fun j hj => vertexPower.hom_ext fun v => ?_⟩
  rw [Category.assoc, vertexPower.lift_π]
  exact hφ v j hj

/-- The power functor respects simplicial homotopy: a homotopy between `φ` and `ψ` gives one
between their powers, component by component. -/
noncomputable def homotopyVertexPower (a : SimplexCategoryᵒᵖ) {φ ψ : A ⟶ B}
    (H : SSet.Homotopy φ ψ) :
    SSet.Homotopy ((vertexPower.obj a).map φ) ((vertexPower.obj a).map ψ) where
  h := vertexPower.lift a fun v => (vertexPower.π a A v ▷ Δ[1]) ≫ H.h
  h₀ := by
    refine vertexPower.hom_ext fun v => ?_
    have h : (SSet.ι₀ : (vertexPower.obj a).obj A ⟶ _) ≫ (vertexPower.π a A v ▷ Δ[1]) =
        vertexPower.π a A v ≫ SSet.ι₀ := by
      ext : 1 <;> simp
    rw [Category.assoc, vertexPower.lift_π, reassoc_of% h, H.h₀]
    rfl
  h₁ := by
    refine vertexPower.hom_ext fun v => ?_
    have h : (SSet.ι₁ : (vertexPower.obj a).obj A ⟶ _) ≫ (vertexPower.π a A v ▷ Δ[1]) =
        vertexPower.π a A v ≫ SSet.ι₁ := by
      ext : 1 <;> simp
    rw [Category.assoc, vertexPower.lift_π, reassoc_of% h, H.h₁]
    rfl
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- Maps with the same homotopy class have powers with the same homotopy class. -/
theorem HomotopyClass.mk_vertexPower_map_congr (a : SimplexCategoryᵒᵖ) {φ ψ : A ⟶ B}
    (h : HomotopyClass.mk φ = HomotopyClass.mk ψ) :
    HomotopyClass.mk ((vertexPower.obj a).map φ) =
      HomotopyClass.mk ((vertexPower.obj a).map ψ) := by
  rw [HomotopyClass.mk_eq_mk_iff] at h
  induction h with
  | rel _ _ h => exact HomotopyClass.mk_eq_of_homotopy (homotopyVertexPower a h.some)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A power of a weak homotopy equivalence between Kan complexes is a weak homotopy
equivalence. -/
theorem IsWeakEquivalence.vertexPower_map (a : SimplexCategoryᵒᵖ) [SSet.KanComplex A]
    [SSet.KanComplex B] {φ : A ⟶ B} (hφ : IsWeakEquivalence φ) :
    IsWeakEquivalence ((vertexPower.obj a).map φ) := by
  obtain ⟨c, h₁, h₂⟩ := hφ.exists_homotopyInverse
  refine isWeakEquivalence_of_homotopyInverse _ ((vertexPower.obj a).map c) ?_ ?_
  · have h := HomotopyClass.mk_vertexPower_map_congr a h₁
    rwa [Functor.map_comp, CategoryTheory.Functor.map_id] at h
  · have h := HomotopyClass.mk_vertexPower_map_congr a h₂
    rwa [Functor.map_comp, CategoryTheory.Functor.map_id] at h

/-! ### The projection of a homotopy fibre product along a weak homotopy equivalence -/

variable {X Y Z : SSet.{u}}

/-- If `g : Y ⟶ Z` is a weak homotopy equivalence of Kan complexes and `X` is a Kan complex,
the projection of the homotopy fibre product of `f : X ⟶ Z` and `g` to `X` is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence (f : X ⟶ Z) {g : Y ⟶ Z}
    (hg : IsWeakEquivalence g) [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z] :
    IsWeakEquivalence (hoPullback.fst f g) := by
  have h₁ := isWeakEquivalence_hoPullback_map_snd hg f (𝟙 Z)
  have h₂ : IsWeakEquivalence (hoPullback.fst f (𝟙 Z)) :=
    IsWeakEquivalence.of_comp_left (isWeakEquivalence_hoPullback_lift_id f)
      (by rw [hoPullback.lift_fst]; exact isWeakEquivalence_id X)
  have h := h₁.comp h₂
  rw [hoPullback.map_fst, Category.comp_id] at h
  rwa [Category.comp_id] at h

end HigherCat

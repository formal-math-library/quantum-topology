import Canon.Lemmas.InfinityCat.KanPairExtension
import Canon.Lemmas.InfinityCat.MappingVertices
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveQCat

/-!
# Edges of the simplicial set of maps between two nerves

An edge of the simplicial set of maps from the nerve of `J` to the nerve of `D` is a map
`nerve J ⊗ Δ[1] ⟶ nerve D`, which is the map of a natural transformation between two functors
`J ⥤ D`.  Such an edge is invertible exactly when the transformation is a natural isomorphism,
that is when its component at each object of `J` is an isomorphism of `D`; the same holds for
maps out of a simplicial set that is isomorphic to a nerve, such as a standard simplex.

## Main results

* `InfinityCat.isInvertibleEdge_mapSimplex_nerveHomotopy_iff`: the edge of a natural
  transformation is invertible exactly for a natural isomorphism.
* `InfinityCat.isInvertibleEdge_mapSimplex_iff_of_iso`: the edge of a map out of a cylinder on
  a simplicial set isomorphic to a nerve is invertible exactly when each of its components is.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The simplicial operators act on the simplex of a map from `X ⊗ Δ[k]` by restriction along
the maps between the standard simplices. -/
theorem map_mapSimplex {X W : SSet.{u}} {k k' : ℕ} (θ : ⦋k'⦌ ⟶ ⦋k⦌) (m : X ⊗ Δ[k] ⟶ W) :
    ((ihom X).obj W).map θ.op (mapSimplex m) = mapSimplex (X ◁ stdSimplex.map θ ≫ m) := by
  unfold mapSimplex
  rw [MonoidalClosed.curry_natural_left]
  exact yonedaEquiv_naturality _ _

/-- The degenerate edge at the vertex of a map `G` is the edge of the constant homotopy of
`G`. -/
theorem σ_mapVertex {X W : SSet.{u}} (G : X ⟶ W) :
    ((ihom X).obj W).σ 0 (mapVertex G) = mapSimplex (fst X Δ[1] ≫ G) := by
  unfold mapVertex
  refine (map_mapSimplex (SimplexCategory.σ 0) _).trans (congrArg mapSimplex ?_)
  rw [← Category.assoc, whiskerLeft_fst]

/-- The map that the vertex of a map `G` stands for is `G`. -/
theorem ihomVertexEquiv_mapVertex {X W : SSet.{u}} (G : X ⟶ W) :
    ihomVertexEquiv X W (mapVertex G) = G := by
  have h : mapVertex G = (MonoidalClosed.curry (fst X Δ[0] ≫ G)).app _
      (yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) := rfl
  show MonoidalClosed.uncurry' ((unitHomEquiv _).symm (mapVertex G)) = G
  rw [h, unitHomEquiv_symm_app, MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, whiskerLeft_fst_assoc]
  rw [← Category.assoc]
  have : (ρ_ X).inv ≫ fst X (𝟙_ SSet.{u}) = 𝟙 X := by
    rw [← rightUnitor_hom, Iso.inv_hom_id]
  rw [this, Category.id_comp]

variable {J D : Type u} [Category.{v} J] [Category.{v} D]

/-- The edge of the simplicial set of maps between two nerves given by a natural isomorphism
is invertible. -/
theorem isInvertibleEdge_mapSimplex_nerveHomotopy {F F' : J ⥤ D} (α : F ⟶ F') [IsIso α] :
    IsInvertibleEdge (Edge.mk' (mapSimplex (nerveHomotopy α))) := by
  have hs : ((ihom (nerve J)).obj (nerve D)).δ 1 (mapSimplex (nerveHomotopy (inv α))) =
      ((ihom (nerve J)).obj (nerve D)).δ 0 (mapSimplex (nerveHomotopy α)) := by
    rw [δ_one_mapSimplex, δ_zero_mapSimplex, ι₀_nerveHomotopy, ι₁_nerveHomotopy]
  have ht : ((ihom (nerve J)).obj (nerve D)).δ 0 (mapSimplex (nerveHomotopy (inv α))) =
      ((ihom (nerve J)).obj (nerve D)).δ 1 (mapSimplex (nerveHomotopy α)) := by
    rw [δ_one_mapSimplex, δ_zero_mapSimplex, ι₀_nerveHomotopy, ι₁_nerveHomotopy]
  refine ⟨Edge.mk (mapSimplex (nerveHomotopy (inv α))) hs ht,
    Edge.mk (mapSimplex (nerveHomotopy (inv α))) hs ht, ⟨?_⟩, ⟨?_⟩⟩
  · refine Edge.CompStruct.mk (mapSimplex (nervePrism α (inv α))) ?_ ?_ ?_
    · rw [δ_mapSimplex, δ_two_nervePrism]; rfl
    · rw [δ_mapSimplex, δ_zero_nervePrism]; rfl
    · rw [δ_mapSimplex, δ_one_nervePrism, IsIso.hom_inv_id, nerveHomotopy_id, Edge.id_edge,
        δ_one_mapSimplex, ι₀_nerveHomotopy, σ_mapVertex]
  · refine Edge.CompStruct.mk (mapSimplex (nervePrism (inv α) α)) ?_ ?_ ?_
    · rw [δ_mapSimplex, δ_two_nervePrism]; rfl
    · rw [δ_mapSimplex, δ_zero_nervePrism]; rfl
    · rw [δ_mapSimplex, δ_one_nervePrism, IsIso.inv_hom_id, nerveHomotopy_id, Edge.id_edge,
        δ_zero_mapSimplex, ι₁_nerveHomotopy, σ_mapVertex]


/-- The edge of the simplicial set of maps between two nerves given by a natural
transformation is invertible exactly when the transformation is a natural isomorphism. -/
theorem isInvertibleEdge_mapSimplex_nerveHomotopy_iff {F F' : J ⥤ D} (α : F ⟶ F') :
    IsInvertibleEdge (Edge.mk' (mapSimplex (nerveHomotopy α))) ↔ IsIso α := by
  refine ⟨?_, fun h => isInvertibleEdge_mapSimplex_nerveHomotopy α⟩
  rintro ⟨g, l, ⟨cg⟩, ⟨cl⟩⟩
  -- the two inverses are the edges of natural transformations
  have key : ∀ e : Edge (((ihom (nerve J)).obj (nerve D)).δ 0 (mapSimplex (nerveHomotopy α)))
      (((ihom (nerve J)).obj (nerve D)).δ 1 (mapSimplex (nerveHomotopy α))),
      ∃ β : F' ⟶ F, e.edge = mapSimplex (nerveHomotopy β) := by
    intro e
    obtain ⟨H, hH⟩ := mapSimplex_surjective e.edge
    have h₀ : ι₀ ≫ H = nerveMap F' := by
      apply mapVertex_bijective.1
      rw [← δ_one_mapSimplex, hH, e.src_eq, δ_zero_mapSimplex, ι₁_nerveHomotopy]
    have h₁ : ι₁ ≫ H = nerveMap F := by
      apply mapVertex_bijective.1
      rw [← δ_zero_mapSimplex, hH, e.tgt_eq, δ_one_mapSimplex, ι₀_nerveHomotopy]
    exact ⟨_, hH.symm.trans (congrArg mapSimplex (eq_nerveHomotopy H h₀ h₁))⟩
  obtain ⟨β, hβ⟩ := key g
  obtain ⟨γ, hγ⟩ := key l
  have face : ∀ (i : Fin 3) (σ : nerve J ⊗ Δ[2] ⟶ nerve D)
      (s : ((ihom (nerve J)).obj (nerve D)) _⦋1⦌) {G G' : J ⥤ D} (θ : G ⟶ G'),
      ((ihom (nerve J)).obj (nerve D)).δ i (mapSimplex σ) = s →
      s = mapSimplex (nerveHomotopy θ) → (nerve J ◁ stdSimplex.δ i) ≫ σ = nerveHomotopy θ := by
    intro i σ s G G' θ h h'
    apply mapSimplex_injective
    rw [← δ_mapSimplex, h, h']
  have hid₁ : (Edge.id (((ihom (nerve J)).obj (nerve D)).δ 1 (mapSimplex (nerveHomotopy α)))).edge =
      mapSimplex (nerveHomotopy (𝟙 F)) := by
    rw [Edge.id_edge, δ_one_mapSimplex, ι₀_nerveHomotopy, σ_mapVertex, nerveHomotopy_id]
  have hid₀ : (Edge.id (((ihom (nerve J)).obj (nerve D)).δ 0 (mapSimplex (nerveHomotopy α)))).edge =
      mapSimplex (nerveHomotopy (𝟙 F')) := by
    rw [Edge.id_edge, δ_zero_mapSimplex, ι₁_nerveHomotopy, σ_mapVertex, nerveHomotopy_id]
  obtain ⟨σ, hσ⟩ := mapSimplex_surjective cg.simplex
  obtain ⟨τ, hτ⟩ := mapSimplex_surjective cl.simplex
  have h₁ : α ≫ β = 𝟙 F :=
    comp_eq_of_prism σ (face 2 σ _ α (by rw [hσ]; exact cg.d₂) rfl)
      (face 0 σ _ β (by rw [hσ]; exact cg.d₀) hβ)
      (face 1 σ _ (𝟙 F) (by rw [hσ]; exact cg.d₁) hid₁)
  have h₂ : γ ≫ α = 𝟙 F' :=
    comp_eq_of_prism τ (face 2 τ _ γ (by rw [hτ]; exact cl.d₂) hγ)
      (face 0 τ _ α (by rw [hτ]; exact cl.d₀) rfl)
      (face 1 τ _ (𝟙 F') (by rw [hτ]; exact cl.d₁) hid₀)
  have hβγ : β = γ := by
    calc β = (γ ≫ α) ≫ β := by rw [h₂, Category.id_comp]
      _ = γ := by rw [Category.assoc, h₁, Category.comp_id]
  exact ⟨β, h₁, by rw [hβγ]; exact h₂⟩


/-- A map `H : nerve J ⊗ Δ[1] ⟶ nerve D` is the map of a natural transformation between the
functors of its two ends. -/
theorem exists_eq_nerveHomotopy (H : nerve J ⊗ Δ[1] ⟶ nerve D) :
    ∃ (F F' : J ⥤ D) (α : F ⟶ F'), H = nerveHomotopy α :=
  ⟨functorOfNerveMap (ι₀ ≫ H), functorOfNerveMap (ι₁ ≫ H), _,
    eq_nerveHomotopy H (nerveMap_functorOfNerveMap _).symm (nerveMap_functorOfNerveMap _).symm⟩

/-- The edge of the simplicial set of maps between two nerves given by a map
`H : nerve J ⊗ Δ[1] ⟶ nerve D` is invertible exactly when `H` is an invertible transformation:
when its edge at each vertex of the nerve of `J` is invertible. -/
theorem isInvertibleEdge_mapSimplex_iff (H : nerve J ⊗ Δ[1] ⟶ nerve D) :
    IsInvertibleEdge (Edge.mk' (mapSimplex H)) ↔ IsInvertibleTransformation H := by
  obtain ⟨F, F', α, rfl⟩ := exists_eq_nerveHomotopy H
  rw [isInvertibleEdge_mapSimplex_nerveHomotopy_iff, isInvertibleTransformation_nerveHomotopy_iff,
    NatTrans.isIso_iff_isIso_app]

/-- Restriction along an isomorphism of simplicial sets does not change whether a map out of
a cylinder is an invertible transformation. -/
theorem isInvertibleTransformation_whiskerRight_iff {A B W : SSet.{u}} (i : A ≅ B)
    (H : B ⊗ Δ[1] ⟶ W) :
    IsInvertibleTransformation (i.hom ▷ Δ[1] ≫ H) ↔ IsInvertibleTransformation H := by
  have key : ∀ a : A _⦋0⦌, lift (const a) (𝟙 Δ[1]) ≫ i.hom ▷ Δ[1] ≫ H =
      lift (const (i.hom.app _ a)) (𝟙 Δ[1]) ≫ H := by
    intro a
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [const_comp]
    · simp
  constructor
  · intro h b
    have hb := h (i.inv.app _ b)
    rw [key] at hb
    have e : i.hom.app (op ⦋0⦌) (i.inv.app (op ⦋0⦌) b) = b :=
      congrArg (fun φ : B ⟶ B => φ.app (op ⦋0⦌) b) i.inv_hom_id
    rwa [e] at hb
  · intro h a
    rw [key]
    exact h _

/-- Restriction along an isomorphism of simplicial sets does not change whether the edge of
a map out of a cylinder is invertible in the simplicial set of maps. -/
theorem isInvertibleEdge_mapSimplex_whiskerRight_iff {A B W : SSet.{u}} (i : A ≅ B)
    (H : B ⊗ Δ[1] ⟶ W) :
    IsInvertibleEdge (Edge.mk' (mapSimplex (i.hom ▷ Δ[1] ≫ H))) ↔
      IsInvertibleEdge (Edge.mk' (mapSimplex H)) := by
  have back : ∀ {A B : SSet.{u}} (j : A ⟶ B) (G : B ⊗ Δ[1] ⟶ W),
      IsInvertibleEdge (Edge.mk' (mapSimplex G)) →
        IsInvertibleEdge (Edge.mk' (mapSimplex (j ▷ Δ[1] ≫ G))) := by
    intro A B j G h
    exact isInvertibleEdge_of_edge_eq
      (f := (Edge.mk' (mapSimplex G)).map ((MonoidalClosed.pre j).app W))
      (pre_app_mapSimplex j G) (IsInvertibleEdge.map h ((MonoidalClosed.pre j).app W))
  refine ⟨fun h => ?_, back i.hom H⟩
  have h' := back i.inv _ h
  rwa [← Category.assoc, ← comp_whiskerRight, i.inv_hom_id, id_whiskerRight,
    Category.id_comp] at h'

/-- The edge of the simplicial set of maps from a simplicial set isomorphic to a nerve to a
nerve given by a map `H` out of the cylinder is invertible exactly when `H` is an invertible
transformation. -/
theorem isInvertibleEdge_mapSimplex_iff_of_iso {A : SSet.{max u v}} (i : A ≅ nerve J)
    (H : A ⊗ Δ[1] ⟶ nerve D) :
    IsInvertibleEdge (Edge.mk' (mapSimplex H)) ↔ IsInvertibleTransformation H := by
  have e : H = i.hom ▷ Δ[1] ≫ i.inv ▷ Δ[1] ≫ H := by
    rw [← Category.assoc, ← comp_whiskerRight, i.hom_inv_id, id_whiskerRight, Category.id_comp]
  rw [e, isInvertibleEdge_mapSimplex_whiskerRight_iff, isInvertibleTransformation_whiskerRight_iff,
    isInvertibleEdge_mapSimplex_iff]

end InfinityCat

import Canon.Lemmas.InfinityCat.CoCartesianTransfer

/-!
# Maps of two variables to the nerve of a category

A map from the product of a simplicial set `T` with the nerve of a category `J` to the nerve of a
category is a family of functors on `J`, one for each vertex of `T`, and of natural
transformations between them, one for each edge of `T`.

## Main definitions and results

* `FurtherTheory.SetCentres.slice Φ t`, `FurtherTheory.SetCentres.sliceMap Φ e`: the functors and
  the transformations.
* `FurtherTheory.SetCentres.exists_cylinder_of_slices`: transformations between the functors of two
  maps, natural along the edges of `T`, come from a homotopy.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FurtherTheory.SetCentres

variable {T : SSet.{max v u}} {J D : Type (max v u)} [Category.{v} J] [Category.{v} D]

/-- The pair of an edge of `T` and a morphism of `J`. -/
def pairEdge {t t' : T _⦋0⦌} (e : Edge t t') {i j : J} (f : i ⟶ j) :
    Edge (X := T ⊗ nerve J) (t, nerveEquiv.symm i) (t', nerveEquiv.symm j) :=
  Edge.mk (e.edge, (nerve.edgeMk f).edge) (Prod.ext e.src_eq (nerve.edgeMk f).src_eq)
    (Prod.ext e.tgt_eq (nerve.edgeMk f).tgt_eq)

/-- A triangle of `T` and a composite of `J` as a triangle of pairs. -/
theorem nonempty_pairTriangle {t t' t'' : T _⦋0⦌} {e : Edge t t'} {e' : Edge t' t''}
    {e'' : Edge t t''} (c : Edge.CompStruct e e' e'') {i j k : J} (f : i ⟶ j) (f' : j ⟶ k) :
    Nonempty (Edge.CompStruct (pairEdge e f) (pairEdge e' f') (pairEdge e'' (f ≫ f'))) := by
  obtain ⟨c'⟩ := (nerve.nonempty_compStruct_iff f f' (f ≫ f')).2 rfl
  exact ⟨Edge.CompStruct.mk (c.simplex, c'.simplex) (Prod.ext c.d₂ c'.d₂) (Prod.ext c.d₀ c'.d₀)
    (Prod.ext c.d₁ c'.d₁)⟩

/-- The pair of two identities. -/
theorem pairEdge_id (t : T _⦋0⦌) (j : J) :
    pairEdge (Edge.id t) (𝟙 j) = Edge.id (X := T ⊗ nerve J) (t, nerveEquiv.symm j) :=
  Edge.ext (Prod.ext rfl (congrArg Edge.edge (nerve.edgeMk_id j)))

variable (Φ Ψ : T ⊗ nerve J ⟶ nerve D)

/-- The morphism of `D` at a pair of an edge of `T` and a morphism of `J`. -/
abbrev pairMap {t t' : T _⦋0⦌} (e : Edge t t') {i j : J} (f : i ⟶ j) :
    nerveEquiv (Φ.app _ (t, nerveEquiv.symm i)) ⟶ nerveEquiv (Φ.app _ (t', nerveEquiv.symm j)) :=
  nerve.homEquiv ((pairEdge e f).map Φ)

/-- The morphisms at pairs compose. -/
theorem pairMap_comp {t t' t'' : T _⦋0⦌} {e : Edge t t'} {e' : Edge t' t''} {e'' : Edge t t''}
    (c : Edge.CompStruct e e' e'') {i j k : J} (f : i ⟶ j) (f' : j ⟶ k) :
    pairMap Φ e f ≫ pairMap Φ e' f' = pairMap Φ e'' (f ≫ f') :=
  nerve.homEquiv_comp ((nonempty_pairTriangle c f f').some.map Φ)

/-- The functor on `J` at a vertex of `T`. -/
def slice (t : T _⦋0⦌) : J ⥤ D where
  obj j := nerveEquiv (Φ.app _ (t, nerveEquiv.symm j))
  map f := pairMap Φ (Edge.id t) f
  map_id j := by
    refine Eq.trans (congrArg nerve.homEquiv ?_) (nerve.homEquiv_id _)
    rw [pairEdge_id]
    exact Edge.map_id _ Φ
  map_comp f g := (pairMap_comp Φ (Edge.CompStruct.idCompId t) f g).symm

/-- The transformation of functors on `J` at an edge of `T`. -/
def sliceMap {t t' : T _⦋0⦌} (e : Edge t t') : slice Φ t ⟶ slice Φ t' where
  app j := pairMap Φ e (𝟙 j)
  naturality i j f := by
    refine (pairMap_comp Φ (Edge.CompStruct.idComp e) f (𝟙 j)).trans
      (Eq.trans ?_ (pairMap_comp Φ (Edge.CompStruct.compId e) (𝟙 i) f).symm)
    rw [Category.comp_id, Category.id_comp]

/-- The transformation at a degenerate edge is the identity. -/
theorem sliceMap_id (t : T _⦋0⦌) : sliceMap Φ (Edge.id t) = 𝟙 (slice Φ t) :=
  NatTrans.ext (funext fun j => (slice Φ t).map_id j)

/-- The transformations at edges compose. -/
theorem sliceMap_comp {t t' t'' : T _⦋0⦌} {e : Edge t t'} {e' : Edge t' t''} {e'' : Edge t t''}
    (c : Edge.CompStruct e e' e'') : sliceMap Φ e ≫ sliceMap Φ e' = sliceMap Φ e'' :=
  NatTrans.ext (funext fun j => (pairMap_comp Φ c (𝟙 j) (𝟙 j)).trans
    (congrArg (pairMap Φ e'') (Category.comp_id (𝟙 j))))

/-- The morphism at a pair is the composite of those at the edge and at the morphism. -/
theorem pairMap_eq {t t' : T _⦋0⦌} (e : Edge t t') {i j : J} (f : i ⟶ j) :
    pairMap Φ e f = (slice Φ t).map f ≫ (sliceMap Φ e).app j := by
  refine Eq.trans ?_ (pairMap_comp Φ (Edge.CompStruct.idComp e) f (𝟙 j)).symm
  rw [Category.comp_id]

/-- Every edge of the product is a pair of an edge and a morphism. -/
theorem exists_eq_pairEdge {t t' : T _⦋0⦌} {i j : J}
    (e : Edge (X := T ⊗ nerve J) (t, nerveEquiv.symm i) (t', nerveEquiv.symm j)) :
    ∃ (e' : Edge t t') (f : i ⟶ j), e = pairEdge e' f := by
  let e₁ : Edge t t' := Edge.mk e.edge.1 (congrArg Prod.fst e.src_eq) (congrArg Prod.fst e.tgt_eq)
  let e₂ : Edge (X := nerve J) (nerveEquiv.symm i) (nerveEquiv.symm j) :=
    Edge.mk e.edge.2 (congrArg Prod.snd e.src_eq :) (congrArg Prod.snd e.tgt_eq :)
  obtain ⟨f, hf⟩ := nerve.edgeMk_surjective e₂
  exact ⟨e₁, f, Edge.ext (Prod.ext rfl (congrArg Edge.edge hf).symm)⟩

variable {Φ Ψ}

/-- Transformations between the functors of two maps that are natural along the edges of `T` come
from a homotopy between the maps. -/
theorem exists_cylinder_of_slices (τ : ∀ t, slice Φ t ⟶ slice Ψ t)
    (hτ : ∀ {t t' : T _⦋0⦌} (e : Edge t t'), sliceMap Φ e ≫ τ t' = τ t ≫ sliceMap Ψ e) :
    ∃ H : (T ⊗ nerve J) ⊗ Δ[1] ⟶ nerve D, ∃ (h₀ : ι₀ ≫ H = Φ) (h₁ : ι₁ ≫ H = Ψ),
      ∀ t j, nerve.homEquiv (componentEdge H h₀ h₁ (t, nerveEquiv.symm j)) = (τ t).app j := by
  have hx : ∀ x : (T ⊗ nerve J : SSet) _⦋0⦌, x = (x.1, nerveEquiv.symm (nerveEquiv x.2)) :=
    fun x => Prod.ext rfl (nerveEquiv.symm_apply_apply x.2).symm
  let θ : ∀ x : (T ⊗ nerve J : SSet) _⦋0⦌, nerveEquiv (Φ.app _ x) ⟶ nerveEquiv (Ψ.app _ x) :=
    fun x => eqToHom (congrArg (fun y => nerveEquiv (Φ.app _ y)) (hx x)) ≫
      (τ x.1).app (nerveEquiv x.2) ≫
        eqToHom (congrArg (fun y => nerveEquiv (Ψ.app _ y)) (hx x).symm)
  have hθ : ∀ t j, θ (t, nerveEquiv.symm j) = (τ t).app j := fun t j =>
    (Category.id_comp _).trans (Category.comp_id _)
  obtain ⟨H, h₀, h₁, hH⟩ := exists_cylinder_of_natural Φ Ψ θ fun {x y} e => by
    obtain ⟨t, k⟩ := x
    obtain ⟨t', k'⟩ := y
    obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective k
    obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k'
    obtain ⟨e', f, rfl⟩ := exists_eq_pairEdge e
    have h : (sliceMap Φ e').app j ≫ (τ t').app j = (τ t).app j ≫ (sliceMap Ψ e').app j :=
      congrArg (fun σ => σ.app j) (hτ e')
    have h₁ : ((slice Φ t).map f ≫ (sliceMap Φ e').app j) ≫ (τ t').app j =
        (τ t).app i ≫ (slice Ψ t).map f ≫ (sliceMap Ψ e').app j :=
      ((Category.assoc _ _ _).trans (congrArg ((slice Φ t).map f ≫ ·) h)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (sliceMap Ψ e').app j) ((τ t).naturality f)).trans
            (Category.assoc _ _ _)))
    exact (congrArg₂ (· ≫ ·) (pairMap_eq Φ e' f) (hθ t' j)).trans
      (h₁.trans (congrArg₂ (· ≫ ·) (hθ t i).symm (pairMap_eq Ψ e' f).symm))
  exact ⟨H, h₀, h₁, fun t j => (hH _).trans (hθ t j)⟩

end FurtherTheory.SetCentres

end

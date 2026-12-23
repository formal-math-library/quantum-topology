/-
Isomorphisms between the diagrams of two correspondences on the cube of dimension one.
-/
import Canon.Lemmas.Burnside.CubeArrowFunctor
import Canon.Lemmas.Burnside.CubeLaxIso

/-!
# Isomorphisms of the diagrams of correspondences

## Main result

* `Published3.BurnsideFunctor.nonempty_laxIso_cubeArrowFunctor_iff`: the diagrams of two
  correspondences on the cube `2^1` are isomorphic exactly if bijections match the correspondences.
-/

universe u

open CategoryTheory Burnside

namespace Published3.BurnsideFunctor

variable {X Y X' Y' : FiniteSet.{u}}

/-- An edge of the cube of dimension one runs from `1` to `0`. -/
theorem eq_of_isEdge_one {u v : Cube 1} (h : Cube.IsEdge u v) :
    u = ⟨fun _ => true⟩ ∧ v = ⟨fun _ => false⟩ := by
  obtain ⟨v⟩ := v
  obtain ⟨c, hc, rfl⟩ := h
  obtain rfl : v = fun _ => false := funext fun i => by rwa [Subsingleton.elim i c]
  exact ⟨congrArg Cube.mk (funext fun i => by
    rw [Subsingleton.elim i c, Function.update_self]), rfl⟩

/-- The diagrams of two correspondences on the cube of dimension one are isomorphic exactly if
bijections of the sets and of the elements match the sources and the targets. -/
theorem nonempty_laxIso_cubeArrowFunctor_iff (A : X ⟶ Y) (B : X' ⟶ Y') :
    Nonempty (LaxIso (cubeArrowFunctor A) (cubeArrowFunctor B)) ↔
      ∃ (α : X.carrier ≃ X'.carrier) (β : Y.carrier ≃ Y'.carrier) (γ : A.carrier ≃ B.carrier),
        (∀ a, B.source (γ a) = α (A.source a)) ∧ ∀ a, B.target (γ a) = β (A.target a) := by
  have key : ∀ {A A₁ : X ⟶ Y} {B B₁ : X' ⟶ Y'} (_ : A = A₁) (_ : B = B₁)
      (α : X.carrier ≃ X'.carrier) (β : Y.carrier ≃ Y'.carrier) (γ : A.carrier ≃ B.carrier)
      (_ : ∀ a, B.source (γ a) = α (A.source a)) (_ : ∀ a, B.target (γ a) = β (A.target a)),
      ∃ γ : A₁.carrier ≃ B₁.carrier, (∀ a, B₁.source (γ a) = α (A₁.source a)) ∧
        ∀ a, B₁.target (γ a) = β (A₁.target a) := by
    rintro A _ B _ rfl rfl α β γ h₁ h₂
    exact ⟨γ, h₁, h₂⟩
  let f : (⟨fun _ => true⟩ : Cube 1) ⟶ ⟨fun _ => false⟩ := ⟨⟨fun _ => Bool.false_le _⟩⟩
  constructor
  · rintro ⟨T⟩
    exact ⟨T.obj ⟨fun _ => true⟩, T.obj ⟨fun _ => false⟩,
      key (cubeArrowFunctor_map A f.toLoc) (cubeArrowFunctor_map B f.toLoc) _ _ (T.map f)
        (T.source_map f) (T.target_map f)⟩
  · rintro ⟨α, β, γ, h₁, h₂⟩
    let φ : ∀ v : Cube 1, ((cubeArrowFunctor A).obj ⟨v⟩).carrier ≃
        ((cubeArrowFunctor B).obj ⟨v⟩).carrier := fun v =>
      Bool.rec (motive := fun b => (bif b then X else Y).carrier ≃ (bif b then X' else Y').carrier)
        β α (v.vertex 0)
    obtain ⟨γ', h₁', h₂'⟩ := key (cubeArrowFunctor_map A f.toLoc).symm
      (cubeArrowFunctor_map B f.toLoc).symm α β γ h₁ h₂
    have ψ : ∀ ⦃u v : Cube 1⦄ (f : u ⟶ v), Cube.IsEdge u v →
        IsoOver (cubeArrowFunctor A) (cubeArrowFunctor B) φ f := by
      intro u v g h
      obtain ⟨rfl, rfl⟩ := eq_of_isEdge_one h
      exact ⟨γ', h₁', h₂'⟩
    obtain ⟨T, -⟩ := Cube.exists_laxIso_of_faces ψ fun _ _ _ _ _ _ _ _ hf₁ _ hg₁ _ h =>
      (h ((eq_of_isEdge_one hf₁).2.trans (eq_of_isEdge_one hg₁).2.symm)).elim
    exact ⟨T⟩

end Published3.BurnsideFunctor

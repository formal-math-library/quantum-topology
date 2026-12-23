/-
The zigzag of the regular boundary of graded vector spaces singles out a central degree.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.Snake
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.Simples
import Mathlib.GroupTheory.Subgroup.Center

/-!
# The central degree of the regular boundary

Let the endomorphisms of a boundary be the translations by graded vector spaces, up to
isomorphism, and let the two squares `β` and `ε` of a duality be two reference squares moved by
translations by `A` and `Y`. If each translation by a line moves through both reference squares to
one endomorphism of the dual boundary, the zigzag cell of the reference squares is a translation
that commutes with all lines. When the zigzag cell of `β` and `ε` is the identity, `A` and `Y` are
therefore lines, inverse to one another up to a central degree.

## Main results

* `FusionFieldTheory.Boundary.exists_iso_single_of_tensor_iso_single`: factors of a line are lines.
* `FusionFieldTheory.Boundary.exists_central_of_snake_eq_id`: the central degree.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG

universe w v v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace FusionFieldTheory.Boundary

variable {k : Type w} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- An object with a single basis vector is the line of its degree. -/
private theorem exists_iso_single_of_card (A : VecG k ω) (h : Fintype.card A.ι = 1) :
    ∃ a : G, Nonempty (A ≅ single k ω a) := by
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 h
  exact ⟨A.deg x, ⟨monoIso ⟨fun _ => PUnit.unit, fun _ => x, fun y => (hx y).symm, fun _ => rfl⟩
    (fun y => by rw [hx y]) fun _ => 1⟩⟩

/-- If a tensor product of two objects of `Vec_G` is a line, so are both factors. -/
theorem exists_iso_single_of_tensor_iso_single {A B : VecG k ω} {g : G}
    (e : A ⊗ B ≅ single k ω g) :
    ∃ a b, Nonempty (A ≅ single k ω a) ∧ Nonempty (B ≅ single k ω b) ∧ a * b = g := by
  classical
  have h : mat e.hom * mat e.inv = 1 := (congrArg mat e.hom_inv_id).trans (mat_id (A ⊗ B))
  have h' : mat e.inv * mat e.hom = 1 :=
    (congrArg mat e.inv_hom_id).trans (mat_id (single k ω g))
  have hc : Fintype.card (A.ι × B.ι) = 1 :=
    (Matrix.square_of_invertible (mat e.hom) (mat e.inv) h h').trans Fintype.card_punit
  rw [Fintype.card_prod] at hc
  obtain ⟨a, ⟨i⟩⟩ := exists_iso_single_of_card A (Nat.eq_one_of_mul_eq_one_right hc)
  obtain ⟨b, ⟨j⟩⟩ := exists_iso_single_of_card B (Nat.eq_one_of_mul_eq_one_left hc)
  obtain ⟨l⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) a b
  exact ⟨a, b, ⟨i⟩, ⟨j⟩, single_iso_iff.1 ⟨l.symm ≪≫ (i ⊗ᵢ j).symm ≪≫ e⟩⟩

variable {U : Type u₁} [Category.{v₁} U] {V : Type u₂} [Category.{v₂} V] {X : Type u₃}
  [Category.{v₃} X] {O : Type u₄} [Category.{v₄} O] {c : X} {o : O} (F : SnakeFrame U V c o)
  {u : U} {d : V}

/-- **The central degree.** The translations that carry the reference squares to squares with
trivial zigzag are by lines whose degrees are inverse up to a central one. -/
theorem exists_central_of_snake_eq_id (Φ : VecG k ω → (u ⟶ u))
    (hiff : ∀ A B, Φ A = Φ B ↔ Nonempty (A ≅ B)) (hsurj : Function.Surjective Φ)
    (hone : Φ (𝟙_ (VecG k ω)) = 𝟙 u) (hmul : ∀ A B, Φ A ≫ Φ B = Φ (B ⊗ A))
    (β₁ : c ⟶ F.pairing.obj (d, u)) (ε₁ : F.closing.obj (u, d) ⟶ o)
    (hswap : ∀ g : G, ∃ ψ : d ⟶ d,
      β₁ ≫ F.pairing.map (Prod.mkHom ψ (𝟙 u)) =
          β₁ ≫ F.pairing.map (Prod.mkHom (𝟙 d) (Φ (single k ω g))) ∧
        F.closing.map (Prod.mkHom (𝟙 u) ψ) ≫ ε₁ =
          F.closing.map (Prod.mkHom (Φ (single k ω g)) (𝟙 d)) ≫ ε₁)
    (A Y : VecG k ω)
    (h : F.snake (β₁ ≫ F.pairing.map (Prod.mkHom (𝟙 d) (Φ A)))
      (F.closing.map (Prod.mkHom (Φ Y) (𝟙 d)) ≫ ε₁) = 𝟙 u) :
    ∃ a y, ∃ z ∈ Subgroup.center G,
      Nonempty (A ≅ single k ω a) ∧ Nonempty (Y ≅ single k ω y) ∧ y * (a * z) = 1 := by
  obtain ⟨T, hT⟩ := hsurj (F.snake β₁ ε₁)
  rw [F.snake_comp_right, F.snake_comp_left, Category.assoc, ← hT, hmul T A, hmul Y, ← hone,
    hiff] at h
  obtain ⟨e⟩ := h
  obtain ⟨l⟩ := nonempty_unit_iso_single (k := k) (G := G) (ω := ω)
  obtain ⟨at', y, ⟨i⟩, hY, hy⟩ := exists_iso_single_of_tensor_iso_single (e ≪≫ l)
  obtain ⟨a, t, hA, ⟨j⟩, ht⟩ := exists_iso_single_of_tensor_iso_single i
  refine ⟨a, y, t, Subgroup.mem_center_iff.2 fun g => ?_, hA, hY, ?_⟩
  · obtain ⟨ψ, hβ, hε⟩ := hswap g
    have hc := F.snake_commute β₁ ε₁ hβ hε
    rw [← hT, hmul, hmul, hiff] at hc
    obtain ⟨m⟩ := hc
    obtain ⟨l₁⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) g t
    obtain ⟨l₂⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) t g
    exact (single_iso_iff.1 ⟨l₂.symm ≪≫ (whiskerRightIso j _).symm ≪≫ m ≪≫
      whiskerLeftIso _ j ≪≫ l₁⟩).symm
  · rw [ht]
    exact mul_eq_one_comm.1 hy

end FusionFieldTheory.Boundary

import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Weak homotopy equivalences of simplicial sets

* `isWeakEquivalence_tensorHom`: the class of weak homotopy equivalences is closed under finite
  products.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open HigherCat

namespace HigherCat

universe v u

open CategoryTheory Simplicial Limits

variable {X Y Z : SSet.{u}}

/-! ### Homotopy classes -/

/-! ### Homotopy equivalences -/

/-- An isomorphism of simplicial sets is a weak homotopy equivalence. -/
theorem isWeakEquivalence_iso (e : X ≅ Y) : IsWeakEquivalence e.hom :=
  fun W _ => HomotopyClass.precomp_bijective_of_homotopyInverse e.hom e.inv
    (by rw [e.hom_inv_id]) (by rw [e.inv_hom_id]) W

/-! ### Two-out-of-three and retracts -/

section Cartesian

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed

/-! ### Trivial fibrations -/

/-! ### Finite products -/

/-- A homotopy between two maps `A ⊗ K ⟶ W` is the same thing as a homotopy between the adjoint
maps `K ⟶ W^A`. -/
theorem nonempty_homotopy_curry_iff {A K W : SSet.{u}} (φ ψ : A ⊗ K ⟶ W) :
    Nonempty (SSet.Homotopy φ ψ) ↔ Nonempty (SSet.Homotopy (curry φ) (curry ψ)) := by
  have i₀ : A ◁ (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) ≫ (α_ A K Δ[1]).inv = SSet.ι₀ := by
    ext : 1
    · ext : 1 <;> simp [SSet.ι₀]
    · simp [SSet.ι₀]
  have i₁ : A ◁ (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) ≫ (α_ A K Δ[1]).inv = SSet.ι₁ := by
    ext : 1
    · ext : 1 <;> simp [SSet.ι₁]
    · simp [SSet.ι₁]
  constructor
  · rintro ⟨H⟩
    have e₀ : SSet.ι₀ ≫ curry ((α_ A K Δ[1]).inv ≫ H.h) = curry φ := by
      rw [← curry_natural_left, reassoc_of% i₀, H.h₀]
    have e₁ : SSet.ι₁ ≫ curry ((α_ A K Δ[1]).inv ≫ H.h) = curry ψ := by
      rw [← curry_natural_left, reassoc_of% i₁, H.h₁]
    refine ⟨{ h := curry ((α_ A K Δ[1]).inv ≫ H.h), h₀ := e₀, h₁ := e₁, rel := ?_ }⟩
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  · rintro ⟨H⟩
    have e₀ : SSet.ι₀ ≫ (α_ A K Δ[1]).hom ≫ uncurry H.h = φ := by
      rw [← reassoc_of% i₀, Iso.inv_hom_id_assoc, ← uncurry_natural_left, H.h₀, uncurry_curry]
    have e₁ : SSet.ι₁ ≫ (α_ A K Δ[1]).hom ≫ uncurry H.h = ψ := by
      rw [← reassoc_of% i₁, Iso.inv_hom_id_assoc, ← uncurry_natural_left, H.h₁, uncurry_curry]
    refine ⟨{ h := (α_ A K Δ[1]).hom ≫ uncurry H.h, h₀ := e₀, h₁ := e₁, rel := ?_ }⟩
    ext _ ⟨⟨_, hx⟩, _⟩
    exact False.elim hx

/-- The product with a fixed simplicial set preserves weak homotopy equivalences. -/
theorem isWeakEquivalence_whiskerLeft (A : SSet.{u}) {f : X ⟶ Y} (hf : IsWeakEquivalence f) :
    IsWeakEquivalence (A ◁ f) := by
  intro W _
  -- homotopy classes of maps `A ⊗ K ⟶ W` are homotopy classes of maps `K ⟶ W^A`
  let E : ∀ K : SSet.{u}, HomotopyClass (A ⊗ K) W ≃ HomotopyClass K ((ihom A).obj W) := fun K =>
    Quot.congr ⟨curry, uncurry, uncurry_curry, curry_uncurry⟩ fun φ ψ =>
      nonempty_homotopy_curry_iff φ ψ
  have hE : ∀ c : HomotopyClass (A ⊗ Y) W,
      E X (HomotopyClass.precomp (A ◁ f) W c) =
        HomotopyClass.precomp f ((ihom A).obj W) (E Y c) := by
    intro c
    obtain ⟨φ, rfl⟩ := HomotopyClass.mk_surjective c
    exact congrArg HomotopyClass.mk (curry_natural_left f φ)
  have h := hf ((ihom A).obj W)
  have key : HomotopyClass.precomp (A ◁ f) W =
      (E X).symm ∘ HomotopyClass.precomp f ((ihom A).obj W) ∘ E Y := by
    funext c
    exact ((E X).symm_apply_eq.2 (hE c).symm).symm
  rw [key]
  exact (E X).symm.bijective.comp (h.comp (E Y).bijective)

/-- The class of weak homotopy equivalences is closed under finite products: the product
`f × g` of two weak homotopy equivalences is a weak homotopy equivalence. -/
theorem isWeakEquivalence_tensorHom {X X' Y Y' : SSet.{u}} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : IsWeakEquivalence f) (hg : IsWeakEquivalence g) : IsWeakEquivalence (f ⊗ₘ g) := by
  have h₁ : IsWeakEquivalence (f ▷ Y) := by
    have e : f ▷ Y = (β_ X Y).hom ≫ (Y ◁ f) ≫ (β_ Y X').hom := by
      rw [BraidedCategory.braiding_naturality_right, SymmetricCategory.symmetry_assoc]
    rw [e]
    exact (isWeakEquivalence_iso (β_ X Y)).comp
      ((isWeakEquivalence_whiskerLeft Y hf).comp (isWeakEquivalence_iso (β_ Y X')))
  rw [tensorHom_def]
  exact h₁.comp (isWeakEquivalence_whiskerLeft X' hg)

end Cartesian

/-! ### Anodyne extensions -/

/-! ### A map that is not a weak homotopy equivalence -/

/-! ### Connected components and discrete simplicial sets -/

/-! ### Kan complexes -/

end HigherCat

end FurtherTheory.FusionLoops

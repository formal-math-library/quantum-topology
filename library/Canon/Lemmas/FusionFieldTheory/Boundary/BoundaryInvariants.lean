/-
Sub-functors of a composite of halves that are fixed by the loops.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.LinearHoms
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Invariants of the loops in a composite of halves

Let endomorphisms `A g` of an endofunctor `K` of `c`, read at a generator `o` in a decomposition
of `K o`, carry only the component at `g₀` to the component at `g`. An element fixed by all of
them is then determined by its component at `g₀`. So every fixed transformation into `K` factors
through one which is simple and non-zero at `o`. The loops in a composite of two halves of a
boundary are such endomorphisms.

* `FusionFieldTheory.Boundary.exists_comp_eq_of_app`: a factorisation at a generator.
* `FusionFieldTheory.Boundary.exists_factor_of_invariant`: fixed transformations factor.
* `FusionFieldTheory.Boundary.app_component_of_entries`: only one component matters.
-/

noncomputable section

open CategoryTheory Limits TensorCat TensorCat.FinBimodCat

open scoped CategoryTheory.MonoidalCategory.MonoidalRightAction
  CategoryTheory.MonoidalCategory.MonoidalLeftAction

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

namespace FusionFieldTheory.Boundary

universe w

variable {R : Type w} [Field R] {A B : FinTensorCat.{w, w, w + 1} R} {c M : FinBimodCat R A B}

section Generator

variable {K K' N : c ⟶ M} {o : c.carrier}
  (hgen : ∀ X : c.carrier, ∃ e : B.carrier, Nonempty (X ≅ o ⊙ᵣ e))

include hgen in
/-- A transformation that is a split monomorphism at a generator is a monomorphism at every
object. -/
theorem mono_app_of_isSplitMono (β : K ⟶ N) [IsSplitMono (β.1.app o)] (X : c.carrier) :
    Mono (β.1.app X) := by
  obtain ⟨e, ⟨j⟩⟩ := hgen X
  have : IsSplitMono (β.1.app o ⊵ᵣ e) :=
    inferInstanceAs (IsSplitMono ((MonoidalCategory.MonoidalRightAction.actionRight M.carrier
      e).map (β.1.app o)))
  have h : β.1.app (o ⊙ᵣ e) = δᵣ K.toFunctor o e ≫ β.1.app o ⊵ᵣ e ≫ inv (δᵣ N.toFunctor o e) := by
    rw [← Category.assoc, β.2.2 o e, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hm : Mono (β.1.app (o ⊙ᵣ e)) := by rw [h]; infer_instance
  have n1 : β.1.app X = K.toFunctor.map j.hom ≫ β.1.app (o ⊙ᵣ e) ≫ N.toFunctor.map j.inv := by
    rw [← β.1.naturality, ← Functor.map_comp_assoc, j.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  rw [n1]
  infer_instance

include hgen in
/-- A transformation factors through a monomorphic one when it does so at a generator. -/
theorem exists_comp_eq_of_app (α : K ⟶ N) (β : K' ⟶ N) [IsSplitMono (β.1.app o)]
    (n : K.toFunctor.obj o ⟶ K'.toFunctor.obj o) (hn : n ≫ β.1.app o = α.1.app o) :
    ∃ η : K ⟶ K', η ≫ β = α := by
  have hlift : ∀ X, ∃ x : K.toFunctor.obj X ⟶ K'.toFunctor.obj X,
      x ≫ β.1.app X = α.1.app X := fun X => by
    obtain ⟨e, ⟨j⟩⟩ := hgen X
    let y : K.toFunctor.obj (o ⊙ᵣ e) ⟶ K'.toFunctor.obj (o ⊙ᵣ e) :=
      δᵣ K.toFunctor o e ≫ n ⊵ᵣ e ≫ inv (δᵣ K'.toFunctor o e)
    have hy : y ≫ β.1.app (o ⊙ᵣ e) = α.1.app (o ⊙ᵣ e) := by
      rw [← cancel_mono (δᵣ N.toFunctor o e), Category.assoc, ← β.2.2, ← α.2.2, ← hn]
      simp [y]
    refine ⟨K.toFunctor.map j.hom ≫ y ≫ K'.toFunctor.map j.inv, ?_⟩
    rw [Category.assoc, Category.assoc, β.1.naturality, reassoc_of% hy, α.1.naturality_assoc,
      ← Functor.map_comp, j.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
  choose η hη using hlift
  have := fun X => mono_app_of_isSplitMono hgen β X
  refine ⟨⟨{ app := η, naturality := fun X Y f => (cancel_mono (β.1.app Y)).1 ?_ }, ?_, ?_⟩,
    BimoduleFunctor.hom_ext (NatTrans.ext (funext hη))⟩
  · simp [hη, reassoc_of% hη]
  · intro a X
    have h : η (a ⊙ₗ X) =
        δₗ K.toFunctor a X ≫ a ⊴ₗ η X ≫ inv (δₗ K'.toFunctor a X) := by
      rw [← cancel_mono (β.1.app (a ⊙ₗ X)), hη, ← cancel_mono (δₗ N.toFunctor a X),
        Category.assoc, ← β.2.1, ← α.2.1, ← hη X]
      simp
    show δₗ K.toFunctor a X ≫ a ⊴ₗ η X = η (a ⊙ₗ X) ≫ δₗ K'.toFunctor a X
    rw [h]
    simp
  · intro X e
    have h : η (X ⊙ᵣ e) =
        δᵣ K.toFunctor X e ≫ η X ⊵ᵣ e ≫ inv (δᵣ K'.toFunctor X e) := by
      rw [← cancel_mono (β.1.app (X ⊙ᵣ e)), hη, ← cancel_mono (δᵣ N.toFunctor X e),
        Category.assoc, ← β.2.2, ← α.2.2, ← hη X]
      simp
    show δᵣ K.toFunctor X e ≫ η X ⊵ᵣ e = η (X ⊙ᵣ e) ≫ δᵣ K'.toFunctor X e
    rw [h]
    simp

end Generator

section Invariants

variable {G : Type*} [Fintype G] {K : c ⟶ c} (a : G → (K ⟶ K)) {o : c.carrier}
  (S : G → c.carrier) (ι : ∀ g, S g ⟶ K.toFunctor.obj o) (π : ∀ g, K.toFunctor.obj o ⟶ S g)
  (hsum : ∑ g, π g ≫ ι g = 𝟙 (K.toFunctor.obj o)) (g₀ : G)
  (hentry : ∀ g h, h ≠ g₀ → ι h ≫ (a g).1.app o ≫ π g = 0)

include hsum hentry in
/-- An endomorphism with entries only at `g₀` puts the component at `g₀` in the place of that at
`g`. -/
theorem app_component_of_entries (g : G) :
    (a g).1.app o ≫ π g = π g₀ ≫ ι g₀ ≫ (a g).1.app o ≫ π g := by
  classical
  conv_lhs => rw [← Category.id_comp ((a g).1.app o ≫ π g), ← hsum, Preadditive.sum_comp]
  rw [Finset.sum_eq_single g₀ (fun h _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h),
    Category.assoc]
  rw [Category.assoc, hentry g h hne, comp_zero]

include hsum hentry in
/-- **Invariants of the loops.** A transformation fixed by all `a g` into `K` factors through one
which is simple and non-zero at a generator. -/
theorem exists_factor_of_invariant (hgen : ∀ X : c.carrier, ∃ e : B.carrier, Nonempty (X ≅ o ⊙ᵣ e))
    [Simple (S g₀)] {i j : c ⟶ c} [Simple (j.toFunctor.obj o)]
    (σ : i ⟶ K) (θ : j ⟶ K) (hθ₀ : θ.1.app o ≠ 0)
    (hσ : ∀ g, σ ≫ a g = σ) (hθ : ∀ g, θ ≫ a g = θ) : ∃ φ : i ⟶ j, φ ≫ θ = σ := by
  have hext : ∀ {L : c.carrier} (v v' : L ⟶ K.toFunctor.obj o),
      (∀ g, v ≫ π g = v' ≫ π g) → v = v' := fun v v' h => by
    rw [← Category.comp_id v, ← Category.comp_id v', ← hsum, Preadditive.comp_sum,
      Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [reassoc_of% (h g)]
  have hone : ∀ {l : c ⟶ c} (τ : l ⟶ K) (_ : ∀ g, τ ≫ a g = τ) (g : G),
      τ.1.app o ≫ π g = (τ.1.app o ≫ π g₀) ≫ ι g₀ ≫ (a g).1.app o ≫ π g := fun τ hτ g => by
    have h : τ.1.app o ≫ (a g).1.app o = τ.1.app o := congrArg (fun r => r.1.app o) (hτ g)
    rw [Category.assoc, ← app_component_of_entries a S ι π hsum g₀ hentry, reassoc_of% h]
  have hp : θ.1.app o ≫ π g₀ ≠ 0 := fun h0 => hθ₀ (hext _ 0 fun g => by
    rw [hone θ hθ g, h0, zero_comp, zero_comp])
  have : HasKernels c.carrier := by
    obtain ⟨ab, hab⟩ := c.isFiniteAbelian.abelian
    have key : ∀ (P : Preadditive c.carrier), ab.toPreadditive = P →
        letI := P; HasKernels c.carrier := fun P h => by subst h; exact @Abelian.has_kernels _ _ ab
    exact key _ hab
  have := isIso_of_hom_simple hp
  have : IsSplitMono (θ.1.app o) := IsSplitMono.mk'
    ⟨π g₀ ≫ inv (θ.1.app o ≫ π g₀), by rw [← Category.assoc, IsIso.hom_inv_id]⟩
  refine exists_comp_eq_of_app hgen σ θ ((σ.1.app o ≫ π g₀) ≫ inv (θ.1.app o ≫ π g₀))
    (hext _ _ fun g => ?_)
  rw [Category.assoc, hone θ hθ g, hone σ hσ g, Category.assoc (σ.1.app o ≫ π g₀),
    IsIso.inv_hom_id_assoc]

end Invariants

end FusionFieldTheory.Boundary

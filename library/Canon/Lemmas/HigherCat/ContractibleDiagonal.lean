/-
The diagonal maps of a contractible simplicial set.
-/
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Diagonal maps of contractible simplicial sets

For a simplicial set that contracts onto a vertex, the diagonal map to each of its powers is a
weak homotopy equivalence, although it is an isomorphism only in trivial cases.  The nerve of
the codiscrete category on a nonempty type is such a simplicial set.

## Main statements

* `HigherCat.isWeakEquivalence_pi_lift_id_of_homotopy`: the diagonal map of a contractible
  simplicial set to a power is a weak homotopy equivalence.
* `HigherCat.not_isIso_pi_lift_id`: the diagonal map to a power with two coordinates of a
  simplicial set with two vertices is not an isomorphism.
* `HigherCat.nerveCodiscreteContraction`: the nerve of a codiscrete category contracts onto
  each of its vertices.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory Limits Opposite

namespace HigherCat

variable {X : SSet.{u}}

/-- The simplicial homotopy given by a map on the cylinder with prescribed ends. -/
noncomputable def homotopyOfEnds {Y : SSet.{u}} {f g : X ⟶ Y} (h : X ⊗ Δ[1] ⟶ Y)
    (h₀ : SSet.ι₀ ≫ h = f) (h₁ : SSet.ι₁ ≫ h = g) : SSet.Homotopy f g where
  h := h
  h₀ := h₀
  h₁ := h₁
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- A simplicial set whose identity is homotopic to a map through the point maps to the point
by a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_contraction (x₀ : Δ[0] ⟶ X) (f : X ⟶ Δ[0])
    (H : SSet.Homotopy (𝟙 X) (f ≫ x₀)) : IsWeakEquivalence f :=
  isWeakEquivalence_of_homotopyInverse f x₀ (HomotopyClass.mk_eq_of_homotopy H).symm
    (congrArg HomotopyClass.mk (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- A contraction of a simplicial set gives a contraction of each of its powers, coordinate by
coordinate. -/
noncomputable def piContraction {ι : Type w} [HasProduct fun _ : ι => X] (x₀ : Δ[0] ⟶ X)
    (f : X ⟶ Δ[0]) (H : SSet.Homotopy (𝟙 X) (f ≫ x₀))
    (g : (∏ᶜ fun _ : ι => X) ⟶ Δ[0]) :
    SSet.Homotopy (𝟙 (∏ᶜ fun _ : ι => X)) (g ≫ Pi.lift fun _ => x₀) :=
  homotopyOfEnds (Pi.lift fun c => (Pi.π _ c ▷ Δ[1]) ≫ H.h)
    (Pi.hom_ext _ _ fun c => by
      rw [Category.assoc, Pi.lift_π, SSet.ι₀_comp_assoc, H.h₀, Category.comp_id,
        Category.id_comp])
    (Pi.hom_ext _ _ fun c => by
      rw [Category.assoc, Pi.lift_π, SSet.ι₁_comp_assoc, H.h₁, Category.assoc, Pi.lift_π,
        ← Category.assoc]
      congr 1
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- For a simplicial set that contracts onto a vertex, the diagonal map to any power is a weak
homotopy equivalence; it is not an isomorphism in general. -/
theorem isWeakEquivalence_pi_lift_id_of_homotopy {ι : Type w} [HasProduct fun _ : ι => X]
    (x₀ : Δ[0] ⟶ X) (f : X ⟶ Δ[0]) (H : SSet.Homotopy (𝟙 X) (f ≫ x₀)) :
    IsWeakEquivalence (Pi.lift fun _ : ι => 𝟙 X) := by
  refine IsWeakEquivalence.of_comp_right (g := SSet.stdSimplex.isTerminalObj₀.from _)
    (isWeakEquivalence_of_contraction (Pi.lift fun _ => x₀) _ (piContraction x₀ f H _)) ?_
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) f]
  exact isWeakEquivalence_of_contraction x₀ f H

/-- The diagonal map of a simplicial set with two distinct vertices to a power with two
distinct coordinates is not an isomorphism. -/
theorem not_isIso_pi_lift_id {ι : Type w} [HasProduct fun _ : ι => X]
    {a b : X _⦋0⦌} (hab : a ≠ b) {c₁ c₂ : ι} (hc : c₁ ≠ c₂) :
    ¬ IsIso (Pi.lift fun _ : ι => 𝟙 X) := fun h => by
  classical
  have e : ∀ c, Pi.π (fun _ : ι => X) c = inv (Pi.lift fun _ : ι => 𝟙 X) := fun c => by
    rw [← cancel_epi (Pi.lift fun _ : ι => 𝟙 X), Pi.lift_π, IsIso.hom_inv_id]
  have h12 := (e c₁).trans (e c₂).symm
  have := congrArg (fun φ => (Pi.lift fun c : ι =>
    if c = c₁ then (SSet.const a : Δ[0] ⟶ X) else SSet.const b) ≫ φ) h12
  simp only [Pi.lift_π, if_true, if_neg hc.symm] at this
  have h' := congrArg
    (fun φ : Δ[0] ⟶ X => φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) this
  have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by decide
  simp only [SSet.const_app, h0] at h'
  exact hab (by simpa using h')


/-- The natural transformation from the identity of a codiscrete category to the functor
constant at one of its objects. -/
def codiscreteToConst (T : Type u) (t : T) :
    𝟭 (Codiscrete T) ⟶ (Functor.const (Codiscrete T)).obj (Codiscrete.mk t) where
  app _ := ⟨⟩

/-- The nerve of the codiscrete category on a type contracts onto each of its vertices. -/
noncomputable def nerveCodiscreteContraction (T : Type u) (t : T)
    (f : nerve (Codiscrete T) ⟶ Δ[0]) :
    SSet.Homotopy (𝟙 (nerve (Codiscrete T)))
      (f ≫ SSet.const (nerveEquiv.symm (Codiscrete.mk t))) :=
  homotopyOfEnds (nerveHomotopyMap (codiscreteToConst T t))
    (nerveHomotopyMap_ι₀ (codiscreteToConst T t))
    ((nerveHomotopyMap_ι₁ (codiscreteToConst T t)).trans (by
      ext n x
      rfl))

end HigherCat

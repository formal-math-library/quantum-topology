/-
The Hitchin component as a component of the space of all classes.
-/
import Canon.Lemmas.FurtherTheory.HitchinSurface

/-!
# The Hitchin component of a closed surface

The Hitchin component is a component of the subspace of the completely reducible classes.  The
classes of the positive homomorphisms form a component of the space of all classes, they are
completely reducible, and they contain classical Teichmüller space; so they are the Hitchin
component.

## Main statements

* `FurtherTheory.hitchinComponent_eq_of_forall`: the Hitchin component is the component of all
  classes that holds Teichmüller space, if the classes there are completely reducible.
* `FurtherTheory.hitchinComponent_eq_connectedComponent`: it is the component of the class of every
  principal image and consists of the positive classes.
-/

open FockGoncharov GarsideBaxter.HigherTeichmuller
open scoped MatrixGroups

namespace FurtherTheory

/-- A connected component that lies in a set is the component of its points in that set. -/
theorem connectedComponentIn_eq_connectedComponent {X : Type*} [TopologicalSpace X] {F : Set X}
    {x : X} (h : connectedComponent x ⊆ F) : connectedComponentIn F x = connectedComponent x :=
  (isPreconnected_connectedComponentIn.subset_connectedComponent
    (mem_connectedComponentIn (h mem_connectedComponent))).antisymm
    (isPreconnected_connectedComponent.subset_connectedComponentIn mem_connectedComponent h)

variable {S : Type*} [TopologicalSpace S] {g : ℕ} {x₀ : S} {m : ℕ}

/-- If all points of Teichmüller space have one component `K` among all classes, and the classes in
`K` are completely reducible, then `K` is the Hitchin component. -/
theorem hitchinComponent_eq_of_forall (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    {K : Set (ConjClassSpace fun _ : FundamentalGroup S x₀ →* RealPGL m => True)}
    (hK : ∀ ρ₁ : FundamentalGroup S x₀ →* PSL(2, ℝ), IsDiscreteFaithful ρ₁ →
      connectedComponent (conjClass (fuchsianLift m (pslToPGL.comp ρ₁)) trivial) = K)
    (hred : ∀ ρ, conjClass ρ trivial ∈ K → IsAdReductive ρ)
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀) :
    hitchinComponent x₀ m = K := by
  have hin : ∀ ρ₁ : FundamentalGroup S x₀ →* PSL(2, ℝ), IsDiscreteFaithful ρ₁ →
      connectedComponentIn {c | ∃ ρ, IsAdReductive ρ ∧ conjClass ρ trivial = c}
        (conjClass (fuchsianLift m (pslToPGL.comp ρ₁)) trivial) = K := fun ρ₁ h₁ => by
    rw [← hK ρ₁ h₁]
    refine connectedComponentIn_eq_connectedComponent fun c hc => ?_
    induction c using Quotient.ind with
    | _ f =>
      obtain ⟨f, ρ, h, rfl⟩ := f
      exact ⟨ρ, hred ρ (hK ρ₁ h₁ ▸ hc), rfl⟩
  exact Set.Subset.antisymm (fun c ⟨_, ρ₁, h₁, hc⟩ => hin ρ₁ h₁ ▸ hc) fun c hc =>
    ⟨⟨g, hg, hS⟩, ρ₀, h₀, (hin ρ₀ h₀).symm ▸ hc⟩

/-- **The Hitchin component consists of the positive classes**, and it is the component of the
class of the principal image of every hyperbolic structure. -/
theorem hitchinComponent_eq_connectedComponent (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (hm : 2 ≤ m) {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀) :
    hitchinComponent x₀ m =
        connectedComponent (conjClass (fuchsianLift m (pslToPGL.comp ρ₀)) trivial) ∧
      ∀ ρ : FundamentalGroup S x₀ →* RealPGL m,
        conjClass ρ trivial ∈ hitchinComponent x₀ m ↔ IsPositiveRep ρ₀ ρ := by
  have := isMulTorsionFree_of_surface hS hg x₀
  have hc := fun {ρ₁ : FundamentalGroup S x₀ →* PSL(2, ℝ)} =>
    isCocompactRep_of_surface (ρ₀ := ρ₁) hS (by omega)
  have hmem := fun ρ₁ (h₁ : IsPositiveRep (m := m) ρ₀ (fuchsianLift m (pslToPGL.comp ρ₁))) ρ =>
    conjClass_mem_connectedComponent_iff_isPositiveRep hS hg hm h₀ (P := fun _ => True)
      (fun _ _ => trivial) ρ trivial h₁
  have hpos := isPositiveRep_fuchsianLift m ρ₀
  have heq := hitchinComponent_eq_of_forall (m := m) hS hg (fun ρ₁ h₁ => connectedComponent_eq
    ((hmem ρ₀ hpos _).2 ((isPositiveRep_congr h₀ (hc h₀) h₁ (hc h₁) _).2
      (isPositiveRep_fuchsianLift m ρ₁))) |>.symm) (fun ρ hρ =>
      isAdReductive_of_isPositiveRep_of_surface hS hg x₀ h₀ ((hmem ρ₀ hpos ρ).1 hρ)) h₀
  exact ⟨heq, fun ρ => heq ▸ hmem ρ₀ hpos ρ⟩

end FurtherTheory

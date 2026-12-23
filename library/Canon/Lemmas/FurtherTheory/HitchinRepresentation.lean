/-
Hitchin representations as deformations of hyperbolic structures.
-/
import Canon.Lemmas.FurtherTheory.HitchinComponent

/-!
# Hitchin representations

The classes of the Hitchin representations form the component of classical Teichmüller space.  Here
this is said for the homomorphisms themselves: up to conjugation they are the homomorphisms that
can be deformed to the principal image of a hyperbolic structure, whichever structure it is.

## Main statements

* `FurtherTheory.isHitchinRep_iff_exists_conj_mem`
-/

open FockGoncharov GarsideBaxter.HigherTeichmuller
open scoped MatrixGroups

namespace FurtherTheory

variable {S : Type*} [TopologicalSpace S] {g : ℕ} {m : ℕ}

/-- **Hitchin representations are the deformations of Fuchsian ones.** A closed surface of genus at
least two has a discrete and faithful homomorphism `ρ₀` to `PSL₂(ℝ)`, and for each of them a
homomorphism to `PGL_m(ℝ)` is a Hitchin representation exactly when a conjugate of it lies in the
connected component of the principal image of `ρ₀` among all homomorphisms to `PGL_m(ℝ)`. -/
theorem isHitchinRep_iff_exists_conj_mem (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x₀ : S)
    (hm : 2 ≤ m) :
    (∃ ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ), IsDiscreteFaithful ρ₀) ∧
    ∀ ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ), IsDiscreteFaithful ρ₀ →
      ∀ ρ : FundamentalGroup S x₀ →* RealPGL m, IsHitchinRep ρ ↔
        ∃ a : RealPGL m, ⇑((MulAut.conj a).toMonoidHom.comp ρ) ∈ connectedComponentIn
          (Set.range (DFunLike.coe : (FundamentalGroup S x₀ →* RealPGL m) →
            FundamentalGroup S x₀ → RealPGL m)) ⇑(fuchsianLift m (pslToPGL.comp ρ₀)) := by
  have := isMulTorsionFree_of_surface hS hg x₀
  refine ⟨exists_isDiscreteFaithful_of_surface hS hg x₀, fun ρ₀ h₀ ρ => ?_⟩
  obtain ⟨heq, hmem⟩ := hitchinComponent_eq_connectedComponent (m := m) hS hg hm h₀
  refine ⟨fun h => exists_conj_mem_connectedComponentIn hS hg hm h₀ ((hmem ρ).1 h)
    (isPositiveRep_fuchsianLift m ρ₀), fun ⟨a, ha⟩ => heq.ge ?_⟩
  have hcont : Continuous fun f : RepSubspace fun _ : FundamentalGroup S x₀ →* RealPGL m => True =>
      (Quotient.mk (conjSetoid _) f : ConjClassSpace _) := continuous_quotient_mk'
  let K := connectedComponentIn (Set.range (DFunLike.coe : (FundamentalGroup S x₀ →* RealPGL m) →
    FundamentalGroup S x₀ → RealPGL m)) ⇑(fuchsianLift m (pslToPGL.comp ρ₀))
  have : PreconnectedSpace K := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  let e : K → RepSubspace (fun _ : FundamentalGroup S x₀ →* RealPGL m => True) := fun f =>
    ⟨f.1, (connectedComponentIn_subset _ _ f.2).imp fun _ h => ⟨trivial, h⟩⟩
  have he : Continuous fun f : K => (Quotient.mk (conjSetoid _) (e f) : ConjClassSpace _) :=
    hcont.comp (continuous_subtype_val.subtype_mk _)
  exact (isPreconnected_range he).subset_connectedComponent
    ⟨⟨_, mem_connectedComponentIn (Set.mem_range_self _)⟩, rfl⟩
    ⟨⟨_, ha⟩, Quotient.sound ⟨a⁻¹, fun γ => by simp [e, mul_assoc]⟩⟩

end FurtherTheory

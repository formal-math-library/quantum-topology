/-
The hyperbolic structures of a closed surface, for the Hitchin component.
-/
import Canon.Lemmas.FurtherTheory.HitchinComponentLink
import Canon.Lemmas.Hyperbolic.CocompactSurfaceRep
import Canon.Lemmas.Surface.SurfaceGroupCentre

/-!
# Hyperbolic structures of closed surfaces

A closed surface of genus at least two has a hyperbolic structure, its group has no torsion, its
positive homomorphisms are completely reducible, and its discrete faithful homomorphisms to
`PGL₂(ℝ)` take their values in `PSL₂(ℝ)`.

## Main statements

* `FurtherTheory.exists_isDiscreteFaithful_of_surface`
* `FurtherTheory.isMulTorsionFree_of_surface`
* `FurtherTheory.isAdReductive_of_isPositiveRep_of_surface`
* `FurtherTheory.exists_pslToPGL_comp_eq_of_surface`
-/

open FockGoncharov GarsideBaxter GarsideBaxter.HigherTeichmuller
open scoped MatrixGroups

namespace FurtherTheory

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

/-- A closed surface of genus at least two has a discrete faithful holonomy. -/
theorem exists_isDiscreteFaithful_of_surface (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (x₀ : S) : ∃ ρ : FundamentalGroup S x₀ →* PSL(2, ℝ), IsDiscreteFaithful ρ := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv_symmetricWord hS
    (n := 2 * (g - 2) + 3) (by omega) x₀
  obtain ⟨M⟩ := nonempty_polygonModel (g - 2)
  exact ⟨_, isDiscreteFaithful_comp_mulEquiv M.isDiscreteFaithful e⟩

/-- The group of a closed surface of genus at least two has no torsion and unique roots. -/
theorem isMulTorsionFree_of_surface (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x₀ : S) :
    IsMulTorsionFree (FundamentalGroup S x₀) := by
  obtain ⟨ρ, hρ⟩ := exists_isDiscreteFaithful_of_surface hS hg x₀
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x₀
  refine Hyperbolic.FuchsianSurface.isMulTorsionFree_of_injective ρ hρ.1 fun x n hn hx => ?_
  exact (map_eq_one_iff e e.injective).1
    (Surface.eq_one_of_pow_eq_one_surfaceRelator hg hn (by rw [← map_pow, hx, map_one]))

/-- A positive homomorphism of a closed surface group is completely reducible. -/
theorem isAdReductive_of_isPositiveRep_of_surface (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (x₀ : S) {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀) {m : ℕ}
    {ρ : FundamentalGroup S x₀ →* RealPGL m} (hρ : IsPositiveRep ρ₀ ρ) : IsAdReductive ρ := by
  have := isMulTorsionFree_of_surface hS hg x₀
  obtain ⟨C, hC, hcov⟩ := isCocompactRep_of_surface hS (by omega) h₀
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x₀
  have : Group.FG (Surface.surfaceGroup g) :=
    Group.fg_iff.2 ⟨_, PresentedGroup.closure_range_of _, Set.finite_range _⟩
  have : Group.FG (FundamentalGroup S x₀) :=
    Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have : Nontrivial (FundamentalGroup S x₀) := by
    let f : Surface.surfaceGroup g →* Multiplicative ℤ :=
      PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd (1 : ℤ)) fun w hw => by
        rw [Set.mem_singleton_iff.1 hw]
        simp [Surface.surfaceRelator, map_list_prod, List.map_ofFn, Function.comp_def]
    refine nontrivial_of_ne (e.symm (PresentedGroup.of (Sum.inl ⟨0, by omega⟩))) 1 fun h => ?_
    rw [e.symm.map_eq_one_iff] at h
    simpa [f] using congrArg f h
  exact isAdReductive_of_isPositiveRep h₀ hC hcov (fun _ h => (isOfFinOrder_iff_eq_one _).1 h) hρ

/-- A discrete faithful homomorphism of a closed surface group to `PGL₂(ℝ)` lies in
`PSL₂(ℝ)`. -/
theorem exists_pslToPGL_comp_eq_of_surface (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (x₀ : S) (ρ : FundamentalGroup S x₀ →* RealPGL 2) (h₀ : IsDiscreteFaithful ρ) :
    ∃ ρ' : FundamentalGroup S x₀ →* PSL(2, ℝ), pslToPGL.comp ρ' = ρ ∧ IsDiscreteFaithful ρ' := by
  obtain ⟨ρ₁, h₁⟩ := exists_isDiscreteFaithful_of_surface hS hg x₀
  have := isMulTorsionFree_of_surface hS hg x₀
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x₀
  exact exists_pslToPGL_comp_eq_of_mulEquiv (by omega) e ρ h₀ ρ₁ h₁

end FurtherTheory

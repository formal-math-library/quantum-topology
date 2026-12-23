/-
Positive representations of a closed surface and its hyperbolic structures.
-/
import Canon.Lemmas.FurtherTheory.HitchinComponentLink
import Canon.Lemmas.FurtherTheory.HitchinSurface
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SurfaceAutomorphism.Hyperbolic
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.Interior
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.ShortTuple
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.SurfaceGroupCentre

/-!
# Hyperbolic structures of a closed surface

A closed surface of genus at least two has a hyperbolic structure, whose holonomy is discrete and
faithful and has no parabolic values.  Positivity can therefore be tested relative to any discrete
and faithful homomorphism.

## Main statements

* `GarsideBaxter.HigherTeichmuller.exists_isHyperbolicHolonomy`
* `GarsideBaxter.HigherTeichmuller.fareySet_eq_empty`
* `GarsideBaxter.HigherTeichmuller.isPositiveRep_iff_of_isOfType`
* `GarsideBaxter.HigherTeichmuller.isPositiveRep_iff_exists_isPositiveEquivariantMap`
-/

open Topology Set FurtherNotions FockGoncharov FurtherTheory
open scoped MatrixGroups UpperHalfPlane LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

/-- A closed surface is a manifold without boundary. -/
theorem isTopologicalManifold_and_boundary_eq_empty (hS : Surface.IsOfType S g 0 0) :
    TopManifold.IsTopologicalManifold 2 S ∧ TopManifold.boundary 2 S = ∅ := by
  obtain ⟨e⟩ := Surface.nonempty_homeomorph_of_isOfType hS
    (Surface.isOfType_of_homeomorph_standard (Homeomorph.refl (Surface.standard g)))
  refine ⟨(TopManifold.isTopologicalManifold_of_forall_exists_euclidean_chart
    (Surface.StandardModel.exists_chart g)).of_homeomorph e.symm,
    TopManifold.boundary_eq_empty_of_forall_exists_chart fun x => ?_⟩
  obtain ⟨φ, hφ⟩ := Surface.StandardModel.exists_chart g (e x)
  exact ⟨e.toOpenPartialHomeomorph.trans φ, ⟨trivial, hφ⟩⟩

/-- A closed orientable surface of genus at least two carries a complete hyperbolic metric, of
finite area. -/
theorem exists_isFiniteAreaUniformization (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) :
    ∃ p : ℍ → S, Teichmuller.IsFiniteAreaUniformization p := by
  obtain ⟨ρ, _, p, -, hρ, ⟨C, hC, hcov⟩, hp, -, -, hsmul⟩ :=
    LagrangianFloer.exists_isQuotientCoveringMap_upperHalfPlane hS hg
  have := hρ.2
  have horb : ∀ z w, p z = p w ↔ ∃ M ∈ ρ.range.comap (QuotientGroup.mk' _), M • z = w := by
    intro z w
    rw [eq_comm, hp.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective (ρ c)
      exact ⟨M, ⟨c, hM.symm⟩, (hsmul c M z hM).symm⟩
    · rintro ⟨M, ⟨c, hc⟩, rfl⟩
      exact ⟨c, hsmul c M z hc.symm⟩
  refine ⟨p, ⟨_, Fuchsian.discreteTopology_comap_mk ρ.range, hp.toIsQuotientMap,
    hp.isCoveringMap.isLocalHomeomorph, horb⟩, (fun M : SL(2, ℝ) => M • UpperHalfPlane.I) '' C,
    eq_univ_of_forall fun x => ?_,
    (hC.image (by fun_prop)).measure_lt_top (μ := MeasureTheory.volume)⟩
  obtain ⟨z, rfl⟩ := hp.surjective x
  obtain ⟨e, rfl⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I z
  obtain ⟨c, M, hM, hMC⟩ := hcov e
  exact ⟨_, ⟨_, hMC, rfl⟩, (horb _ _).2 ⟨M, ⟨c, hM.symm⟩, by
    dsimp only
    rw [← mul_smul, mul_inv_cancel_left]⟩⟩

/-- **A closed surface of genus at least two has a hyperbolic structure.** -/
theorem exists_isHyperbolicHolonomy (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x₀ : S) :
    ∃ ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ), IsHyperbolicHolonomy ρ₀ := by
  have := hS.compactSpace
  have := hS.pathConnectedSpace
  obtain ⟨hS₂, hb⟩ := isTopologicalManifold_and_boundary_eq_empty hS
  have hb' : univ = (TopManifold.boundary 2 S)ᶜ := by rw [hb, compl_empty]
  obtain ⟨p, hp⟩ := exists_isFiniteAreaUniformization
    (hS.of_homeomorph ((Homeomorph.Set.univ S).symm.trans (Homeomorph.setCongr hb'))) hg
  exact exists_isHyperbolicHolonomy_of_isFiniteAreaUniformization hS₂ x₀ hp

/-- A closed surface has no cusp. -/
theorem fareySet_eq_empty (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) {x₀ : S}
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀) :
    fareySet ρ₀ = ∅ := by
  have := isMulTorsionFree_of_surface hS hg x₀
  obtain ⟨C, hC, hcov⟩ := isCocompactRep_of_surface hS (one_le_two.trans hg) h₀
  refine eq_empty_of_forall_notMem fun x ⟨γ, M, hM, hpar, _⟩ => hpar.1 ?_
  have ht : (M : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 = 4 := by
    have := hpar.2
    rw [Matrix.discr_fin_two, M.det_coe] at this
    linarith
  obtain rfl := eq_one_of_trace_sq_eq_four h₀ hC hcov hM ht
  have h1 : ((1 : SL(2, ℝ)) : PSL(2, ℝ)) = M := by rw [hM, map_one]; rfl
  rcases eq_or_eq_neg_of_coe_eq h1 with rfl | rfl
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by rw [map_neg, map_one]; simp⟩

/-- **Positivity on a closed surface**: the positive representations are those that are positive
relative to a given hyperbolic structure, whichever it is. -/
theorem isPositiveRep_iff_of_isOfType (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x₀ : S)
    {ρ₁ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₁ : IsDiscreteFaithful ρ₁) {m : ℕ}
    (ρ : FundamentalGroup S x₀ →* RealPGL m) :
    FockGoncharov.IsPositiveRep ρ ↔ IsPositiveRep ρ₁ ρ := by
  have := hS.compactSpace
  have := isMulTorsionFree_of_surface hS hg x₀
  have hS₂ := (isTopologicalManifold_and_boundary_eq_empty hS).1
  have hcoc := fun {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} =>
    isCocompactRep_of_surface hS (one_le_two.trans hg) (ρ₀ := ρ₀)
  constructor
  · rintro ⟨ρ₀, h₀, Ψ, heq, hpos⟩
    have h₀' := h₀.isDiscreteFaithful hS₂
    exact (isPositiveRep_congr h₀' (hcoc h₀') h₁ (hcoc h₁) ρ).1
      (isPositiveRep_iff.2 ⟨Ψ, fun γ M A hM hA x hx => heq γ M A hM hA x (.inr hx),
        fun n x _ hx => hpos n x fun i => .inr (hx i)⟩)
  · intro h
    obtain ⟨ρ₀, h₀⟩ := exists_isHyperbolicHolonomy hS hg x₀
    have h₀' := h₀.isDiscreteFaithful hS₂
    obtain ⟨Ψ, heq, hpos⟩ := isPositiveRep_iff.1
      ((isPositiveRep_congr h₀' (hcoc h₀') h₁ (hcoc h₁) ρ).2 h)
    refine ⟨ρ₀, h₀, Ψ, ?_, ?_⟩ <;> rw [fareySet_eq_empty hS hg h₀', empty_union]
    · exact heq
    · exact fun n x => isPositiveTuple_of_three_le (infinite_geodesicEndpoints (hcoc h₀')) hpos

/-- The positive representations of a closed surface are those with a positive equivariant map on
the cyclic set of a given hyperbolic structure, whichever it is. -/
theorem isPositiveRep_iff_exists_isPositiveEquivariantMap (hS : Surface.IsOfType S g 0 0)
    (hg : 2 ≤ g) (x₀ : S) {ρ₁ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₁ : IsDiscreteFaithful ρ₁)
    {m : ℕ} (ρ : FundamentalGroup S x₀ →* RealPGL m) :
    FockGoncharov.IsPositiveRep ρ ↔ ∃ Ψ, IsPositiveEquivariantMap ρ₁ ρ Ψ := by
  have := isMulTorsionFree_of_surface hS hg x₀
  have hcoc := isCocompactRep_of_surface hS (one_le_two.trans hg) h₁
  rw [isPositiveRep_iff_of_isOfType hS hg x₀ h₁, isPositiveRep_iff]
  refine exists_congr fun Ψ => ?_
  rw [IsPositiveEquivariantMap, fareySet_eq_empty hS hg h₁, empty_union]
  exact and_congr_right fun _ => ⟨fun h n x => isPositiveTuple_of_three_le
    (infinite_geodesicEndpoints hcoc) h, fun h n x _ => h n x⟩

end GarsideBaxter.HigherTeichmuller

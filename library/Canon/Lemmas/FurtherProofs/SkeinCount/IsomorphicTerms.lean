/-
Lemmas only: weights and contributions do not depend on the parametrisation of a curve.
-/
import Canon.Lemmas.FurtherProofs.OoguriVafa.Reparametrise

/-!
# Weights and contributions of isomorphic bare maps

A perturbation gives isomorphic bare maps the same branches, up to order.  So isomorphic solutions
have the same weights and the same contributions to the skein-valued count, for every perturbation.

## Main results

* `Supplements.SkeinCount.hasWeight_iff_of_isIsomorphic`: the weights.
* `Supplements.SkeinCount.hasTerm_iff_of_isIsomorphic`: the contributions.
-/

open AlgebraicTopology Filter Set SkeinCount Topology
open BorderedRiemannSurface (IsBiholomorphism)
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.SkeinCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- The inverse of an isomorphism of bare maps. -/
private theorem toFun_comp_symm {L : Set X} {u v : BareMap L}
    {e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier} (h : v.toFun ∘ e = u.toFun) :
    u.toFun ∘ e.symm = v.toFun := by
  rw [← h]
  exact funext fun q => congrArg v.toFun (e.apply_symm_apply q)

/-- Isomorphic bare maps solve the same branches of a perturbation, in another order. -/
theorem isHolomorphic_branch_iff {L : Set X} (Λ : Perturbation σ J L) {u v : BareMap L}
    {e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier} (he : IsBiholomorphism e)
    (h : v.toFun ∘ e = u.toFun) {k l : Fin Λ.number}
    (hkl : ∀ p x, Λ.branch v l (e p) x = Λ.branch u k p x) :
    u.IsHolomorphic (Λ.branch u k) ↔ v.IsHolomorphic (Λ.branch v l) := by
  have h1 : (fun p => Λ.branch u k (e.symm p)) = Λ.branch v l :=
    funext fun p => funext fun x => by rw [← hkl, e.apply_symm_apply]
  have h2 : (fun p => Λ.branch v l (e p)) = Λ.branch u k := funext fun p => funext fun x => hkl p x
  exact ⟨fun hu => h1 ▸ hu.comp he.symm (toFun_comp_symm h)
      fun p => (Λ.isTamed_branch u k p).comp_self,
    fun hv => h2 ▸ hv.comp he h fun p => (Λ.isTamed_branch v l p).comp_self⟩

variable [FiniteDimensional ℝ E] {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation F)} {𝔰 : Manifold.SpinStructureB _ p₀}
  {B : Brane J i 𝔰} {Λ : Perturbation σ J (range i)} {u v : BareMap (range i)}

/-- **Isomorphic bare maps have the same weights**, for every perturbation. -/
theorem hasWeight_iff_of_isIsomorphic (h : u.IsIsomorphic v) {w : ℚ} :
    HasWeight 𝔰 Λ u w ↔ HasWeight 𝔰 Λ v w := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨fun hu => hu.comp he.symm (toFun_comp_symm h), fun hv => hv.comp he h⟩

/-- **Isomorphic bare maps contribute alike** to the skein-valued count, for every perturbation. -/
theorem hasTerm_iff_of_isIsomorphic (h : u.IsIsomorphic v) {hJ : IsAlmostComplexStructure J}
    {y : CountSkein F} : HasTerm B Λ u hJ y ↔ HasTerm B Λ v hJ y := by
  have h' : v.IsIsomorphic u := by
    obtain ⟨e, he, h⟩ := h
    exact ⟨e.symm, he.symm, toFun_comp_symm h⟩
  exact ⟨fun hu => hu.of_isIsomorphic (by assumption),
    fun hv => hv.of_isIsomorphic (by assumption)⟩

end Supplements.SkeinCount

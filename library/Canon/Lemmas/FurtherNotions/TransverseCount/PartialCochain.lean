/-
Cochains pulled back along a map that is defined on a subset.
-/
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.Duality.Support

/-!
# Pull-back along a partial map

A cochain `θ` of `Z` and a continuous map `c` from a subset `N` of `X` to `Z` give a cochain of `X`
with the values of `θ` on the images of the simplices of `N` and the value zero on all others.

## Main definition and results

* `AlgebraicTopology.partialPullback c θ`: the cochain.
* `AlgebraicTopology.singularCochainMap_partialPullback`: its pull-back along maps to `N`.
-/

noncomputable section

namespace AlgebraicTopology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {N : Set X}
  {k : ℕ}

/-- The cochain with the values of `θ` on the images of the simplices of `N` under `c`. -/
def partialPullback (c : C(↥N, Z)) (θ : singularCochain Z ℤ k) : singularCochain X ℤ k :=
  extendByZero N (singularCochainMap ℤ ℤ k c θ)

theorem singularCochainMap_subsetInclusion_partialPullback (c : C(↥N, Z))
    (θ : singularCochain Z ℤ k) :
    singularCochainMap ℤ ℤ k (subsetInclusion N) (partialPullback c θ) =
      singularCochainMap ℤ ℤ k c θ :=
  funext fun τ => extendByZero_singularSimplexMap _ τ

/-- **The pull-back along a map to `N`.** -/
theorem singularCochainMap_partialPullback (c : C(↥N, Z)) (θ : singularCochain Z ℤ k)
    (f : C(Y, ↥N)) :
    singularCochainMap ℤ ℤ k ((subsetInclusion N).comp f) (partialPullback c θ) =
      singularCochainMap ℤ ℤ k (c.comp f) θ := by
  rw [singularCochainMap_comp, singularCochainMap_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    singularCochainMap_subsetInclusion_partialPullback]

/-- The pull-back of a cocycle is a cocycle on `N`. -/
theorem isVanishingOn_singularCoboundary_partialPullback (c : C(↥N, Z)) {θ : singularCochain Z ℤ k}
    (hθ : singularCoboundary ℤ Z ℤ k θ = 0) :
    IsVanishingOn (singularCoboundary ℤ X ℤ k (partialPullback c θ)) N := by
  refine (isVanishingOn_iff_comp_singularSimplexMap _).2 fun τ => ?_
  have h := singularCochainMap_singularCoboundary (R := ℤ) (A := ℤ) k (subsetInclusion N)
    (partialPullback c θ)
  rw [singularCochainMap_subsetInclusion_partialPullback, ← singularCochainMap_singularCoboundary,
    hθ, map_zero] at h
  exact congrFun h τ

/-- The pull-back vanishes where `θ` vanishes. -/
theorem IsVanishingOn.partialPullback {c : C(↥N, Z)} {θ : singularCochain Z ℤ k} {S : Set Z}
    (hθ : IsVanishingOn θ S) {T : Set X} (hT : ∀ x : ↥N, (x : X) ∈ T → c x ∈ S) :
    IsVanishingOn (AlgebraicTopology.partialPullback c θ) (N ∩ T) := fun σ hσ => by
  rw [AlgebraicTopology.partialPullback, extendByZero_apply_of_mem _ σ fun t => (hσ t).1]
  exact hθ.singularCochainMap ℤ c _ fun t => hT _ (by rw [toMap_restrictSimplex]; exact (hσ t).2)

end AlgebraicTopology

/-
Official instanton homology from instanton homology modulo two over the orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Independence
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Exact
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularSlice

/-!
# Homology of marked bifolds

If for some data the bundle over the orbifold of a marked connection has homology modulo two, then
the marked bifold has instanton homology.

## Main result

* `FurtherProofs.Orbifold.Official.nontrivial_homology`
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb

namespace FurtherProofs.Orbifold.Official

open OrbifoldSpace

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {K U w : Set M}

/-- **Homology of a marked bifold**, if one of its bundles has homology over the orbifold. -/
theorem nontrivial_homology {a : FloerData (𝓡 3) K U w} (hf : IsFree a)
    (hA : ∀ i, Convex ℝ (a.atlas.domain i))
    (ha : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (Bifold a.atlas)))ᶜ)
    {c : MarkedConnection a.atlas U w} {Y : ModTwoSlice} (hY : ¬ Y.IsExact)
    {j : OpenPartialHomeomorph (Bifold a.atlas) Y.datum.Slice} (hj : j.source = univ)
    (hj' : j.target = univ)
    (hp : (metricFrame a.metric a.isOriented hA).IsPositive Y.datum.frame j)
    {V : Bifold a.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hV : ∀ x p q, V x (p * q) = V x p * V x q)
    (hc : (quaternionBundle a.metric a.isOriented hA c.isConnection).IsCovered
      Y.datum.bundle.toMetricBundle j V) : Nontrivial a.homology := by
  obtain ⟨S, hS, hN, hN'⟩ := exists_isRegularModTwo a hA ha c
  by_contra h0
  rw [not_nontrivial_iff_subsingleton] at h0
  obtain ⟨Γ, hΓ⟩ := exists_isQuotient hS hf hN
  have h1 : a.differential.ker ≤ a.differential.range := fun v hv =>
    (Submodule.Quotient.mk_eq_zero a.boundaries (x := ⟨v, hv⟩)).1 (h0.elim _ _)
  exact hY ((hΓ.isExact hN' h1).of_isCovered (φ := j) hj hj' hp hV hc)

end FurtherProofs.Orbifold.Official

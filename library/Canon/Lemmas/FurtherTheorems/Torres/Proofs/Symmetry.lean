/-
The symmetry of the Alexander polynomial of a link in an integral homology 3-sphere.
-/
import Canon.Lemmas.FurtherTheorems.Torres.Proofs.ClosurePresentation
import Canon.Lemmas.FurtherTheorems.Torres.Symmetry
import Canon.Lemmas.FurtherTheorems.TorresFormula.LinkHomology

/-!
# The symmetry of the Alexander polynomial in a homology sphere

The group of a link with at least two components in an integral homology 3-sphere is read on a
closed braid, some components of which are killed; the order of its Alexander module is symmetric
whatever the classes of the killed components are.

## Main result

* `FurtherTheorems.TorresFormula.IsAlexanderPolynomial.associated_mapDomain_neg`
-/

open scoped Manifold ContDiff
open AddMonoidAlgebra FundamentalGroup FurtherTheorems.Torres

namespace FurtherTheorems.TorresFormula

/-- **Torres symmetry in a homology sphere.**  Inverting the variables changes an Alexander
polynomial of a link with at least two components by a unit. -/
theorem IsAlexanderPolynomial.associated_mapDomain_neg {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} (hn : 2 ≤ n) {L : Knot.Link (𝓡 3) M n}
    {Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)} (hΔ : IsAlexanderPolynomial o L Δ) :
    Associated (mapDomain (fun s => -s) Δ) Δ := by
  have hM := hΔ.1
  have := hM.2.2.1
  have := hM.2.2.2.2.1
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  obtain ⟨T, hT⟩ := exists_tube_preservesOrientation L o
  have := isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_complement_of_tube T)
  let x : L.complement := Classical.arbitrary _
  obtain ⟨N, k, w, f, e, π, T', hT', hf, -, hfe, hπ, hπker, hmerπ, -⟩ :=
    exists_closurePresentation (M := ⟨M, o⟩) (by omega) hT x
  obtain ⟨ψ, hψ, hker, hmer⟩ := exists_monoidHom_meridianCurve hM o T' x
  have hψe : ∀ c, ψ (π (FreeGroup.of (e c))) = Multiplicative.ofAdd (-Pi.single c 1) := fun c => by
    have h := hmer c _ (hmerπ c)
    rwa [map_inv, inv_eq_iff_eq_inv] at h
  have h := associated_mapDomain_neg_of_single hf hπ hπker hψ
    (i₀ := ⟨0, by omega⟩) (i₁ := ⟨1, by omega⟩) (by simp) (hψe _) (hψe _) (fun i => hfe i _)
    ((isAlexanderPolynomial_iff_isOrder hM ψ hψ hker
      (fun i g hg => hmer i g (hg.representsLoop hT')) Δ).1 hΔ)
  exact (((associated_mapDomain_neg_iff Δ _).1 (Associated.refl _)).trans h).symm

end FurtherTheorems.TorresFormula

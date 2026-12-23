import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Bijective
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.LinkImage

/-!
# The complex of a closed braid as a model of the pair of the sphere and a knot

The complex of a braid word is glued onto the 3-sphere so that the union of its edges of zero total
is any given knot that a homeomorphism of the sphere makes from the closed braid.

## Main results

* `FurtherTheory.BraidComplexPair.linkSet_trans`: the link moves with the gluing map;
* `FurtherTheory.BraidComplexPair.exists_linkSet_eq`: the model of the pair.
-/

noncomputable section

open TuraevViro QuantumHyperbolic.BraidComplex
open scoped Manifold

namespace FurtherTheory.BraidComplexPair

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The link of the complex moves with the map onto which the complex is glued. -/
theorem linkSet_trans {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    (φ : GluedSpace (side w) (perm w) (fun _ _ => False) ≃ₜ M) (f : M ≃ₜ M') :
    linkSet w (φ.trans f) = f '' linkSet w φ := by
  ext p
  constructor
  · rintro ⟨t, a, b, hab, hmem, r, rfl⟩
    exact ⟨_, ⟨t, a, b, hab, hmem, r, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, a, b, hab, hmem, r, rfl⟩, rfl⟩
    exact ⟨t, a, b, hab, hmem, r, rfl⟩

variable {w}

/-- **The model of the pair of the sphere and a knot**: if a homeomorphism of the sphere carries a
closed braid, two letters of which cross the first two strands, to a knot, then the complex of the
braid is glued onto the sphere with that knot as its link. -/
theorem exists_linkSet_eq (hn : 2 ≤ n) (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k)
    (h2 : ∃ c c' : Fin w.length, c ≠ c' ∧ gen w c = 0 ∧ gen w c' = 0) {m : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : Braid.IsClosedBraid w L)
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hg : g '' L.toSphere.carrier = K) :
    ∃ φ : GluedSpace (side w) (perm w) (fun _ _ => False) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, linkSet w φ = K := by
  obtain ⟨f, -, hf⟩ := exists_homeomorph_toSphere_carrier hgen hn (sphereHomeo w hn hgen)
    (coe_sphereHomeo hgen hn) hL h2
  exact ⟨((sphereHomeo w hn hgen).trans f).trans g, by
    rw [linkSet_trans, linkSet_trans, hf, hg]⟩

end FurtherTheory.BraidComplexPair

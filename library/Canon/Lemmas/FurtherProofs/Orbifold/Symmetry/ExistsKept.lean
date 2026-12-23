/-
Regular perturbations over closed three-orbifolds which automorphisms keep.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ExistsRegular
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.InvariantRegular

/-!
# Regular perturbations which automorphisms keep

Let the flat connections on a bundle over a closed three-orbifold be irreducible over a region.
Finitely many automorphisms keep some perturbation with non-degenerate critical connections.  Some
perturbation with regular trajectories, which they need not keep, has the same critical connections.
The automorphisms which are gauge transformations over the region are symmetries of both.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.exists_isSymmetryGroup_of_isTurn`
-/

open scoped Manifold Quaternion

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- **Regular perturbations which finitely many automorphisms keep** exist if the flat connections
are irreducible over a region.  Some perturbation with the same critical connections has regular
trajectories. -/
theorem SliceDatum.exists_isSymmetryGroup_of_isTurn (N : SliceDatum (𝓡 3)) [ConnectedSpace N.Slice]
    (hN : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N.Slice))ᶜ) {R : Set N.Slice} (hR : IsOpen R)
    (hR' : IsPreconnected R) (hR0 : R.Nonempty)
    (hirr : ∀ a, (0 : SliceTerm N.bundle).IsCritical a → N.bundle.IsIrreducibleOver R a)
    {κ : Type*} [Finite κ] {Φ : κ → N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : κ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : ∀ k, N.bundle.IsTurn N.bundle (Φ k) (b k)) :
    ∃ S₀ S : SliceTerm N.bundle,
      let N₀ : SliceDatum (𝓡 3) := { N with term := S₀ }
      let N' : SliceDatum (𝓡 3) := { N with term := S }
      S₀.IsSmoothTerm ∧ S₀.IsRegular ∧ (∀ k, (h k).Keeps S₀.toFun) ∧
        N₀.IsSymmetryGroup (N.bundle.innerOver R) ∧ S.IsSmoothTerm ∧ S.IsRegular ∧
          (∀ x, N'.perturbation.problem.IsRegularTo {z | z.2 ∈ N'.cylinder.withLimits x} 2) ∧
            N'.IsSymmetryGroup (N.bundle.innerOver R) ∧ ∀ a, S.IsCritical a ↔ S₀.IsCritical a := by
  obtain ⟨U, o, e, hU, hY⟩ := exists_trivialization hN fun _ : Unit => N.bundle
  let Y : TwinBundle N.frame e R := ⟨N.bundle, (hY ()).some, 1, isSign_one⟩
  obtain ⟨π, -, h1⟩ := Y.exists_isRegular_of_isTurn hU hR hR' hR0 hirr h one_pos 0
  obtain ⟨S₀, hS₀⟩ := Y.exists_isTerm π
  obtain ⟨hr, hk, hi⟩ := h1 S₀ hS₀
  obtain ⟨S, hS, hSr, ht, hs, h0⟩ := N.exists_isFreeSymmetry_of_isTerm hR hR' hR0 hU _ hS₀ hr hi
  exact ⟨S₀, S, hS₀.isSmoothTerm, hr, hk, isSymmetryGroup_innerOver fun h hU => ⟨hS₀.keeps h hU,
    fun hB he => h.isInner_of_isGaugeEquivalent hR hR0 hU hB.1 (hi _ hB) he⟩, hS, hSr, ht,
      isSymmetryGroup_innerOver hs, h0⟩

end FurtherProofs.Orbifold

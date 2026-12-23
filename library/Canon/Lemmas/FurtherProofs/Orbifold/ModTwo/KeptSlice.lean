/-
Regular data over closed three-orbifolds which automorphisms keep.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideClocks
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Orbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Detects
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ExistsRegular

/-!
# Regular data which automorphisms keep

Let the flat connections on a bundle over a closed three-orbifold be irreducible over a region.
Perturbations by twin traces, whose second loops lie in the region, make the critical connections
and the trajectories regular.  All automorphisms which are the identity over the region keep these
perturbations.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.exists_isRegularModTwo`
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

namespace SliceDatum

/-- **Regular data** exist which all automorphisms keep that are the identity over a region, if the
flat connections are irreducible over the region.  If these are non-degenerate then they stay the
critical connections. -/
theorem exists_isRegularModTwo (N : SliceDatum (𝓡 3)) [ConnectedSpace N.Slice]
    (hN : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N.Slice))ᶜ) {R : Set N.Slice} (hR : IsOpen R)
    (hR' : IsPreconnected R) (hR0 : R.Nonempty)
    (hirr : ∀ a, (0 : SliceTerm N.bundle).IsCritical a → N.bundle.IsIrreducibleOver R a)
    {Γ : Type*} {U : Γ → N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : Γ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : ∀ g, N.bundle.IsTurn N.bundle (U g) (b g)) (hU : ∀ g, ∀ x ∈ R, U g x = .refl ℝ ℍ[ℝ]) :
    ∃ S : SliceTerm N.bundle, let N' : SliceDatum (𝓡 3) := { N with term := S }
      N'.IsRegularModTwo ∧ N'.cylinder.IsRegularUpTo N'.perturbation 2 ∧
        (∀ g, N'.IsFreeSymmetry (h g)) ∧ ((0 : SliceTerm N.bundle).IsRegular →
          ∀ a, S.IsCritical a ↔ (0 : SliceTerm N.bundle).IsCritical a) := by
  obtain ⟨S, hS, hr, key, hf, h0⟩ := N.exists_isFreeSymmetry hN hR hR' hR0 hirr
  let N' : SliceDatum (𝓡 3) := { N with term := S }
  have : ConnectedSpace N'.Slice := ‹_›
  have hr' : N'.term.IsRegular := hr
  refine ⟨S, ⟨this, hS, hr, fun x z hz L hL hF hk => key x z hz L hL hF (hk.trans one_le_two), ?_,
    exists_isClock (N := N') hN hr'⟩, isRegularUpTo hr' zero_le_two key, fun g => hf (h g)
      ⟨⟨b g, (h g).isBundleMap⟩, 1, fun x hx => ⟨QuaternionBundle.isSmooth_one.isSmoothAt x,
        norm_one, fun q => by simp [hU g x hx]⟩⟩, h0⟩
  exact (N'.exists_keeps_detectsAt hN (Γ := Empty) (u := fun g => g.elim) (c := fun g => g.elim)
      (fun g => g.elim) fun g => g.elim).imp fun _ h => ⟨h.1, fun S hS => (h.2.1 S hS).1,
        fun b hb h0 => h.2.2 b hb h0 fun g => g.elim⟩

end SliceDatum

end FurtherProofs.Orbifold

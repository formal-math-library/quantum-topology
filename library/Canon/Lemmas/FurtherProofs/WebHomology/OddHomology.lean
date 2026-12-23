/-
Bundles with an odd number of orbits of critical connections have instanton homology.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ExistsSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Seen
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideClocks
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideDetects
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideFull
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ExactOrbits
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Exists

/-!
# Homology by an odd number of orbits

Let automorphisms of a bundle over a closed three-orbifold be symmetries of a regular perturbation.
If there is an odd number of orbits of critical connections, then the instanton homology does not
vanish.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.natCard_orbit_congr`: the orbits depend on the critical
  connections only.
* `FurtherProofs.Orbifold.SliceDatum.exists_floerSlice_datum_eq`: data of instanton homology.
* `FurtherProofs.Orbifold.FloerSlice.exists_pairing_of_odd`: a cycle and a cocycle.
-/

open scoped Manifold Quaternion
open Set Matrix

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Perturbations with the same critical connections have equally many orbits. -/
theorem SliceDatum.natCard_orbit_congr {N : SliceDatum (𝓡 3)} {S : SliceTerm N.bundle}
    (h : ∀ A, S.IsCritical A ↔ N.term.IsCritical A)
    (G : Subgroup (N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) :
    Nat.card (SliceDatum.Orbit { N with term := S } G) = Nat.card (N.Orbit G) := by
  let e : {A // S.IsCritical A} ≃ {A // N.term.IsCritical A} := Equiv.subtypeEquivRight h
  let q : SliceDatum.CriticalClass { N with term := S } ≃ N.CriticalClass :=
    Quotient.congr e fun _ _ => .rfl
  refine Nat.card_congr (Quot.congr q fun x y => ⟨?_, ?_⟩)
  · rintro ⟨u, hu, c, hc, A, B, rfl, rfl, hAB⟩
    exact ⟨u, hu, c, hc, e A, e B, rfl, rfl, hAB⟩
  · rintro ⟨u, hu, c, hc, A, B, hA, hB, hAB⟩
    exact ⟨u, hu, c, hc, e.symm A, e.symm B, q.injective hA, q.injective hB, hAB⟩

/-- **Data of instanton homology** exist over a slice with a one-form without zeros, a regular
perturbation and regular solutions over the cylinder. -/
theorem SliceDatum.exists_floerSlice_datum_eq {N : SliceDatum (𝓡 3)} [ConnectedSpace N.Slice]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N.Slice] (hJ : IsLocallyDouble (𝓡 3) N.Slice)
    (hX : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N.Slice))ᶜ)
    {w : N.Slice → PiLp 2 fun _ : Fin 3 => ℝ}
    (hw : (MetricBundle.trivial N.frame ℝ).forms.IsSmooth w) (hw0 : ∀ x, w x ≠ 0)
    (hN : N.term.IsSmoothTerm) (hr : N.term.IsRegular)
    (hR : ∀ x : ∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).CriticalClass,
      N.perturbation.problem.IsRegularTo {z | z.2 ∈ N.cylinder.withLimits x} 2) :
    ∃ M : FloerSlice, M.datum = N := by
  have : SecondCountableTopology N.Slice := secondCountableTopology_quotient (𝓡 3) N.Slice
  obtain ⟨U, o, e, hU, hV⟩ := exists_trivialization hX fun _ : Unit => N.bundle
  obtain ⟨V⟩ := hV ()
  have hw' : (MetricBundle.trivial N.frame ℝ).forms.IsSmooth fun x => ‖w x‖⁻¹ • w x :=
    InstantonKnot.MetricBundle.isSmooth_iff.2 fun y =>
      (InstantonKnot.MetricBundle.IsSmoothAt.inv_norm_smul
        (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hw y) (hw0 _)).2
  obtain ⟨u, hu⟩ := SliceDatum.exists_unitForm_of_isSmooth (N := N) hw' fun x => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw0 x))]
  obtain ⟨M, hM⟩ := SliceDatum.exists_floerSlice_of_isRegularTo hJ hN hr hR
    (V.isWide hU).exists_countable_detects (SliceDatum.exists_isClock hX hr) (u := u)
      (by rwa [SliceDatum.UnitForm.IsSmooth, hu])
  exact ⟨M, congrArg Sigma.fst hM⟩

/-- **An odd number of orbits** of critical connections gives a cycle which pairs with a cocycle. -/
theorem FloerSlice.exists_pairing_of_odd {M : FloerSlice}
    {G : Subgroup (M.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} (hG : M.datum.IsSymmetryGroup G)
    (h : Odd (Nat.card (M.datum.Orbit G))) : ∃ (p q : ZMod 2) (χ η : M.Generator → ℂ),
      M.IsCycle p χ ∧ M.IsCocycle q η ∧ ∑ s, χ s * η s ≠ 0 := by
  by_contra! h1
  refine Nat.not_even_iff_odd.2 h (even_natCard_orbit hG fun a ha => ?_)
  choose b hb using fun p => M.exists_eq_vecMul fun q η => h1 p q _ η
    ⟨InstantonKnot.isInDegree_degreePart M.degree p a, InstantonKnot.degreePart_vecMul_eq_zero
      M.degree_of_complexDifferential_ne_zero ha p⟩
  refine ⟨∑ p, b p, ?_⟩
  rw [sum_vecMul, ← InstantonKnot.sum_degreePart M.degree a]
  exact Finset.sum_congr rfl fun p _ => hb p

end FurtherProofs.Orbifold

/-
Orbits of connections over an orbifold which are closed.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Separation
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SymmetricFields

/-!
# Closed orbits

A group of automorphisms of a bundle acts on the gauge classes of connections.  If an orbit consists
of finitely many classes, it is closed for convergence in `L²` on compact sets.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.areSymmetric_of_forall_exists`
-/

open scoped Manifold Quaternion ENNReal NNReal Topology
open Set Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {𝒰 : Subgroup (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {A B : M → FormSpace}

/-- **Orbits of finitely many gauge classes are closed.** -/
theorem areSymmetric_of_forall_exists (h𝒰 : F.innerAutomorphisms ≤ 𝒰) (hA : F.theory.IsField A)
    (hB : F.theory.IsField B) {S : Set (M → FormSpace)} (hS : S.Finite)
    (hSA : ∀ C, F.AreSymmetric 𝒰 A C → ∃ D ∈ S, F.IsGaugeEquivalent D C)
    (h : ∀ K, IsCompact K → ∀ δ : ℝ≥0, 0 < δ → ∃ C, F.AreSymmetric 𝒰 A C ∧
      eLpNorm (fun x => C x - B x) 2 (T.volume.restrict K) ≤ δ) : F.AreSymmetric 𝒰 A B := by
  by_contra hAB
  have key (D : M → FormSpace) : ∃ (K : Set M) (δ : ℝ≥0), IsCompact K ∧ 0 < δ ∧ ∀ C,
      F.AreSymmetric 𝒰 A C → F.IsGaugeEquivalent D C →
        δ ≤ eLpNorm (fun x => C x - B x) 2 (T.volume.restrict K) := by
    by_cases hD : ∃ C, F.AreSymmetric 𝒰 A C ∧ F.IsGaugeEquivalent D C
    · obtain ⟨_, ⟨U, hU, b, h, rfl⟩, hDC⟩ := hD
      have hC := h.isField_carry.2 hA
      have hDs : F.forms.IsSmooth D := by
        obtain ⟨v, hv, rfl⟩ := hDC.symm
        exact (hC.1.gaugeTransform hv).1
      obtain ⟨K, δ, hK, hδ, h1⟩ := exists_le_eLpNorm_gaugeTransform_sub hDs hB.1.1 fun hDB =>
        hAB (.trans ⟨U, hU, b, h, rfl⟩
          (areSymmetric_of_isGaugeEquivalent h𝒰 hC hB (hDC.symm.trans hDB)))
      refine ⟨K, δ, hK, hδ, ?_⟩
      rintro _ - ⟨u, hu, rfl⟩
      exact h1 u fun x _ => ⟨hu.1.isSmoothAt x, hu.2 x⟩
    · exact ⟨∅, 1, isCompact_empty, one_pos, fun C hC hDC => (hD ⟨C, hC, hDC⟩).elim⟩
  choose K δ hK hδ hKδ using key
  obtain ⟨δ₀, h1, h2⟩ := ((hS.eventually_all.2 fun D _ =>
    (eventually_lt_nhds (hδ D)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ≥0)) (s := Ioi 0))).exists
  obtain ⟨C, hC, h3⟩ := h (⋃ D ∈ S, K D) (hS.isCompact_biUnion fun D _ => hK D) δ₀ h2
  obtain ⟨D, hD, hDC⟩ := hSA C hC
  refine (h1 D hD).not_ge (ENNReal.coe_le_coe.1 ((hKδ D C hC hDC).trans
    ((eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl)).trans h3)))
  exact subset_biUnion_of_mem (u := K) hD

end FurtherProofs.Orbifold.QuaternionBundle

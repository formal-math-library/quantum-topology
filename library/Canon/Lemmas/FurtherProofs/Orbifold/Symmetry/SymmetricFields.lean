/-
Fields which automorphisms of bundles over orbifolds carry to each other.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.InnerMap
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.MovedLimits

/-!
# Fields which correspond under automorphisms

Modulo the automorphisms in a group which contains the gauge transformations, two fields are
equivalent if one automorphism in the group carries the one to the other.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.AreSymmetric.symm`,
  `FurtherProofs.Orbifold.QuaternionBundle.AreSymmetric.trans`
* `FurtherProofs.Orbifold.QuaternionBundle.isGaugeEquivalent_coarsen_iff`: **equivalent fields**.
-/

open scoped Manifold Quaternion
open FurtherProofs.InstantonKnot (formMap formMap_formMap formMap_one_apply norm_formMap_one)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {𝒰 : Subgroup (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {A B C : M → FormSpace}

theorem AreSymmetric.trans : F.AreSymmetric 𝒰 A B → F.AreSymmetric 𝒰 B C →
    F.AreSymmetric 𝒰 A C := by
  rintro ⟨U, hU, b, h, rfl⟩ ⟨V, hV, c, h', rfl⟩
  obtain ⟨d, h'', h1⟩ := h.exists_mul h'
  exact ⟨U * V, mul_mem hU hV, d, h'', h1 A⟩

variable (F 𝒰) in
/-- An automorphism carries the one-form `A` to `B`, perhaps by an unbounded shift. -/
private def AreCarried (A B : M → FormSpace) : Prop :=
  ∃ U ∈ 𝒰, ∃ b, F.IsBundleMap F (.refl M) U (fun _ => 1) b ∧
    ∀ x, B x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x

private theorem AreCarried.trans (h : F.AreCarried 𝒰 A B) (h' : F.AreCarried 𝒰 B C) :
    F.AreCarried 𝒰 A C := by
  obtain ⟨U, hU, b, hb, h⟩ := h
  obtain ⟨V, hV, c, hc, h'⟩ := h'
  have h1 := hc.trans hb
  simp only [OpenPartialHomeomorph.refl_trans, mul_one] at h1
  refine ⟨U * V, mul_mem hU hV, _, h1, fun x => ?_⟩
  rw [h' x, h x, map_add, formMap_formMap, mul_one, add_assoc, add_comm _ (c x)]
  rfl

variable [I.Boundaryless]

theorem AreSymmetric.symm : F.AreSymmetric 𝒰 A B → F.AreSymmetric 𝒰 B A := by
  rintro ⟨U, hU, b, h, rfl⟩
  exact ⟨U⁻¹, inv_mem hU, _, h.symm, h.carry.injective h.carry_symm_carry⟩

private theorem AreCarried.symm (h : F.AreCarried 𝒰 A B) : F.AreCarried 𝒰 B A := by
  obtain ⟨U, hU, b, hb, h⟩ := h
  have h1 := hb.symm (MetricBundle.AgreesAlong.refl F.toMetricBundle).isPositive
  simp only [inv_one] at h1
  refine ⟨U⁻¹, inv_mem hU, _, h1, fun x => ?_⟩
  rw [h x, map_add, formMap_formMap]
  show A x = formMap (1 * 1) ((U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (A x) +
    formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b x) + -formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b x)
  simp

/-- **Equivalent fields** modulo the automorphisms in a group which contains the gauge
transformations. -/
theorem isGaugeEquivalent_coarsen_iff (h𝒰 : F.innerAutomorphisms ≤ 𝒰) (hA : F.theory.IsField A)
    (hB : F.theory.IsField B) :
    (F.theory.coarsen (F.AreSymmetric 𝒰)).IsGaugeEquivalent A B ↔ F.AreSymmetric 𝒰 A B := by
  have hinner {A B : M → FormSpace} (h : F.IsGaugeEquivalent A B) : F.AreCarried 𝒰 A B := by
    obtain ⟨v, hv, rfl⟩ := h
    obtain ⟨K, hK, hKv⟩ := F.exists_mem_innerAutomorphisms hv
    have h0 := ne_zero_of_mem_gaugeGroup hv
    have h1 (x : M) (q : ℍ[ℝ]) : (K x).symm q = (v x)⁻¹ * q * v x :=
      (K x).symm_apply_eq.2 (by simp [hKv, mul_assoc, h0])
    refine ⟨K, h𝒰 hK, _, isBundleMap_of_mem_gaugeGroup hv h1, fun x => PiLp.ext fun i => ?_⟩
    rw [gaugeTransform_apply, PiLp.add_apply, gaugeTransform_apply, formMap_one_apply]
    simp [h1]
  refine ⟨fun h => ?_, fun h => .rel _ _ (.inr h)⟩
  have h1 : F.AreCarried 𝒰 A B := by
    clear hA hB
    induction h with
    | rel A B h =>
      refine h.elim hinner ?_
      rintro ⟨U, hU, b, h', rfl⟩
      exact ⟨U, hU, b, h'.isBundleMap, h'.carry_apply A⟩
    | refl A => exact hinner (.refl A)
    | symm A B _ h => exact h.symm
    | trans A B C _ _ h h' => exact h.trans h'
  obtain ⟨U, hU, b, hb, h2⟩ := h1
  obtain ⟨C, hC⟩ := hA.2
  obtain ⟨D, hD⟩ := hB.2
  refine ⟨U, hU, b, ⟨hb, D + C, fun x => ?_⟩, funext fun x =>
    (IsTurn.carry_apply _ A x).trans (h2 x).symm⟩
  rw [eq_sub_of_add_eq' (h2 x).symm]
  exact (norm_sub_le _ _).trans (add_le_add (hD x) ((norm_formMap_one _ _).trans_le (hC x)))

/-- Gauge equivalent fields correspond under the automorphisms. -/
theorem areSymmetric_of_isGaugeEquivalent (h𝒰 : F.innerAutomorphisms ≤ 𝒰)
    (hA : F.theory.IsField A) (hB : F.theory.IsField B) (h : F.IsGaugeEquivalent A B) :
    F.AreSymmetric 𝒰 A B :=
  (isGaugeEquivalent_coarsen_iff h𝒰 hA hB).1 (.rel _ _ (.inl h))

end FurtherProofs.Orbifold.QuaternionBundle

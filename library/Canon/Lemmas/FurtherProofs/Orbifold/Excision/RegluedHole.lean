/-
The index over a four-orbifold and bundles which are changed in a small hole.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Reglued
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.OuterExtension
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.ExtendGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.SameBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ConjugationMap
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateEnds

/-!
# The index and bundles which are changed in a small hole

A bundle of quaternion algebras over a four-orbifold with cylindrical ends is glued anew in a small
hole around a point, by a section of norm one around the hole.  If this section extends to the
outside of the hole, then the new bundle is isomorphic to the old one.  So the part of the index
which does not depend on the limits is the same for both.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.ExtendsFrom.exists_forall_innerPart_eq`: the theorem.
-/

open scoped Manifold Quaternion Topology
open Set Filter
open FarTopology.Excision.ParallelFrame (unit_mul_star)
open FurtherProofs.InstantonKnot.Official (conjugation)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- **Bundles which are changed in small holes** at a point from which gauge transformations extend
have the same index. -/
theorem ExtendsFrom.exists_forall_innerPart_eq {x : M} (hx : F.ExtendsFrom x)
    (W : F.Ends N ε) {C : Set M} (hW : ∀ x, 0 < W.time x → x ∈ C) {Q : Set M} (hQ : Q ∈ 𝓝 x) :
    ∃ B ∈ 𝓝 x, ∀ (T' : MetricFrame I M 4) (F' : QuaternionBundle T') (h : F'.IsRelative F C),
      F'.IsReglued F Q B → ∀ δ, (∀ k, (N k).HasGap δ) →
        (h.ends W hW).innerPart δ = W.innerPart δ := by
  have := locallyCompactSpace_quotient I M
  obtain ⟨B₀, hB₀, hB₀Q, h1⟩ := hx Q hQ
  obtain ⟨B₁, hB₁, hB₁B₀, hB₁c⟩ := local_compact_nhds hB₀
  obtain ⟨R, hR⟩ := hB₁c.bddAbove_image W.isEndSystem.contMDiff.continuous.continuousOn
  replace hR (y) (hy : y ∈ B₁) : W.time y ≤ max R 0 :=
    (hR (mem_image_of_mem _ hy)).trans (le_max_left R 0)
  have hR0 : 0 ≤ max R 0 := le_max_right R 0
  refine ⟨interior B₁, interior_mem_nhds.2 hB₁, fun T' F' h hg δ hδ => ?_⟩
  obtain ⟨P, w, U, b, b', hP, hw, hg⟩ := hg
  obtain ⟨V, g, hV, hg', hVg⟩ := h1 Pᶜ (hP.trans (interior_subset.trans hB₁B₀)) w fun y hy =>
    hw y ⟨not_not.1 hy.2, hy.1⟩
  -- the section is held far out
  obtain ⟨u, hu, huV, hu'⟩ := exists_section_held (Φ := (W.late hR0).toEnd) (W.late hR0).isEndSystem
    (c := fun _ => 2) (fun _ => le_rfl) (K := Pᶜ)
    (fun y hy => sub_nonpos.2 (hR y (interior_subset (hP hy)))) (w := V) fun y hy _ => hV y hy
  -- the isomorphism
  have hconj {s : ℍ[ℝ]} (hs : ‖s‖ = 1) : ∃ S : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], ∀ q, S q = s⁻¹ * q * s := by
    have hs' : ‖s⁻¹‖ = 1 := by rw [norm_inv, hs, inv_one]
    refine ⟨conjugation s⁻¹ hs', fun q => ?_⟩
    show s⁻¹ * q * star s⁻¹ = _
    rw [← inv_eq_of_mul_eq_one_right (unit_mul_star hs').1, inv_inv]
  have hex (y : M) : ∃ S : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (y ∈ P → ∀ q, S q = (u y)⁻¹ * q * u y) ∧
      (y ∈ B₁ → ∀ q, S q = (g y)⁻¹ * U y q * g y) := by
    by_cases hy : y ∈ P
    · obtain ⟨S, hS⟩ := hconj (hu y (not_not.2 hy)).2
      refine ⟨S, fun _ => hS, fun hyB q => ?_⟩
      have h2 : W.time y - max R 0 < 1 := (sub_nonpos.2 (hR y hyB)).trans_lt one_pos
      rw [hS, hg.apply_eq q hy (hB₀Q (hB₁B₀ hyB)), huV y h2, hVg y ⟨hB₁B₀ hyB, not_not.2 hy⟩,
        mul_inv_rev]
      simp only [mul_assoc]
    · have hyB := interior_subset (hP hy)
      obtain ⟨S, hS⟩ := hconj (hg' y (hB₁B₀ hyB)).2
      exact ⟨(U y).trans S, fun h => absurd h hy, fun _ q => hS _⟩
  choose S hS hS' using hex
  have h0 {s : ℍ[ℝ]} (hs : ‖s‖ = 1) : s ≠ 0 := norm_ne_zero_iff.1 (hs.trans_ne one_ne_zero)
  obtain ⟨c, hc⟩ := exists_isBundleMap_of_trans_conj (F := F) (F' := F')
    h.isIdentification_frame.isPositive (R := S) fun y => by
      by_cases hy : y ∈ P
      · refine ⟨P, hg.isOpen, _, _, fun z => (u z)⁻¹, hy, hg.isBundleMap, ?_⟩
        filter_upwards [hg.isOpen.mem_nhds hy] with z hz
        obtain ⟨h3, h4⟩ := hu z (not_not.2 hz)
        exact ⟨isSmoothAt_inv h3 (h0 h4), inv_ne_zero (h0 h4), fun q => by
          rw [inv_inv, hS z hz]
          rfl⟩
      · refine ⟨Q, hg.isOpen', U, _, fun z => (g z)⁻¹,
          hB₀Q (hB₁B₀ (interior_subset (hP hy))), hg.isBundleMap', ?_⟩
        filter_upwards [isOpen_interior.mem_nhds (hP hy)] with z hz
        obtain ⟨h3, h4⟩ := hg' z (hB₁B₀ (interior_subset hz))
        exact ⟨isSmoothAt_inv h3 (h0 h4), inv_ne_zero (h0 h4), fun q => by
          rw [inv_inv, hS' z (interior_subset hz)]⟩
  refine h.innerPart_eq_of_isBundleMap hW hc (R := max R 0 + 2) (fun k => (hu' k).1)
    (fun k p hp q => ?_) hδ
  have h3 : ε k * (p.1 - ε k * max R 0) = ε k * p.1 - max R 0 := by
    rw [mul_sub, ← mul_assoc, W.sign_mul_self, one_mul]
  have h4 : (W.endAt k).map p ∈ P := by_contra fun h4 => (hR _ (interior_subset (hP h4))).not_gt
    ((by linarith : max R 0 < ε k * p.1).trans_eq (W.isEndSystem.apply_map k p
      (((W.endAt k).mem_source_map p).2 (by linarith))).symm)
  have h5 := (hu' k).2 (p.1 - ε k * max R 0) p.2 ((by linarith : (2 : ℝ) ≤ _).trans_eq h3.symm)
  have h6 : ((W.late hR0).toEnd k).toEnd.map (p.1 - ε k * max R 0, p.2) = (W.endAt k).map p :=
    congrArg (W.endAt k).map (Prod.ext (sub_add_cancel _ _) rfl)
  rw [h6] at h5
  rw [hS _ h4, h5]

end FurtherProofs.Orbifold.QuaternionBundle

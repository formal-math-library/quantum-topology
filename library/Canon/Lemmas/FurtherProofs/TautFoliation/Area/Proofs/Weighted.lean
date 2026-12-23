/-
The weight of a flattened form, and the sign of the product with its differential.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.KernelSign
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.CollarForm
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.Weight

/-!
# The weight of a flattened form

Let a flow with boxes lie in the kernel of the differential of a one-form, and let this form be
flattened near the rims and vanish near the new zeros.  Then the flattened form has a weight.  The
product of the differentials of the weight and of the flattened form is not negative off the orbits
through the middle discs, and it is positive somewhere on each short orbit on which the flattened
form is not closed.

## Main results

* `FurtherProofs.TautFoliation.IsFlattened.exists_isWeight`: there is such a weight.
-/

noncomputable section

open Set Filter Topology Complex
open Canon
open FurtherProofs.TautFoliation.RimField
open GaugeAnalysis.ContactExistence (IsNonnegAt IsPositiveAt frame)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : ClosedOrientedManifold 3} {N : ℕ} {B : FlowBoxes M.carrier N}
  {l l₀ : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {s : ℝ}
  {o : Manifold.Orientation (𝓡 3) M.carrier}
  {α : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The weight of a flattened form**, with the sign of the product with its differential. -/
theorem IsFlattened.exists_isWeight (h : IsFlattened B.toFlowDiscs l l₀ s) (hs : s ≤ 1 / 2)
    (hB : 4 * B.thickness ≤ s) (hS : B.Settles) (hS' : B.reverse.Settles) (hL : B.HasLines)
    (hL' : B.reverse.HasLines)
    (hker : ∀ x (v : Space), Manifold.extDeriv (𝓡 3) l x ![B.field x, v] = 0)
    (hz : ∀ p ∈ B.newZeros, ∀ᶠ x in 𝓝 p, l₀ x = 0) (hα : ∀ x, 0 < α x ![B.field x])
    (hpos : ∀ x, IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α
      (Manifold.extDeriv (𝓡 3) l)) x) :
    ∃ g, IsWeight (FlowBoxes.toLinearZeroFlow hS hS') l₀ g ∧
      (∀ x, (∀ t i w, ‖w‖ < 1 → (FlowBoxes.toLinearZeroFlow hS hS').flow t x ≠ B.point i (w, 0)) →
        IsNonnegAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
          (Manifold.differential (𝓡 3) g) (Manifold.extDeriv (𝓡 3) l₀)) x) ∧
      ∀ i, ∀ x ∈ (B.chart i).source, B.chart i x 2 = 0 →
        B.chart i x 0 ^ 2 + B.chart i x 1 ^ 2 < 1 - s →
        (∀ t ∈ Icc (3 / 4 * B.halfHeight) B.halfHeight,
          Manifold.extDeriv (𝓡 3) l₀ (B.flow (-t) x) ≠ 0) →
          ∃ t ∈ Icc (3 / 4 * B.halfHeight) B.halfHeight,
            IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
              (Manifold.differential (𝓡 3) g) (Manifold.extDeriv (𝓡 3) l₀)) (B.flow (-t) x) := by
  obtain ⟨g, hg, -, hlow, hhigh, hone, htwo, hsign, hgrow⟩ :=
    h.exists_weight hs hB hS hS' hL hL' hker
  have hmem : ∀ σ, ∀ q ∈ ⋃ i, (fun w => B.point i (w, 0)) '' rimZeros (B.turning i) σ,
      q ∈ B.newZeros := fun σ q hq => by
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hq
    exact mem_iUnion.2 ⟨i, _, .inr ⟨w, ⟨hw.1, eq_zero_of_mem_rimZeros hw⟩, rfl⟩, rfl⟩
  refine ⟨g, ⟨hg, h.isSmoothForm, hlow, hhigh,
    fun p hp => hz p (hmem 1 p ((B.finite_zerosOf 1).mem_toFinset.1 hp)),
    fun q hq => hz q (hmem (-1) q ((B.finite_zerosOf 2).mem_toFinset.1 hq)),
    fun p hp x hx hgx => ((hone p ((B.finite_zerosOf 1).mem_toFinset.1 hp) x hx).self_of_nhds
      ).resolve_left hgx,
    fun q hq x hx hgx => ((htwo q ((B.finite_zerosOf 2).mem_toFinset.1 hq) x hx).self_of_nhds
      ).resolve_left hgx⟩, fun x hx => ?_, fun i x hxi hx0 hxs hne => ?_⟩
  · rcases hsign x hx with h0 | ⟨u, hu, h1, h2⟩
    · intro b hb
      refine (wedgeOneAt_eq (f := frame b) _ _).trans (h0 _) |>.ge
    · exact isNonnegAt_wedgeOne (hpos x) (hα x) (hker x) h1 h2
  · obtain ⟨t, ht, h1⟩ := hgrow i x hxi hx0 hxs hne
    have hδ := B.halfHeight_pos
    have hle : |-t| ≤ B.halfHeight := by
      rw [abs_neg, abs_of_pos (by linarith [ht.1])]
      exact ht.2.le
    obtain ⟨h2, h3⟩ := FlowDiscs.chart_flow (D := B.toFlowDiscs) hxi
      (by linarith [B.thickness_pos]) (by simp [hx0, hδ.le])
      (u := -t) (by rwa [hx0, zero_add])
    obtain ⟨u, hu, h4⟩ := h.exists_smul (B.flow (-t) x) fun j hj hj2 => by
      obtain rfl : j = i := by_contra fun hne => disjoint_left.1 (B.disjoint hne) hj h2
      rw [h3, PiLp.add_apply, PiLp.smul_apply, hx0, PiLp.single_apply, if_pos rfl, smul_eq_mul,
        mul_one, zero_add, abs_neg, abs_of_pos (by linarith [ht.1])] at hj2
      exact absurd hj2 (not_le.2 ht.1)
    refine ⟨t, Ioo_subset_Icc_self ht, isPositiveAt_wedgeOne (hpos _) (hα _) (hker _) h4 ?_⟩
    refine mul_pos (hu.lt_of_ne' fun h0 => hne t (Ioo_subset_Icc_self ht) ?_) h1
    rw [h4, h0, zero_smul]

end FurtherProofs.TautFoliation

/-
Rates of convergence at the two ends of a curve in a cobordism.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MovingRates
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.StripDistance

/-!
# Rates at the ends of strips

A curve in a cobordism that tends to the cylinder over a chord of the lower data at the origin is a
curve for the lower structure there, so it tends to the cylinder with the rate of this structure.
The same holds for the upper data at infinity.

## Main results

* `KnotContact.Cobordism.isBigO_lower`, `KnotContact.Cobordism.isBigO_upper`.
-/

open Filter Set Topology Bornology Asymptotics
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness
open Gluing (IsRate endPart exists_endPart jetDist)

/-- Maps that tend to a homogeneous one do so after a diffeomorphism of space. -/
theorem isBigO_jetDist_cotangentLift (ψ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space)
    {V u : ℂ → Phase} {κ : ℝ} (hV : IsHomogeneous V κ) {l : Filter ℂ} {g : ℂ → ℝ}
    (hl : ∀ᶠ z in l, z ∈ upperHalf ∧ z ≠ 0 ∧ DifferentiableWithinAt ℝ u upperHalf z)
    (h : (fun z => jetDist ‖z‖ V u z) =O[l] g) (hg : Tendsto g l (𝓝 0)) :
    (fun z => jetDist ‖z‖ (cotangentLift ψ ∘ V) (cotangentLift ψ ∘ u) z) =O[l] g := by
  obtain ⟨_, -, B, hB⟩ := hV.exists_norm_le
  obtain ⟨A, hA⟩ := Gluing.exists_norm_mul_gradientSize_le (V := V) (κ := κ)
    (hV.contDiffOn.mono fun z hz => ⟨hz.2, hz.1⟩) (fun z hz h0 => hV.mapsTo ⟨h0, hz⟩) hV.map_mul
  obtain ⟨ρ, hρ, M, hM⟩ := Gluing.exists_jetDist_cotangentLift_le ψ B A
  refine IsBigO.trans (.of_bound M ?_) h
  filter_upwards [hl, (h.trans_tendsto hg).eventually_le_const hρ] with z hz hz'
  have hd : DifferentiableWithinAt ℝ V upperHalf z := by
    have h1 := hV.contDiffOn.differentiableOn (by simp) z ⟨hz.2.1, hz.1⟩
    rw [inter_comm] at h1
    exact (differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hz.2.1)).1 h1
  rw [Real.norm_of_nonneg (Gluing.jetDist_nonneg (norm_nonneg _)),
    Real.norm_of_nonneg (Gluing.jetDist_nonneg (norm_nonneg _))]
  exact hM _ V u z (norm_nonneg _) hz.1 (hV.mapsTo ⟨hz.2.1, hz.1⟩) (hB z hz.1 hz.2.1).1
    (hA z hz.1 hz.2.1) hd hz.2.2 hz'

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) {u : ℂ → Phase} {R δ : ℝ}

/-- **The rate at the lower end.** -/
theorem isBigO_lower {b : LinkChord K₀ p₀}
    (hδ : IsRate ⟨J₀, fun x => ‖x.2‖⁻¹⟩ (conormalCone K₀ ∪ fibreCone p₀) R
      (fun z => b.cylinder false (halfLog z)) δ)
    (hu : IsCurve C.acs (conormalCone K₀ ∪ fibreCone p₀) upperHalf {0}ᶜ u)
    (hR : ∀ z ∈ upperHalf, z ≠ 0 → ‖(u z).1‖ ≤ R)
    (h : Tendsto (fun z => relDist (u z) (b.cylinder false (halfLog z)))
      (𝓝[upperHalf \ {0}] 0) (𝓝 0)) :
    (fun z => jetDist ‖z‖ (fun y => b.cylinder false (halfLog y)) u z)
      =O[𝓝[upperHalf \ {0}] 0] fun z => ‖z‖ ^ δ := by
  have hκ : 0 < b.length / Real.pi := div_pos b.length_pos Real.pi_pos
  have h1 : Tendsto (fun z => relDist (u z) (scaleFibre 1 (b.cylinder false (halfLog
      (z - (Gluing.endPoint (some 0) : ℂ)))))) (Gluing.endFilter (some 0)) (𝓝 0) := by
    simpa [Gluing.endPoint, Gluing.endFilter, scaleFibre] using h
  obtain ⟨_, -, M, hM⟩ := Gluing.exists_eventually_norm_snd_le b.isHomogeneous_cylinder one_pos h1
  have h2 : Tendsto (fun z : ℂ => M * ‖z - (Gluing.endPoint (some 0) : ℂ)‖ ^ (b.length / Real.pi))
      (Gluing.endFilter (some 0)) (𝓝 0) := by
    simpa [Gluing.endExponent] using
      (Gluing.tendsto_rpow_endExponent (e := some 0) hκ).const_mul M
  obtain ⟨r, hr, -, h3⟩ := exists_endPart (hM.and (h2.eventually_le_const one_pos)) one_pos
  have h4 {z : ℂ} (hz : z ∈ endPart (some 0) r) : z ∈ ({0}ᶜ : Set ℂ) := by
    simpa using hz.2
  have h5 := hδ (some 0) u r 1 hr one_pos ⟨⟨Gluing.isOpen_endPart,
    hu.contDiffOn.mono fun z hz => ⟨h4 hz.1, hz.2⟩, fun z hz => hu.mapsTo ⟨h4 hz.1, hz.2⟩,
    fun z hz => ?_, fun z hz => hu.boundary ⟨h4 hz.1, hz.2⟩⟩, fun z hz => hR z hz.2 (h4 hz.1)⟩ h1
  · simpa [Gluing.endPoint, Gluing.endFilter, Gluing.endExponent, scaleFibre] using h5
  · obtain ⟨h6, h7⟩ := h3 z hz.1 hz.2
    change _ + J₀ (u z) _ = 0
    rw [← C.lower _ (hu.mapsTo ⟨h4 hz.1, hz.2⟩) (h6.2.trans h7)]
    exact hu.holomorphic z ⟨h4 hz.1, hz.2⟩

/-- **The rate at the upper end.** -/
theorem isBigO_upper {a : LinkChord K₁ p₁}
    (hδ : IsRate ⟨J₁, fun x => ‖x.2‖⁻¹⟩ (conormalCone K₁ ∪ fibreCone p₁) R
      (fun z => a.cylinder false (halfLog z)) δ)
    (hu : IsCurve C.acs (conormalCone K₀ ∪ fibreCone p₀) upperHalf {0}ᶜ u)
    (hR : ∀ z ∈ upperHalf, z ≠ 0 → ‖(cotangentLift C.map (u z)).1‖ ≤ R)
    (h : Tendsto (fun z => relDist (cotangentLift C.map (u z)) (a.cylinder false (halfLog z)))
      (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0)) :
    (fun z => jetDist ‖z‖ (fun y => a.cylinder false (halfLog y)) (cotangentLift C.map ∘ u) z)
      =O[cobounded ℂ ⊓ 𝓟 upperHalf] fun z => ‖z‖ ^ (-δ) := by
  have hκ : 0 < a.length / Real.pi := div_pos a.length_pos Real.pi_pos
  have h1 : Tendsto (fun z => relDist ((cotangentLift C.map ∘ u) z) (scaleFibre 1
      (a.cylinder false (halfLog (z - (Gluing.endPoint none : ℂ)))))) (Gluing.endFilter none)
        (𝓝 0) := by
    simpa [Gluing.endPoint, Gluing.endFilter, scaleFibre] using h
  have h2 := Gluing.tendsto_norm_snd_atTop a.isHomogeneous_cylinder hκ one_pos
    (u := cotangentLift C.map ∘ u) (by simpa [scaleFibre] using h)
  obtain ⟨r, hr, -, h3⟩ := exists_endPart (e := none) (h2.eventually_ge_atTop C.ratio) one_pos
  have h4 {z : ℂ} (hz : z ∈ endPart none r) : z ∈ ({0}ᶜ : Set ℂ) := fun h0 => hz (by
    rw [mem_singleton_iff.1 h0]
    simpa using hr.le)
  have h5 : IsCurve (pullBack (cotangentLift C.map) J₁)
      (cotangentLift C.map ⁻¹' (conormalCone K₁ ∪ fibreCone p₁)) upperHalf (endPart none r) u := by
    refine ⟨Gluing.isOpen_endPart, hu.contDiffOn.mono fun z hz => ⟨h4 hz.1, hz.2⟩,
      fun z hz => hu.mapsTo ⟨h4 hz.1, hz.2⟩, fun z hz => ?_, fun z hz => ?_⟩
    · rw [← C.upper _ (h3 z hz.1 hz.2)]
      exact hu.holomorphic z ⟨h4 hz.1, hz.2⟩
    · rw [C.preimage_union]
      exact hu.boundary ⟨h4 hz.1, hz.2⟩
  have h6 := hδ none _ r 1 hr one_pos ⟨(isCurve_pullBack_iff C.map
    ScaledHalfPlane.uniqueDiffOn_upperHalf).1 h5, fun z hz => hR z hz.2 (h4 hz.1)⟩ h1
  simpa [Gluing.endPoint, Gluing.endFilter, Gluing.endExponent, scaleFibre] using h6

end Cobordism

end KnotContact

end

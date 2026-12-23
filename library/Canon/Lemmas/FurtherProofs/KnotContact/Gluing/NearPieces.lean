/-
Linearised equations of near pieces.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.NearMaps

/-!
# Near pieces have near linearised equations

If the map of one piece is near that of another one on a part of the half plane, with its first
derivatives, and their targets agree there, the linearised equations of the two pieces are near each
other on that part, up to the scales and the weights.

## Main results

* `KnotContact.linearTerm_congr`: the linearised equation depends on the structure near the map.
* `KnotContact.Gluing.exists_isNear`: near maps have near linearised equations.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {N : Phase → Phase} {J J' : Phase → Phase →L[ℝ] Phase}

/-- The linearised equation depends on the structure near the map alone. -/
theorem linearTerm_congr (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0}) {u : ℂ → Phase} {z : ℂ}
    (h0 : (u z).2 ≠ 0) (h : J =ᶠ[𝓝 (u z)] J') : linearTerm N J u z = linearTerm N J' u z := by
  have ho : IsOpen {x : Phase | x.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have h1 : complexFrame J =ᶠ[𝓝 (u z)] complexFrame J' := h.mono fun y hy => by
    rw [complexFrame, complexFrame, hy]
  have h2 : nearby N J (u z) = nearby N J' (u z) := funext fun v => by
    rw [nearby, nearby, h1.self_of_nhds]
  have h3 : ContinuousAt (nearby N J' (u z)) 0 := by
    have h4 : ContinuousAt (fun v : Vec => u z + complexFrame J' (u z) v) 0 := by fun_prop
    have h5 : ContinuousAt N (u z + complexFrame J' (u z) 0) := by
      rw [map_zero, add_zero]
      exact hN.continuousOn.continuousAt (ho.mem_nhds h0)
    have h6 : ContinuousAt (fun v : Vec => N (u z + complexFrame J' (u z) v)) 0 :=
      ContinuousAt.comp (f := fun v : Vec => u z + complexFrame J' (u z) v) h5 h4
    have h7 : ContinuousAt (fun v : Vec => fderiv ℝ N (u z) (complexFrame J' (u z) v)) 0 := by
      fun_prop
    exact h4.add ((h6.sub continuousAt_const).sub h7)
  have h4 : nearby N J' (u z) 0 = u z := by simp [nearby, bend]
  refine EventuallyEq.fderiv_eq ?_
  filter_upwards [h3.eventually (h4.symm ▸ h)] with v hv
  have h5 : (fun y => nearby N J y v) =ᶠ[𝓝 (u z)] fun y => nearby N J' y v :=
    h1.mono fun y hy => congrArg (fun A : Vec →L[ℝ] Phase => bend N y (A v)) hy
  simp only [lowTerm, h2, h5.fderiv_eq, turn, hv]

end KnotContact

namespace KnotContact.Gluing

open Compactness (Target IsFamily IsLagrangianCone IsCurve relDist)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase}

/-- **Near maps have near equations.** -/
theorem exists_isNear (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L) (hN : IsRetraction L N) (C : ℝ) :
    ∃ ρ > 0, ∃ M : ℝ, ∀ {U Q U' Q' : Type} [DecidableEq U] [DecidableEq U'] (P : Piece U Q)
      (R : Piece U' Q') (w w' : ℂ → ℝ) (O : Set ℂ) (κ η : ℝ),
      P.target ∈ 𝒯 → R.target ∈ 𝒯 → ScaledHalfPlane.IsMarking P.marks →
      IsBoundedMap L P.marks C P.map → IsOpen O →
      ContDiffOn ℝ ∞ R.map ((O ∩ upperHalf) \ P.marks) →
      (∀ s : ℝ, (s : ℂ) ∈ O \ P.marks → R.map s ∈ L) →
      (∀ z ∈ (O ∩ upperHalf) \ P.marks,
        jetDist (ScaledHalfPlane.scale P.marks z) P.map R.map z ≤ η) → η ≤ ρ →
      AgreeAlong P.target R.target P.map ((O ∩ upperHalf) \ P.marks) →
      (∀ z ∈ (O ∩ upperHalf) \ (P.marks ∪ R.marks : Finset ℂ),
        ScaledHalfPlane.scale P.marks z ≤ κ * ScaledHalfPlane.scale R.marks z ∧
        ScaledHalfPlane.scale R.marks z ≤ κ * ScaledHalfPlane.scale P.marks z ∧
        w' z ≤ κ * w z ∧ w z ≤ κ * w' z) →
      (P.operator N w).IsNear (R.operator N w') O κ (M * η) := by
  obtain ⟨ρ, hρ, M, h⟩ := hN.exists_field h𝒯 hL C
  refine ⟨min ρ (1 / 4), by positivity, M,
    fun P R w w' O κ η hP _ _ hu hO hu' hL' hη hηρ hagree hκ => ?_⟩
  obtain ⟨G, hG, hG1, hG2⟩ := h P.target hP P.marks P.map R.map O η hu hO hu' hL'
    (hηρ.trans (min_le_left _ _)) hη
  have hrel (z) (hz : z ∈ (O ∩ upperHalf) \ (P.marks : Set ℂ)) :
      relDist (R.map z) (P.map z) ≤ 1 / 4 :=
    (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (by positivity))).trans
      ((hη z hz).trans (hηρ.trans (min_le_right _ _)))
  refine ⟨hκ, G, hG, fun s hs => (hG1 s hs).trans ?_, fun z hz => ?_⟩
  · have hs' : (s : ℂ) ∈ (O ∩ upperHalf) \ (P.marks : Set ℂ) := ⟨⟨hs.1, by simp [upperHalf]⟩, hs.2⟩
    change boundarySpace N _ _ = boundarySpace N _ _
    rw [boundarySpace, boundarySpace, complexFrame, complexFrame,
      hagree _ hs' _ ((hrel _ hs').trans (by norm_num))]
  · have h1 : linearTerm N R.target.acs R.map z = linearTerm N P.target.acs R.map z := by
      have hu0 := hu.fibre_ne_zero z ⟨hz.1.2, hz.2⟩
      have h2 : Continuous fun y => relDist y (P.map z) := by
        unfold relDist
        fun_prop
      refine linearTerm_congr hN.contDiffOn (snd_ne_zero_of_relDist_le hu0 (hrel z hz)) ?_
      filter_upwards [(isOpen_lt h2 continuous_const).mem_nhds
        ((hrel z hz).trans_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2))] with y hy
      exact (hagree z hz y hy.le).symm
    change _ ∧ _ ∧ _ * ‖linearTerm N R.target.acs R.map z - linearTerm N P.target.acs P.map z‖ ≤ _
    rw [h1]
    exact hG2 z hz

end KnotContact.Gluing

end

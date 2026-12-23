/-
Pairs of a section along a disc and of a motion are discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BoundedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MarkedMotions
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearCurves
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearbyDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.SmallParts
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.NearOperators

/-!
# Discs near a disc

A small section along a disc, with a small motion of the half plane, whose map is holomorphic for
some target, is a disc for this target with the same cylinders at its ends.

## Main results

* `KnotContact.Gluing.MarkedDisc.exists_isEndDisc`: the discs of pairs.
-/

open Set Filter Topology Bornology

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsConfined IsEndDisc punctured relDist)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {ι : Type*} {R : ℝ} {V : Cylinders ι}

/-- **Pairs over a disc are discs** with the same ends, for all targets with the same weight. -/
theorem MarkedDisc.exists_isEndDisc (h : IsSetting 𝒯 L R V) (hR : IsConfined 𝒯 L R V)
    (hN : IsRetraction L N) {δ : ℝ} (hδ : 0 < δ) {k n : ℕ} (D : MarkedDisc k n) (hT : D.target ∈ 𝒯)
    (hD : D.IsSpread) (hmono : StrictMono D.point) {c : ι} {e : Fin k → ι}
    (hdisc : IsEndDisc D.target L R V D.point c e D.map) :
    ∃ ρ > 0, ∀ T ∈ 𝒯, EqOn T.weight D.target.weight punctured → ∀ v q,
      IsNearby N T.acs D.marks (endWeight D.marks δ δ) D.map D.closedPiece.motion ρ v q →
        ∃ (a : Fin k → ℝ) (w : ℂ → Phase), StrictMono a ∧ IsEndDisc T L R V a c e w ∧
          (∀ i, D.closedPiece.motion.map q (D.point i) = a i) ∧
          ∀ z ∈ upperHalf \ D.marks,
            w (D.closedPiece.motion.map q z) = nearby N T.acs (D.map z) (v z) := by
  obtain ⟨C₀, hC₀⟩ := hdisc.exists_isBoundedMap h hT
  obtain ⟨κ, hκ, hκw⟩ := exists_le_endWeight D.nonempty_marks hδ.le
  obtain ⟨C₁, hwt⟩ := isWeight_endWeight D.isMarking δ δ
  have hm := hD.isMotion
  obtain ⟨ρ₁, hρ₁, hp⟩ := exists_isCurve_of_isNearby h.isFamily h.isLagrangianCone hN (max C₀ C₁) hκ
  obtain ⟨ρ₂, hρ₂, C₂, hC₂, hch⟩ := hN.exists_chart h.isFamily h.isLagrangianCone R
  have hC₂' : 0 < C₂ := one_pos.trans_le hC₂
  refine ⟨min (min ρ₁ ρ₂) (min (1 / 4) C₂⁻¹), by positivity, fun T hT' hTw v q hvq => ?_⟩
  have hsmall : ∀ z, ‖D.closedPiece.motion.part z q‖ ≤ 1 / 4 := fun z =>
    (hvq.norm_part_le z).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hq := norm_le_of_discMotion hD.radius_pos hD.apart (inv_pos.2 hD.radius_pos) hD.abs_lt
    (by norm_num) hsmall
  have hC₀' : IsBoundedMap L D.marks (max C₀ C₁) D.map :=
    { hC₀ with
      norm_le := fun z hz => (hC₀.norm_le z hz).trans (le_max_left _ _)
      gradient_le := fun z hz => (hC₀.gradient_le z hz).trans (le_max_left _ _) }
  obtain ⟨w, hw, hcurve, hends, htop⟩ := hp T hT' D.marks _ _ D.map D.closedPiece.motion v q
    D.isMarking (hwt.mono (le_max_right _ _)) hκw hC₀' hm
    (hvq.mono ((min_le_left _ _).trans (min_le_left _ _)))
  -- the punctures after the motion
  set a : Fin k → ℝ := fun i => D.point i + D.radius * q (.inl (i, 0)) with ha
  have hφp (i : Fin k) : D.closedPiece.motion.map q (D.point i) = a i := by
    rw [closedPiece_map_eq (j := i) hD q (by simpa using hD.radius_pos.le), ha]
    push_cast
    ring
  have hqj (j) : |q j| ≤ 1 / 4 := (norm_le_pi_norm q j).trans hq
  have hmonoa : StrictMono a := fun i j hij => by
    have h1 := hD.apart i j hij.ne
    have h2 := hmono hij
    rw [abs_of_neg (sub_neg.2 h2)] at h1
    have h3 := abs_le.1 (hqj (.inl (i, 0)))
    have h4 := abs_le.1 (hqj (.inl (j, 0)))
    simp only [ha]
    nlinarith [hD.radius_pos]
  have hTw' {z : ℂ} (hz : z ∈ upperHalf \ D.marks) {y : Phase} (hy : relDist y (D.map z) ≤ 1 / 2) :
      T.weight y = D.target.weight y := by
    refine hTw fun h0 => ?_
    have h1 := Compactness.norm_snd_sub_le (hC₀.fibre_ne_zero z hz) y
    rw [h0, zero_sub, norm_neg] at h1
    nlinarith [norm_pos_iff.2 (hC₀.fibre_ne_zero z hz)]
  refine ⟨a, w, hmonoa, isEndDisc_of_motion h hR hT' hm hsmall D.isMarking hC₀.fibre_ne_zero hcurve
    (fun z hz => ?_) hends htop hmono.injective (by simp) (by simp [ofReal_mem_marks]) hφp
    (fun i => hdisc.hasEndAt h hT i one_pos one_pos (.of_forall fun z => by simp [scaleFibre]) ?_)
    (hdisc.hasEndAtTop hT (.of_forall fun _ => rfl) ?_), hφp, hw⟩
  · have h1 : ‖(D.map z).1‖ ≤ R := hdisc.isBoundedCurve.norm_le z
      ⟨fun i hi => hz.2 (hi ▸ point_mem_marks i), hz.1⟩
    have h2 := hvq.norm_le z hz
    have h3 := ((hch T hT' _ (hC₀.fibre_ne_zero z hz) h1).2.1 (v z) 0
      (h2.trans ((min_le_left _ _).trans (min_le_right _ _))) (norm_zero.trans_le hρ₂.le)).2
    rw [nearby_zero, sub_zero, ← hw z hz] at h3
    have h4 : C₂ * ‖v z‖ ≤ 1 := (mul_le_mul_of_nonneg_left
      (h2.trans ((min_le_right _ _).trans (min_le_right _ _))) hC₂'.le).trans_eq
        (mul_inv_cancel₀ hC₂'.ne')
    have h5 : ‖(w (D.closedPiece.motion.map q z)).1 - (D.map z).1‖ ≤ 1 :=
      (le_add_of_nonneg_right (by positivity)).trans (h3.trans h4)
    linarith [norm_sub_norm_le (w (D.closedPiece.motion.map q z)).1 (D.map z).1]
  · filter_upwards [nhdsWithin_sdiff_finset (point_mem_marks i) ▸ self_mem_nhdsWithin] with
      z hz y hy
    rw [← hTw' hz hy]
    simp [Target.scale, scaleFibre]
  · filter_upwards [mem_inf_of_right (mem_principal_self upperHalf), mem_inf_of_left
      (isBounded_def.1 D.marks.finite_toSet.isBounded)] with z hz hz' y hy
    exact hTw' ⟨hz, hz'⟩ hy

end KnotContact.Gluing

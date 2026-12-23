/-
A curve of small energy that is near a translate of a cylinder on a short piece of a neck.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Necks

/-!
# Matching on necks

A bounded curve of small energy between two half circles is near one translate of one cylinder
there.  It is the translate that it is near to on a short piece.

## Main results

* `KnotContact.Compactness.IsSetting.exists_relDist_le`: curves near a translate.
* `KnotContact.Compactness.IsSetting.exists_relDist_le_of_near`: curves near another map.
-/

open Set Filter Topology MeasureTheory Metric

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι}

/-- The actions of the cylinders other than that of `i` keep a distance from it. -/
theorem IsSetting.exists_action_eq (h : IsSetting 𝒯 L R V) (i : ι) :
    ∃ ε > 0, ∀ j, |V.action i - V.action j| < ε → V.action i = V.action j := by
  have := h.finite
  have hc : IsClosed (V.action '' {j | V.action i ≠ V.action j}) := (toFinite _).isClosed
  obtain ⟨ε, hε, hε'⟩ := Metric.isOpen_iff.1 hc.isOpen_compl (V.action i)
    fun ⟨j, hj, hj'⟩ => hj hj'.symm
  refine ⟨ε, hε, fun j hj => by_contra fun hij => hε' ?_ ⟨j, hij, rfl⟩⟩
  rwa [mem_ball, dist_comm, Real.dist_eq]

/-- **Matching on necks.**  A bounded curve of small energy between two half circles that is near a
translate of a cylinder on a short piece is near this translate everywhere. -/
theorem IsSetting.exists_relDist_le (h : IsSetting 𝒯 L R V) (i : ι) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∃ Λ ≥ 1, ∀ T ∈ 𝒯, ∀ (u : ℂ → Phase) (x r r' t s : ℝ), 0 < r → r ≤ t → 2 * t ≤ r' →
      0 < s → IsBoundedCurve T L R upperHalf {z | r / Λ < ‖z - x‖ ∧ ‖z - x‖ < Λ * r'} u →
      T.energy upperHalf {z | r / Λ < ‖z - x‖ ∧ ‖z - x‖ < Λ * r'} u ≤ ENNReal.ofReal ε →
      |T.halfAction u x t - V.action i| ≤ ε →
      (∀ z ∈ upperHalf, t ≤ ‖z - x‖ → ‖z - x‖ ≤ 2 * t →
        relDist (u z) (scaleFibre s (V.map i (z - x))) ≤ ε) →
      ∀ z ∈ upperHalf, r ≤ ‖z - x‖ → ‖z - x‖ ≤ r' →
        relDist (u z) (scaleFibre s (V.map i (z - x))) ≤ η := by
  obtain ⟨η₁, hη₁, h1⟩ := h.exists_eq_of_near
  obtain ⟨g, hg, h2⟩ := h.exists_action_eq i
  have hi := abs_pos.2 (h.action_ne_zero i)
  obtain ⟨η₂, hη₂, hη'⟩ : ∃ η₂ > 0, η₂ ≤ min (min (η₁ / 4) (g / 3))
      (min (|V.action i| / 3) (min (η / 10) (1 / 8))) := ⟨_, by positivity, le_rfl⟩
  simp only [le_min_iff] at hη'
  obtain ⟨⟨hη₂₁, hη₂g⟩, hη₂i, hη₂η, hη₂'⟩ := hη'
  obtain ⟨ε₂, hε₂, Λ, hΛ, h3⟩ := h.exists_isNearTranslate hη₂
  refine ⟨min ε₂ η₂, lt_min hε₂ hη₂, 2 * Λ, by linarith,
    fun T hT u x r r' t s hr hrt htr hs hu hE ha hn => ?_⟩
  have ht : 0 < t := hr.trans_le hrt
  have hrr' : r ≤ r' := hrt.trans (by linarith)
  have ha := ha.trans (min_le_right _ _)
  have hΛ' : 0 < Λ := one_pos.trans_le hΛ
  have hrΛ : r / (2 * Λ) < r / Λ := div_lt_div_of_pos_left hr hΛ' (by linarith)
  have hr'Λ : Λ * r' < 2 * Λ * r' := by
    have := mul_pos hΛ' (hr.trans_le hrr')
    linarith
  have hsub : {z : ℂ | r / Λ < ‖z - x‖ ∧ ‖z - x‖ < Λ * r'} ⊆
      {z | r / (2 * Λ) < ‖z - x‖ ∧ ‖z - x‖ < 2 * Λ * r'} := fun z hz =>
    ⟨hrΛ.trans hz.1, hz.2.trans hr'Λ⟩
  have hu0 : ∀ z ∈ upperHalf, r ≤ ‖z - x‖ → ‖z - x‖ ≤ r' → (u z).2 ≠ 0 := fun z hz hz1 hz2 =>
    hu.mapsTo ⟨⟨(hrΛ.trans_le (div_le_self hr.le hΛ)).trans_le hz1,
      hz2.trans_lt ((le_mul_of_one_le_left (hr.le.trans hrr') hΛ).trans_lt hr'Λ)⟩, hz⟩
  rcases h3 T hT u x r r' hr hrr' (hu.mono (isOpen_annulus _ _ _) hsub) ((lintegral_mono_set
    (inter_subset_inter_left _ hsub)).trans (hE.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))))
    with h4 | ⟨j, ⟨s', hs', h4⟩, h5⟩
  · have h5 := h4 t ⟨hrt, by linarith⟩
    have h6 := abs_sub_abs_le_abs_sub (V.action i) (T.halfAction u x t)
    rw [abs_sub_comm] at h6
    linarith
  have h5 := h5 t ⟨hrt, by linarith⟩
  have hij : V.action i = V.action j := h2 j (by
    have h6 := abs_sub_le (V.action i) (T.halfAction u x t) (V.action j)
    rw [abs_sub_comm (V.action i) (T.halfAction u x t)] at h6
    linarith)
  have hV0 : ∀ (k : ι) {s : ℝ}, 0 < s → ∀ z ∈ upperHalf, 0 < ‖z - x‖ →
      (scaleFibre s (V.map k (z - x))).2 ≠ 0 := fun k s hs z hz hz' =>
    smul_ne_zero hs.ne' (h.map_snd_ne_zero k (by simpa [upperHalf] using hz) (norm_pos_iff.1 hz'))
  -- the two translates on the short piece
  have key : ∀ z ∈ upperHalf, t ≤ ‖z - x‖ → ‖z - x‖ ≤ 2 * t →
      relDist (scaleFibre s (V.map i (z - x))) (scaleFibre s' (V.map j (z - x))) ≤ 4 * η₂ := by
    intro z hz hz1 hz2
    have h6 := (hn z hz hz1 hz2).trans (min_le_right _ _)
    have h7 := h4 z hz (hrt.trans hz1) (hz2.trans htr)
    have h8 := hu0 z hz (hrt.trans hz1) (hz2.trans htr)
    have h9 := hV0 i hs z hz (ht.trans_le hz1)
    have h10 := relDist_le h8 (hV0 j hs' z hz (ht.trans_le hz1)) (scaleFibre s (V.map i (z - x)))
    have h11 := relDist_le_two_mul h8 h9 (h6.trans (by linarith))
    have h12 := relDist_nonneg (scaleFibre s (V.map i (z - x))) (u z)
    have h13 := relDist_nonneg (u z) (scaleFibre s' (V.map j (z - x)))
    nlinarith
  obtain rfl : i = j := by
    refine h1 i j hij (s⁻¹ * s') 0 t (by positivity) ht (by simp [hη₁.le, ht.le, mul_nonneg]) ?_
    intro w hw hw1 hw2
    have h6 := key (w + x) (by simpa [upperHalf] using hw) (by simpa using hw1) (by simpa using hw2)
    rw [← relDist_scaleFibre (inv_pos.2 hs), scaleFibre_inv_scaleFibre hs.ne',
      scaleFibre_scaleFibre] at h6
    simp only [add_sub_cancel_right] at h6
    simpa using h6.trans (by linarith)
  -- the factors of the two translates
  have hss' : |s' / s - 1| ≤ 8 * η₂ := by
    have hz : ((x + t : ℝ) : ℂ) ∈ upperHalf := by simp [upperHalf]
    have hzx : ‖((x + t : ℝ) : ℂ) - x‖ = t := by simp [abs_of_pos ht]
    have h6 := key _ hz hzx.ge (by linarith)
    have h7 := relDist_le_two_mul (hV0 i hs _ hz (ht.trans_eq hzx.symm))
      (hV0 i hs' _ hz (ht.trans_eq hzx.symm)) (h6.trans (by linarith))
    rw [relDist_scaleFibre_self (h.map_snd_ne_zero i (by simp [upperHalf])
      (norm_pos_iff.1 (ht.trans_eq hzx.symm))) _ hs] at h7
    linarith
  intro z hz hz1 hz2
  have hz0 := hr.trans_le hz1
  have h6 := relDist_le (hV0 i hs' z hz hz0) (hV0 i hs z hz hz0) (u z)
  rw [relDist_scaleFibre_self (h.map_snd_ne_zero i (by simpa [upperHalf] using hz)
    (norm_pos_iff.1 hz0)) _ hs] at h6
  have h7 := h4 z hz hz1 hz2
  have h8 := relDist_nonneg (u z) (scaleFibre s' (V.map i (z - x)))
  have h9 := abs_nonneg (s' / s - 1)
  nlinarith

/-- A bounded curve of small energy between two half circles and a map near a translate of a
cylinder there that are close on a short piece are close everywhere. -/
theorem IsSetting.exists_relDist_le_of_near (h : IsSetting 𝒯 L R V) (i : ι) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∃ Λ ≥ 1, ∀ T ∈ 𝒯, ∀ (u w : ℂ → Phase) (x r r' t s : ℝ), 0 < r → r ≤ t → 2 * t ≤ r' →
      0 < s → IsBoundedCurve T L R upperHalf {z | r / Λ < ‖z - x‖ ∧ ‖z - x‖ < Λ * r'} u →
      T.energy upperHalf {z | r / Λ < ‖z - x‖ ∧ ‖z - x‖ < Λ * r'} u ≤ ENNReal.ofReal ε →
      |T.halfAction u x t - V.action i| ≤ ε →
      (∀ z ∈ upperHalf, r ≤ ‖z - x‖ → ‖z - x‖ ≤ r' → (w z).2 ≠ 0 ∧
        relDist (w z) (scaleFibre s (V.map i (z - x))) ≤ ε) →
      (∀ z ∈ upperHalf, t ≤ ‖z - x‖ → ‖z - x‖ ≤ 2 * t → relDist (u z) (w z) ≤ ε) →
      ∀ z ∈ upperHalf, r ≤ ‖z - x‖ → ‖z - x‖ ≤ r' → relDist (u z) (w z) ≤ η := by
  obtain ⟨η₁, hη₁, hη₁η, hη₁'⟩ : ∃ η₁ > 0, 4 * η₁ ≤ η ∧ η₁ ≤ 1 :=
    ⟨min (η / 4) 1, by positivity, by linarith [min_le_left (η / 4) 1], min_le_right _ _⟩
  obtain ⟨ε, hε, Λ, hΛ, h1⟩ := h.exists_relDist_le i hη₁
  obtain ⟨ε₁, hε₁, hε₁ε, hε₁η, hε₁'⟩ : ∃ ε₁ > 0, 3 * ε₁ ≤ ε ∧ ε₁ ≤ η₁ ∧ ε₁ ≤ 1 / 4 := by
    obtain ⟨ε₁, hε₁, h2⟩ : ∃ ε₁ > 0, ε₁ ≤ min (ε / 3) (min η₁ (1 / 4)) := ⟨_, by positivity, le_rfl⟩
    simp only [le_min_iff] at h2
    exact ⟨ε₁, hε₁, by linarith [h2.1], h2.2⟩
  refine ⟨ε₁, hε₁, Λ, hΛ, fun T hT u w x r r' t s hr hrt htr hs hu hE ha hw hn z hz hz1 hz2 => ?_⟩
  have hV0 : ∀ z ∈ upperHalf, 0 < ‖z - x‖ → (scaleFibre s (V.map i (z - x))).2 ≠ 0 :=
    fun z hz hz' => smul_ne_zero hs.ne'
      (h.map_snd_ne_zero i (by simpa [upperHalf] using hz) (norm_pos_iff.1 hz'))
  have h2 := h1 T hT u x r r' t s hr hrt htr hs hu (hE.trans (ENNReal.ofReal_le_ofReal
    (by linarith))) (ha.trans (by linarith)) (fun z hz hz1 hz2 => by
      obtain ⟨h3, h4⟩ := hw z hz (hrt.trans hz1) (hz2.trans htr)
      have h5 := relDist_le h3 (hV0 z hz (hr.trans_le (hrt.trans hz1))) (u z)
      have h6 := hn z hz hz1 hz2
      have h7 := relDist_nonneg (w z) (scaleFibre s (V.map i (z - x)))
      have h8 := relDist_nonneg (u z) (w z)
      nlinarith) z hz hz1 hz2
  obtain ⟨h3, h4⟩ := hw z hz hz1 hz2
  have h5 := hV0 z hz (hr.trans_le hz1)
  have h6 := relDist_le h5 h3 (u z)
  have h7 := relDist_le_two_mul h3 h5 (h4.trans (by linarith))
  have h8 := relDist_nonneg (scaleFibre s (V.map i (z - x))) (w z)
  have h9 := relDist_nonneg (u z) (scaleFibre s (V.map i (z - x)))
  nlinarith

end KnotContact.Compactness

/-
Fields on three-space whose rays are dual to the fibre sphere.
-/
import Canon.Lemmas.KnotContact.DualField.Framing
import Canon.Lemmas.KnotContact.DualField.Generic
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Lines

/-!
# Dual fields

A knot with nondegenerate chords has a field on space that vanishes nowhere, is negative on the
tangent vectors of the knot, whose rays miss the chords and are transverse to given maps of the
plane, and for which normal fields push the knot off to curves with linking number `-1`.  It is a
constant plus a field near the opposite of the tangent of the knot.

## Main result

* `KnotContact.exists_field_transverse`
-/

open MeasureTheory Module Set
open scoped RealInnerProductSpace ContDiff Manifold

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {N : ℝ → Space}

/-- The unit tangent is a positive multiple of the velocity. -/
theorem deriv_eq_smul_unitTangent (K : SpaceKnot) (s : ℝ) :
    0 < ‖deriv (K 0) s‖ ∧ deriv (K 0) s = ‖deriv (K 0) s‖ • unitTangent K s := by
  have h := norm_pos_iff.2 (K.deriv_ne_zero 0 s)
  exact ⟨h, (smul_inv_smul₀ h.ne' _).symm⟩

/-- A vector near a unit vector has a large inner product with it. -/
theorem half_le_inner_of_norm_sub_lt {x y : Space} (hy : ‖y‖ = 1) (h : ‖x - y‖ < 1 / 2) :
    1 / 2 < ⟪x, y⟫ := by
  have h1 : ⟪x, y⟫ = 1 + ⟪x - y, y⟫ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hy]
    ring
  have h2 := abs_real_inner_le_norm (x - y) y
  rw [hy, mul_one] at h2
  linarith [neg_le_of_abs_le h2]

/-- A small constant added to a unit field `w`, and the field normal to the sum near a unit field
`v` that is normal to `w`. -/
theorem inner_normal_add {v w c n : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫ = 0)
    (hc : ‖c‖ < 1 / 4) (hn : ‖n‖ = 1) (hvn : 1 / 2 < ⟪v, n⟫) :
    w + c ≠ 0 ∧ ⟪‖w + c‖ ^ 2 • v - ⟪v, c⟫ • (w + c), w + c⟫ = 0 ∧
      0 < ⟪‖w + c‖ ^ 2 • v - ⟪v, c⟫ • (w + c), n⟫ := by
  have h1 : 3 / 4 < ‖w + c‖ := by
    have := norm_sub_le (w + c) c
    rw [add_sub_cancel_right, hw] at this
    linarith
  refine ⟨fun h => ?_, ?_, ?_⟩
  · rw [h, norm_zero] at h1
    linarith
  · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      inner_add_right, hvw, zero_add, mul_comm, sub_self]
  · have h2 := abs_real_inner_le_norm v c
    have h3 := abs_real_inner_le_norm (w + c) n
    rw [hv, one_mul] at h2
    rw [hn, mul_one] at h3
    have h4 : |⟪v, c⟫ * ⟪w + c, n⟫| ≤ 1 / 4 * ‖w + c‖ := by
      rw [abs_mul]
      exact mul_le_mul (h2.trans hc.le) h3 (abs_nonneg _) (by norm_num)
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    have h5 : 0 < ‖w + c‖ := by linarith
    have h6 := mul_pos (pow_pos h5 2) (sub_pos.2 hvn)
    have h7 := mul_pos h5 (show 0 < ‖w + c‖ - 1 / 2 by linarith)
    linarith [(abs_le.1 h4).2]

/-- **Dual fields exist.** -/
theorem exists_field_transverse (hK : HasNondegenerateChords K) {ι : Type*} [Countable ι]
    {f : ι → ℝ × ℝ → Phase} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ∃ w : Space → Space, ContDiff ℝ ∞ w ∧ (∀ q, w q ≠ 0) ∧
      (∀ s, ⟪w (K 0 s), deriv (K 0) s⟫ < 0) ∧
      (∀ c : ReebChord K, ∀ τ, ∀ b : ℝ × Space,
        reebFlow τ c.start ≠ (b.2, Real.exp b.1 • w b.2)) ∧
      (∃ v : Space → Space, ContDiff ℝ ∞ v ∧ (∀ q, v q ≠ 0 ∧ ⟪v q, w q⟫ = 0) ∧
        ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
          Knot.lk (K 0) (fun s => K 0 s + ε • v (K 0 s)) = -1) ∧
      ∀ i, Manifold.Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase) (f i)
        fun b : ℝ × Space => (b.2, Real.exp b.1 • w b.2) := by
  obtain ⟨N, hN⟩ := exists_isSeifertNormal K
  obtain ⟨v, w', hv, hw', hvw', hnear⟩ := hN.exists_fields (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨w, hw, hww'⟩ : ∃ w : Space → Space, ContDiff ℝ ∞ w ∧ ∀ q, w q = -w' q :=
    ⟨_, hw'.neg, fun q => rfl⟩
  have hvw (q) : ‖v q‖ = 1 ∧ ‖w q‖ = 1 ∧ ⟪v q, w q⟫ = 0 := by simpa [hww'] using hvw' q
  have := hK.hasMorseChords.finite_reebChord
  have hchord : ∀ᵐ c : Space, ∀ d : ReebChord K, ∀ τ, ∀ b : ℝ × Space,
      reebFlow τ d.start ≠ (b.2, Real.exp b.1 • (w b.2 + c)) :=
    ae_all_iff.2 fun d => ae_notMem_rays (by simp) hw (by unfold reebFlow; fun_prop)
  have hdisc : ∀ᵐ c : Space, ∀ i,
      Manifold.Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase) (f i)
        fun b : ℝ × Space => (b.2, Real.exp b.1 • (w b.2 + c)) :=
    ae_all_iff.2 fun i => ae_transverse_rays (by simp) hw (hf i)
  obtain ⟨c, ⟨hc1, hc2⟩, hc⟩ := (Measure.dense_of_ae (hchord.and hdisc)).exists_dist_lt 0
    (show (0 : ℝ) < 1 / 4 by norm_num)
  rw [dist_zero_left] at hc
  have hT : ∀ s, ‖unitTangent K s‖ = 1 := fun s => (isUnitPair_unitTangent hN s).1
  have hneg : ∀ s, ⟪w (K 0 s) + c, deriv (K 0) s⟫ < 0 := fun s => by
    obtain ⟨h1, h2⟩ := deriv_eq_smul_unitTangent K s
    rw [h2, real_inner_smul_right, inner_add_left, hww', inner_neg_left]
    refine mul_neg_of_pos_of_neg h1 ?_
    have h3 := half_le_inner_of_norm_sub_lt (hT s) (hnear s).2
    have h4 := abs_real_inner_le_norm c (unitTangent K s)
    rw [hT, mul_one] at h4
    linarith [le_of_abs_le h4]
  have hn : ∀ s, ‖(torusPoint K N s (-s)).2‖ = 1 := fun s =>
    norm_tangent (isUnitPair_unitTangent hN s) _
  let V : Space → Space := fun q => ‖w q + c‖ ^ 2 • v q - ⟪v q, c⟫ • (w q + c)
  have hwc : ContDiff ℝ ∞ fun q => w q + c := hw.add contDiff_const
  have hV : ContDiff ℝ ∞ V :=
    ((hwc.norm_sq ℝ).smul hv).sub ((hv.inner ℝ contDiff_const).smul hwc)
  have hself : ∀ q, w q + c ≠ 0 ∧ ⟪V q, w q + c⟫ = 0 ∧ 0 < ⟪V q, v q⟫ := fun q =>
    inner_normal_add (hvw q).1 (hvw q).2.1 (hvw q).2.2 hc (hvw q).1 (by
      rw [real_inner_self_eq_norm_sq, (hvw q).1]
      norm_num)
  have hV0 : ∀ q, V q ≠ 0 := fun q h => by
    have := (hself q).2.2
    rw [h, inner_zero_left] at this
    exact lt_irrefl _ this
  refine ⟨fun q => w q + c, hwc, fun q => (hself q).1, hneg, hc1, ⟨V, hV, fun q => ⟨hV0 q,
    (hself q).2.1⟩, hN.lk_eq_of_angle (hV.comp (K.contDiff 0))
      (fun s => congrArg V (K.periodic 0 s)) (fun s a (h : V (K 0 s) = _) => ?_) contDiff_neg
      (fun s => ?_) fun s => ?_⟩, hc2⟩
  · have h1 := (hself (K 0 s)).2.1
    rw [h, real_inner_smul_left, real_inner_comm] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_right (hneg s).ne
    exact hV0 (K 0 s) (by rw [h, h2, zero_smul])
  · push_cast
    ring
  · exact (inner_normal_add (hvw _).1 (hvw _).2.1 (hvw _).2.2 hc (hn s)
      (half_le_inner_of_norm_sub_lt (hn s) (hnear s).1)).2.2

end KnotContact

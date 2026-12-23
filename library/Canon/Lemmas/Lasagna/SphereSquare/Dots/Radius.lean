/-
Enlarging the bidisc of a normal filling.
-/
import Canon.Lemmas.Lasagna.SphereSquare.NormalForm
import Canon.Lemmas.Lasagna.SphereSquare.Position.ChartInverse

/-!
# A larger radius

The point `(ξ, w)` of the chart along `{north} × S²` with `ξ` small lies in the bidisc of radius
`R` of the plain chart exactly when `‖ξ‖ ≥ 1 / R`, and likewise along the antidiagonal.  So a
normal filling stays normal when the radius is enlarged.

## Main results

* `Lasagna.SphereSquare.fibreEndChart_mem_closedBidisc_iff`,
  `Lasagna.SphereSquare.sectionEndChart_mem_closedBidisc_iff`: points near the ends.
* `Lasagna.SphereSquare.EndData.IsNormalFilling.withRadius`: the larger radius.
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric Set

noncomputable section

namespace Lasagna.SphereSquare

/-- The height in the plain chart of a point near `{north} × S²` is bounded. -/
theorem norm_endHeight_le {ξ w : ℂ} (h : 2 * ‖ξ‖ * ‖w‖ ≤ 1) :
    ‖endHeight ξ w‖ ≤ 2 * (‖ξ‖ + ‖w‖) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [endHeight]
  have hlow : 1 / 2 ≤ ‖w * conj ξ + 1‖ := by
    have hn : ‖w * conj ξ‖ = ‖w‖ * ‖ξ‖ := by rw [norm_mul, Complex.norm_conj]
    have := norm_sub_norm_le (1 : ℂ) (-(w * conj ξ))
    rw [norm_one, norm_neg, sub_neg_eq_add, add_comm (1 : ℂ), hn] at this
    nlinarith [this]
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  rw [endHeight, norm_div, norm_mul, norm_mul, Complex.norm_conj,
    mul_comm ‖ξ - w‖, mul_div_mul_left _ _ hpos.ne',
    div_le_iff₀ (lt_of_lt_of_le (by norm_num) hlow)]
  have h1 := norm_sub_le ξ w
  nlinarith [mul_le_mul_of_nonneg_left hlow (add_nonneg hpos.le (norm_nonneg w))]

/-- A point near `{north} × S²` in the closed bidisc of radius `R` has `‖ξ‖ ≥ 1 / R`. -/
theorem inv_le_norm_of_fibreEndChart_mem {R : ℝ} {ξ w : ℂ} (h : 2 * ‖ξ‖ * ‖w‖ ≤ 1)
    (hm : fibreEndChart (ξ, w) ∈ plainChart '' {z | ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R}) : R⁻¹ ≤ ‖ξ‖ := by
  obtain ⟨z, hz, he⟩ := hm
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have hr : fibreEndChart ((0 : ℂ), w) ∈ range plainChart := he ▸ mem_range_self z
    rw [range_plainChart] at hr
    exact absurd (Or.inl (show spherePoint (1, 0) = northPole from spherePoint_one_zero)) hr
  have hw : w * conj ξ + 1 ≠ 0 := fun h0 => by
    have : ‖w * conj ξ‖ = 1 := by rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_conj] at this
    nlinarith
  rw [plainChart_injective (he.trans (plainChart_eq_fibreEndChart hξ hw).symm)] at hz
  have h1 : ‖ξ⁻¹‖ ≤ R := hz.1
  rw [norm_inv] at h1
  exact inv_le_of_inv_le₀ (norm_pos_iff.2 hξ) h1

/-- A point near `{north} × S²` is in the closed bidisc exactly when `‖ξ‖ ≥ 1 / R`. -/
theorem fibreEndChart_mem_closedBidisc_iff {R : ℝ} {ξ w : ℂ} (hR : 0 < R)
    (h : 2 * ‖ξ‖ * ‖w‖ ≤ 1) (h' : 2 * (‖ξ‖ + ‖w‖) ≤ R) :
    fibreEndChart (ξ, w) ∈ plainChart '' {z | ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R} ↔ R⁻¹ ≤ ‖ξ‖ := by
  refine ⟨inv_le_norm_of_fibreEndChart_mem h, fun hle => ?_⟩
  have hξ : ξ ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hle
    exact absurd hle (not_le.2 (inv_pos.2 hR))
  have hw : w * conj ξ + 1 ≠ 0 := fun h0 => by
    have : ‖w * conj ξ‖ = 1 := by rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_conj] at this
    nlinarith
  rw [← plainChart_eq_fibreEndChart hξ hw]
  refine ⟨_, ⟨?_, (norm_endHeight_le h).trans h'⟩, rfl⟩
  show ‖ξ⁻¹‖ ≤ R
  rw [norm_inv]
  exact inv_le_of_inv_le₀ hR hle

/-- A point near the antidiagonal is in the closed bidisc exactly when `‖v‖ ≥ 1 / R`. -/
theorem sectionEndChart_mem_closedBidisc_iff {R : ℝ} {x v : ℂ} (hR : 0 < R) (hx : ‖x‖ ≤ R) :
    sectionEndChart (x, v) ∈ plainChart '' {z | ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R} ↔ R⁻¹ ≤ ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [norm_zero]
    refine ⟨fun hm => absurd (image_subset_range _ _ hm) fun hr => ?_,
      fun hle => absurd hle (not_le.2 (inv_pos.2 hR))⟩
    rw [range_plainChart] at hr
    refine hr (Or.inr ?_)
    show spherePoint (1 + x * 0, 0 - conj x) = -spherePoint (x, 1)
    rw [← spherePoint_neg_one_conj, mul_zero, add_zero, zero_sub]
    simpa using (spherePoint_mul (c := (-1 : ℂ)) (by simp) (1, -conj x)).symm
  rw [← plainChart_eq_sectionEndChart hv]
  constructor
  · rintro ⟨z, hz, he⟩
    rw [plainChart_injective he] at hz
    have h1 : ‖v⁻¹‖ ≤ R := hz.2
    rw [norm_inv] at h1
    exact inv_le_of_inv_le₀ (norm_pos_iff.2 hv) h1
  · intro hle
    refine ⟨_, ⟨hx, ?_⟩, rfl⟩
    show ‖v⁻¹‖ ≤ R
    rw [norm_inv]
    exact inv_le_of_inv_le₀ hR hle

namespace EndData

variable {k₁ k₂ : ℕ} (D : EndData k₁ k₂) {R : ℝ}

/-- The same discs with a larger radius. -/
def withRadius (h : D.radius ≤ R) : EndData k₁ k₂ where
  __ := D
  radius := R
  four_lt_radius := D.four_lt_radius.trans_le h
  fibre_lt a := (D.fibre_lt a).trans_le h
  antidiag_lt b := (D.antidiag_lt b).trans_le h

/-- The points outside the larger bidisc of the discs through `{north} × S²`. -/
theorem fibreEndChart_image_fibreDisc_diff (h : D.radius ≤ R) (a : Fin k₁) :
    fibreEndChart '' D.fibreDisc a \ plainChart '' {z | ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R} =
      fibreEndChart '' (D.withRadius h).fibreDisc a := by
  have hR0 : 0 < D.radius := lt_trans (by norm_num) D.four_lt_radius
  have hR : 0 < R := hR0.trans_le h
  have ha := D.fibre_lt a
  have key : ∀ ξ : ℂ, ‖ξ‖ < D.radius⁻¹ →
      (fibreEndChart (ξ, D.fibre a) ∈ plainChart '' {z | ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R} ↔
        R⁻¹ ≤ ‖ξ‖) := fun ξ hξ => by
    have h1 : ‖ξ‖ * D.radius < 1 := (lt_div_iff₀ hR0).1 (by rwa [one_div])
    refine fibreEndChart_mem_closedBidisc_iff hR ?_ ?_
    · nlinarith [norm_nonneg ξ, norm_nonneg (D.fibre a)]
    · nlinarith [norm_nonneg ξ, norm_nonneg (D.fibre a)]
  ext p
  constructor
  · rintro ⟨⟨⟨ξ, w⟩, ⟨hξ, hw⟩, rfl⟩, hn⟩
    simp only at hξ hw
    subst hw
    exact ⟨(ξ, D.fibre a), ⟨not_le.1 fun hle => hn ((key ξ hξ).2 hle), rfl⟩, rfl⟩
  · rintro ⟨⟨ξ, w⟩, ⟨hξ, hw⟩, rfl⟩
    change ‖ξ‖ < R⁻¹ at hξ
    change w = D.fibre a at hw
    subst hw
    have hξ' : ‖ξ‖ < D.radius⁻¹ := hξ.trans_le (inv_anti₀ hR0 h)
    exact ⟨⟨_, ⟨hξ', rfl⟩, rfl⟩, fun hm => absurd hξ (not_lt.2 ((key ξ hξ').1 hm))⟩

/-- The points outside the larger bidisc of the discs through the antidiagonal. -/
theorem sectionEndChart_image_antidiagDisc_diff (h : D.radius ≤ R) (b : Fin k₂) :
    sectionEndChart '' D.antidiagDisc b \ plainChart '' {z | ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R} =
      sectionEndChart '' (D.withRadius h).antidiagDisc b := by
  have hR0 : 0 < D.radius := lt_trans (by norm_num) D.four_lt_radius
  have hR : 0 < R := hR0.trans_le h
  have hx : ‖D.antidiag b‖ ≤ R := by
    have := D.antidiag_lt b
    linarith [norm_nonneg (D.antidiag b)]
  ext p
  constructor
  · rintro ⟨⟨⟨x, v⟩, ⟨hx', hv⟩, rfl⟩, hn⟩
    simp only at hx' hv
    subst hx'
    exact ⟨(D.antidiag b, v), ⟨rfl,
      not_le.1 fun hle => hn ((sectionEndChart_mem_closedBidisc_iff hR hx).2 hle)⟩, rfl⟩
  · rintro ⟨⟨x, v⟩, ⟨hx', hv⟩, rfl⟩
    change x = D.antidiag b at hx'
    change ‖v‖ < R⁻¹ at hv
    subst hx'
    exact ⟨⟨_, ⟨rfl, hv.trans_le (inv_anti₀ hR0 h)⟩, rfl⟩,
      fun hm => absurd hv (not_lt.2 ((sectionEndChart_mem_closedBidisc_iff hR hx).1 hm))⟩

variable {D} {ι : Type} [Finite ι] {L : ι → SphereLink}
  {F : Filling productOrientation (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2))
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) L}

/-- A normal filling is normal for every larger radius. -/
theorem IsNormalFilling.withRadius (hF : D.IsNormalFilling F) (h : D.radius ≤ R) :
    (D.withRadius h).IsNormalFilling F := by
  have hR0 : 0 < D.radius := lt_trans (by norm_num) D.four_lt_radius
  have hinv : R⁻¹ ≤ D.radius⁻¹ := inv_anti₀ hR0 h
  refine ⟨fun i => (hF.image_subset i).trans (image_mono fun z hz =>
    ⟨hz.1.trans_le h, hz.2.trans_le h⟩), ?_,
    fun a z hz => hF.fibre_frames a z ⟨hz.1.trans_le hinv, hz.2⟩,
    fun a z hz => hF.fibre_normal a z ⟨hz.1.trans_le hinv, hz.2⟩,
    fun b z hz => hF.antidiag_frames b z ⟨hz.1, hz.2.trans_le hinv⟩,
    fun b z hz => hF.antidiag_normal b z ⟨hz.1, hz.2.trans_le hinv⟩⟩
  have hsub : plainChart '' {z | ‖z.1‖ ≤ D.radius ∧ ‖z.2‖ ≤ D.radius} ⊆
      plainChart '' {z | ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R} :=
    image_mono fun z hz => ⟨hz.1.trans h, hz.2.trans h⟩
  show F.surface.carrier \ plainChart '' {z | ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R} = _
  rw [← union_eq_right.2 hsub, ← sdiff_sdiff, hF.carrier_diff, union_sdiff_distrib, iUnion_sdiff,
    iUnion_sdiff]
  simp only [fibreEndChart_image_fibreDisc_diff D h, sectionEndChart_image_antidiagDisc_diff D h]

end EndData

end Lasagna.SphereSquare

end

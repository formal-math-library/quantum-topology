/-
The discs of an end datum in the plain chart and in the charts along the two ends.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Cut.SphereMap
import Canon.Lemmas.Lasagna.SphereSquare.Dots.Radius
import Canon.Lemmas.Lasagna.SphereSquare.EndLinkModel.EndPosition
import Canon.Lemmas.Lasagna.SphereSquare.Position.Ends

/-!
# The discs at infinity

Each disc of an end datum has a coordinate `ξ`, zero where it meets its sphere at infinity.  For
`0 < ‖ξ‖ < 1 / radius` the disc lies in the plain chart, with bidisc gauge `1 / ‖ξ‖`, so a larger
bidisc sphere meets it in the circle that gives the component of the end link.

## Main definitions

* `Lasagna.SphereSquare.EndData.discChart`, `Lasagna.SphereSquare.EndData.discPlain`: a disc in
  `S² × S²` and in plain coordinates.

## Main results

* `Lasagna.SphereSquare.EndData.discPlain_spec`: the gauge along a disc.
* `Lasagna.SphereSquare.EndData.discChart_inj`: the discs are disjoint and embedded.
* `Lasagna.SphereSquare.EndData.endCurve_withRadius`: the circles at a larger radius.
* `Lasagna.SphereSquare.EndData.exists_carrier_eq`: a normal surface outside the bidisc.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.SphereSquare

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Close to `{north} × S²` the first plain coordinate dominates. -/
theorem endHeight_dominated {R : ℝ} {ξ w : ℂ} (hR : 4 * (‖w‖ + 1) < R) (h0 : ξ ≠ 0)
    (hξ : ‖ξ‖ < R⁻¹) :
    w * conj ξ + 1 ≠ 0 ∧ 2 * ‖endHeight ξ w‖ ≤ ‖ξ⁻¹‖ := by
  have hR0 : 4 < R := by linarith [norm_nonneg w]
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 h0
  have h1 : ‖ξ‖ * R < 1 := (lt_div_iff₀ (by linarith)).1 (by rwa [one_div])
  have h2 : 2 * ‖ξ‖ * ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w]
  refine ⟨fun h => ?_, ?_⟩
  · have h' : ‖w * conj ξ‖ = 1 := by rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_conj] at h'
    nlinarith
  · have h3 : R ≤ ‖ξ⁻¹‖ := by
      rw [norm_inv]
      exact (le_inv_comm₀ hpos (by linarith)).1 hξ.le
    have h4 := norm_endHeight_le h2
    nlinarith

namespace EndData

variable {k₁ k₂ : ℕ} (D : EndData k₁ k₂)

/-- The disc `j` in `S² × S²`. -/
def discChart : Fin k₁ ⊕ Fin k₂ → ℂ → S2 × S2
  | .inl a, ξ => fibreEndChart (ξ, D.fibre a)
  | .inr b, v => sectionEndChart (D.antidiag b, v)

/-- The disc `j` in plain coordinates, off its centre. -/
def discPlain : Fin k₁ ⊕ Fin k₂ → ℂ → ℂ × ℂ
  | .inl a, ξ => (ξ⁻¹, endHeight ξ (D.fibre a))
  | .inr b, v => (D.antidiag b, v⁻¹)

/-- The sign of the disc `j`. -/
def discSign : Fin k₁ ⊕ Fin k₂ → ℝ := Sum.elim D.fibreSign D.antidiagSign

theorem discSign_eq (j : Fin k₁ ⊕ Fin k₂) : D.discSign j = 1 ∨ D.discSign j = -1 := by
  rcases j with a | b
  · exact D.fibreSign_eq a
  · exact D.antidiagSign_eq b

theorem radius_pos : 0 < D.radius := lt_trans (by norm_num) D.four_lt_radius

/-- Off its centre a disc lies in the plain chart, where its gauge is the inverse of `‖ξ‖`. -/
theorem discPlain_spec (j : Fin k₁ ⊕ Fin k₂) {ξ : ℂ} (h0 : ξ ≠ 0) (hξ : ‖ξ‖ < D.radius⁻¹) :
    plainChart (D.discPlain j ξ) = D.discChart j ξ ∧
      bidiscRadius (D.discPlain j ξ) = ‖ξ‖⁻¹ ∧ D.discPlain j ξ ≠ 0 := by
  rcases j with a | b
  · obtain ⟨hne, hdom⟩ := endHeight_dominated (D.fibre_lt a) h0 hξ
    refine ⟨plainChart_eq_fibreEndChart h0 hne, ?_, fun h => inv_ne_zero h0 (congrArg Prod.fst h)⟩
    show bidiscRadius (ξ⁻¹, endHeight ξ (D.fibre a)) = _
    rw [bidiscRadius_eq_fst hdom, norm_inv]
  · refine ⟨plainChart_eq_sectionEndChart h0, ?_, fun h => inv_ne_zero h0 (congrArg Prod.snd h)⟩
    show bidiscRadius (D.antidiag b, ξ⁻¹) = _
    rw [bidiscRadius_eq_snd, norm_inv]
    show 2 * ‖D.antidiag b‖ ≤ ‖ξ⁻¹‖
    have h3 : D.radius ≤ ‖ξ⁻¹‖ := by
      rw [norm_inv]
      exact (le_inv_comm₀ (norm_pos_iff.2 h0) D.radius_pos).1 hξ.le
    linarith [D.antidiag_lt b, norm_nonneg (D.antidiag b)]

/-- The centres of the discs are not in the plain chart. -/
theorem discChart_zero_notMem (j : Fin k₁ ⊕ Fin k₂) : D.discChart j 0 ∉ range plainChart := by
  rw [range_plainChart, notMem_compl_iff]
  rcases j with a | b
  · exact Or.inl (fibreEndChart_mem_fibreEnd.2 rfl)
  · exact Or.inr (sectionEndChart_mem_sectionEnd.2 rfl)

/-- A disc through `{north} × S²` meets none through the antidiagonal. -/
theorem fibre_ne_antidiag (a : Fin k₁) (b : Fin k₂) {ξ η : ℂ} (hξ : ‖ξ‖ < D.radius⁻¹) :
    fibreEndChart (ξ, D.fibre a) ≠ sectionEndChart (D.antidiag b, η) := fun h => by
  have h1 : spherePoint (1, ξ) = spherePoint (D.antidiag b, 1) := (Prod.ext_iff.1 h).1
  have h2 := cross_eq_of_spherePoint_eq (one_mk_ne_zero ξ) (mk_one_ne_zero _) h1
  simp only [one_mul] at h2
  have h3 : (1 : ℝ) = ‖D.antidiag b‖ * ‖ξ‖ := by rw [← norm_mul, ← h2, norm_one]
  have h4 : ‖ξ‖ * D.radius < 1 := (lt_div_iff₀ D.radius_pos).1 (by rwa [one_div])
  have := D.antidiag_lt b
  nlinarith [norm_nonneg (D.antidiag b), norm_nonneg ξ]

/-- The discs are disjoint and embedded. -/
theorem discChart_inj {i j : Fin k₁ ⊕ Fin k₂} {ξ η : ℂ} (hξ : ‖ξ‖ < D.radius⁻¹)
    (hη : ‖η‖ < D.radius⁻¹) (h : D.discChart i ξ = D.discChart j η) : i = j ∧ ξ = η := by
  rcases i with a | b <;> rcases j with a' | b'
  · obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 (fibreEndChart_injective h)
    exact ⟨congrArg Sum.inl (D.fibre_injective h2), rfl⟩
  · exact absurd h (D.fibre_ne_antidiag a b' hξ)
  · exact absurd h.symm (D.fibre_ne_antidiag a' b hη)
  · obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 (sectionEndChart_injective h)
    exact ⟨congrArg Sum.inr (D.antidiag_injective h1), rfl⟩

/-- The coordinate of the point at time `t` of the circle of radius `1 / R` on the disc `j`. -/
def circleParam (R : ℝ) (j : Fin k₁ ⊕ Fin k₂) (t : ℝ) : ℂ :=
  (R⁻¹ : ℂ) * conj (EndLinkModel.circleAt (D.discSign j) t)

theorem norm_circleParam {R : ℝ} (hR : 0 < R) (j : Fin k₁ ⊕ Fin k₂) (t : ℝ) :
    ‖D.circleParam R j t‖ = R⁻¹ := by
  rw [circleParam, norm_mul, Complex.norm_conj, EndLinkModel.norm_circleAt, mul_one, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hR.le]

theorem circleParam_ne_zero {R : ℝ} (hR : 0 < R) (j : Fin k₁ ⊕ Fin k₂) (t : ℝ) :
    D.circleParam R j t ≠ 0 :=
  norm_pos_iff.1 (D.norm_circleParam hR j t ▸ inv_pos.2 hR)

/-- The velocity of the circle on the disc. -/
theorem hasDerivAt_circleParam (R : ℝ) (j : Fin k₁ ⊕ Fin k₂) (t : ℝ) :
    HasDerivAt (D.circleParam R j)
      (-((D.discSign j : ℂ) * Complex.I * D.circleParam R j t)) t := by
  have h := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t
    (EndLinkModel.hasDerivAt_circleAt (D.discSign j) t)).const_mul (R⁻¹ : ℂ)
  refine h.congr_deriv ?_
  simp [circleParam]
  ring

/-- Every point of the circle of radius `1 / R` is reached. -/
theorem exists_circleParam_eq {R : ℝ} (hR : 0 < R) (j : Fin k₁ ⊕ Fin k₂) {ξ : ℂ}
    (hξ : ‖ξ‖ = R⁻¹) : ∃ t, D.circleParam R j t = ξ := by
  have h1 : ‖(R : ℂ) * conj ξ‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, hξ, Complex.norm_real, Real.norm_of_nonneg hR.le,
      mul_inv_cancel₀ hR.ne']
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).1 h1
  refine ⟨D.discSign j * θ, ?_⟩
  have hs : D.discSign j * (D.discSign j * θ) = θ := by
    rcases D.discSign_eq j with h | h <;> rw [h] <;> ring
  rw [circleParam, EndLinkModel.circleAt, hs, hθ, map_mul, Complex.conj_conj,
    Complex.conj_ofReal, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hR.ne'), one_mul]

/-- At a larger radius the curves of the end link are the scaled circles on the discs. -/
theorem endCurve_withRadius {R : ℝ} (h : D.radius ≤ R) (j : Fin k₁ ⊕ Fin k₂) (t : ℝ) :
    (D.withRadius h).endCurve j t = R⁻¹ • D.discPlain j (D.circleParam R j t) := by
  have hR : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (D.radius_pos.trans_le h).ne'
  have hc : ∀ σ : ℝ, (conj (EndLinkModel.circleAt σ t))⁻¹ = EndLinkModel.circleAt σ t := fun σ =>
    inv_eq_of_mul_eq_one_left (by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, EndLinkModel.norm_circleAt]
      simp)
  rcases j with a | b <;> refine Prod.ext ?_ ?_ <;>
    simp [endCurve, withRadius, discPlain, circleParam, discSign, EndLinkModel.circleAt,
      Complex.real_smul]
  all_goals
    rw [mul_left_comm (R : ℂ)⁻¹, inv_mul_cancel₀ hR, mul_one]
    have := hc
    simp [EndLinkModel.circleAt] at this
    rw [this]

variable {D} {ι : Type} [Finite ι] {L : ι → SphereLink}
  {F : Filling productOrientation (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2)) (S2 × S2)) L}

/-- The points of the discs lie on the surface of a normal filling. -/
theorem discChart_mem (hF : D.IsNormalFilling F) (j : Fin k₁ ⊕ Fin k₂) {ξ : ℂ}
    (hξ : ‖ξ‖ < D.radius⁻¹) : D.discChart j ξ ∈ F.surface.carrier := by
  have : D.discChart j ξ ∈ (⋃ a, fibreEndChart '' D.fibreDisc a) ∪
      ⋃ b, sectionEndChart '' D.antidiagDisc b := by
    rcases j with a | b
    · exact Or.inl (mem_iUnion.2 ⟨a, (ξ, D.fibre a), ⟨hξ, rfl⟩, rfl⟩)
    · exact Or.inr (mem_iUnion.2 ⟨b, (D.antidiag b, ξ), ⟨rfl, hξ⟩, rfl⟩)
  rw [← hF.carrier_diff] at this
  exact this.1

/-- A point of a normal surface outside the bidisc is on a disc. -/
theorem exists_carrier_eq (hF : D.IsNormalFilling F) {x : S2 × S2} (hx : x ∈ F.surface.carrier)
    (h : ∀ z, plainChart z = x → D.radius < bidiscRadius z) :
    ∃ j ξ, ‖ξ‖ < D.radius⁻¹ ∧ D.discChart j ξ = x := by
  have hn : x ∉ plainChart '' {z | ‖z.1‖ ≤ D.radius ∧ ‖z.2‖ ≤ D.radius} := fun ⟨z, hz, he⟩ =>
    (h z he).not_ge ((bidiscRadius_le_max z).trans (max_le hz.1 hz.2))
  have hu : x ∈ (⋃ a, fibreEndChart '' D.fibreDisc a) ∪
      ⋃ b, sectionEndChart '' D.antidiagDisc b := hF.carrier_diff ▸ ⟨hx, hn⟩
  rcases hu with hx' | hx'
  · obtain ⟨a, ⟨ξ, w⟩, ⟨hξ, hw⟩, rfl⟩ := mem_iUnion.1 hx'
    exact ⟨.inl a, ξ, hξ, by simp only at hw; rw [hw]; rfl⟩
  · obtain ⟨b, ⟨s, v⟩, ⟨hs, hv⟩, rfl⟩ := mem_iUnion.1 hx'
    exact ⟨.inr b, v, hv, by simp only at hs; rw [hs]; rfl⟩

end EndData

end Lasagna.SphereSquare

end

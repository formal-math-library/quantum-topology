/-
A torus around the axis of the annulus.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Paraboloid
import Canon.Lemmas.FurtherNotions.AnnularCobordism.SphereWindow

/-!
# A torus around the axis

The boundary of a solid torus that goes around the axis, off the rest of a dotted surface, has the
value `2` in the Bar-Natan category of the annulus: a neck is cut into a sphere with one dot, in two
ways.

## Main results

* `FurtherNotions.AnnularCobordism.cls_eq_two_smul_of_torus`: this value.
-/

open Set TopologicalSpace Function Manifold
open scoped ContDiff Topology Real

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface

/-! ### The sphere -/

/-- The squared radius of the sphere into which a neck that closes up is cut. -/
def ringProfile (u : ℝ) : ℝ := if u = 0 then 1 else capProfile (-u⁻¹)

/-- Up to `2` in absolute value the squared radius is `1`. -/
theorem ringProfile_of_le {u : ℝ} (h : |u| ≤ 2) : ringProfile u = 1 := by
  rw [ringProfile]
  split_ifs with h0
  · rfl
  · refine capProfile_of_ge ?_
    rw [neg_sq, inv_pow, ← sq_abs, one_div]
    have h1 := abs_pos.2 h0
    exact inv_anti₀ (by positivity) (by nlinarith)

/-- From `8 / 3` on in absolute value the squared radius is `16 / u ^ 2 - 1`. -/
theorem ringProfile_of_ge {u : ℝ} (h : 8 / 3 ≤ |u|) : ringProfile u = 16 * (u ^ 2)⁻¹ - 1 := by
  have h1 : 0 < |u| := by linarith
  rw [ringProfile, if_neg (abs_pos.1 h1), capProfile_of_le, neg_sq, inv_pow]
  rw [neg_sq, inv_pow, ← sq_abs, inv_le_comm₀ (by positivity) (by norm_num)]
  nlinarith

/-- The squared radius of the sphere is a smooth function. -/
theorem contDiff_ringProfile : ContDiff ℝ ∞ ringProfile := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : |u| < 2
  · refine (contDiffAt_const (c := 1)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hu] with v hv
    exact ringProfile_of_le (le_of_lt hv)
  · have h0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    refine (contDiff_capProfile.contDiffAt.comp u
      (contDiffAt_inv ℝ h0).neg).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds h0] with v hv
    rw [ringProfile, if_neg hv]
    rfl

/-- The radius of the sphere is at most `2`. -/
theorem ringProfile_le (u : ℝ) : ringProfile u ≤ 2 ^ 2 := by
  rw [ringProfile]
  split_ifs
  · norm_num
  · linarith [capProfile_le_three (-u⁻¹)]

/-- The squared radius has the signs of that of an ellipsoid. -/
theorem ringProfile_sign (u : ℝ) : 0 < ringProfile u ∧ 0 < 1 - (u / 4) ^ 2 ∨
    ringProfile u < 0 ∧ 1 - (u / 4) ^ 2 < 0 ∨ ringProfile u = 0 ∧ 1 - (u / 4) ^ 2 = 0 ∧
      0 < deriv ringProfile u * deriv (fun u : ℝ => 1 - (u / 4) ^ 2) u := by
  have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
  have h0 := abs_nonneg u
  rcases lt_trichotomy |u| 4 with h | h | h
  · refine Or.inl ⟨?_, by nlinarith⟩
    rcases le_total |u| (8 / 3) with h1 | h1
    · rw [ringProfile]
      split_ifs with hu
      · exact one_pos
      · refine zero_lt_one.trans_le (one_le_capProfile_of_eighth_le ?_)
        rw [neg_sq, inv_pow, hsq, one_div]
        exact inv_anti₀ (pow_pos (abs_pos.2 hu) 2) (by nlinarith)
    · rw [ringProfile_of_ge h1, sub_pos, ← div_eq_mul_inv, one_lt_div (by nlinarith)]
      nlinarith
  · have hu : u ^ 2 = 16 := by rw [hsq, h]; norm_num
    have hu0 : u ≠ 0 := by
      rintro rfl
      norm_num at hu
    refine Or.inr (Or.inr ⟨?_, by linarith, ?_⟩)
    · rw [ringProfile_of_ge (by linarith), hu]
      norm_num
    · have h1 : HasDerivAt ringProfile (16 * (-(2 * u) / (u ^ 2) ^ 2)) u := by
        have h2 := ((((hasDerivAt_pow 2 u).fun_inv (pow_ne_zero 2 hu0)).const_mul 16).sub_const 1)
        refine (h2.congr_deriv (by simp)).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
          (show 8 / 3 < |u| by linarith)] with v hv
        exact ringProfile_of_ge (le_of_lt hv)
      have h2 : HasDerivAt (fun u : ℝ => 1 - (u / 4) ^ 2) (-(2 * (u / 4) * (1 / 4))) u := by
        refine ((((hasDerivAt_id u).div_const 4).fun_pow 2).const_sub 1).congr_deriv ?_
        simp
      rw [h1.deriv, h2.deriv, hu]
      nlinarith
  · refine Or.inr (Or.inl ⟨?_, by nlinarith⟩)
    rw [ringProfile_of_ge (by linarith), sub_neg, ← div_eq_mul_inv, div_lt_one (by nlinarith)]
    nlinarith

/-- The sphere bounds a ball. -/
theorem exists_ringBall : ∃ Ψ Ψ' : ℂ × ℝ → ℂ × ℝ, ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψ' ∧
    LeftInverse Ψ' Ψ ∧ RightInverse Ψ' Ψ ∧
      ∀ q, ‖(Ψ q).1‖ ^ 2 = ringProfile (Ψ q).2 ↔ q ∈ sphere := by
  have hg : ContDiff ℝ ∞ fun u : ℝ => 1 - (u / 4) ^ 2 :=
    contDiff_const.sub ((contDiff_id.div_const 4).pow 2)
  have hneg : ∀ u ∉ Icc (-5 : ℝ) 5, ringProfile u < 0 ∧ 1 - (u / 4) ^ 2 < 0 := fun u hu => by
    have h1 : 5 < |u| := by
      rw [← not_le, abs_le]
      exact hu
    have h2 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    refine ⟨?_, by nlinarith⟩
    rw [ringProfile_of_ge (by linarith), sub_neg, ← div_eq_mul_inv, div_lt_one (by nlinarith)]
    nlinarith
  obtain ⟨Θ, hΘ, hΘf⟩ := exists_isSupportedFamily_revolution contDiff_ringProfile hg isOpen_univ
    (subset_univ _) zero_le_two (fun t _ => ⟨ringProfile_le t, by nlinarith [sq_nonneg (t / 4)]⟩)
    hneg ringProfile_sign
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hs : ∀ q, squeeze (1 / 4) 0 (squeeze 4 0 q) = q ∧ squeeze 4 0 (squeeze (1 / 4) 0 q) = q :=
    fun q => ⟨Prod.ext rfl (by simp [squeeze]), Prod.ext rfl (by simp [squeeze])⟩
  refine ⟨Θ' 1 ∘ squeeze 4 0, squeeze (1 / 4) 0 ∘ Θ 1, (hΘ'.contDiff 1).comp (contDiff_squeeze _ _),
    (contDiff_squeeze _ _).comp (hΘ.contDiff 1), fun q => ?_, fun q => ?_, fun q => ?_⟩
  · simp only [comp_apply, (hinv 1 _).2, (hs _).1]
  · simp only [comp_apply, (hs _).2, (hinv 1 _).1]
  · have h1 : Θ' 1 (squeeze 4 0 q) ∈ {q : ℂ × ℝ | ‖q.1‖ ^ 2 = ringProfile q.2} ↔
        squeeze 4 0 q ∈ {q : ℂ × ℝ | ‖q.1‖ ^ 2 = 1 - (q.2 / 4) ^ 2} := by
      rw [← hΘf, ← (hΘ.bijective 1).1.mem_set_image, (hinv 1 _).2]
    refine h1.trans ?_
    simp only [squeeze, mem_ofPred_eq, sphere]
    constructor <;> intro h <;> linarith

/-! ### The torus -/

variable {φ : ℂ → ℂ}

/-- The window around a half-plane at the angle `θ`, in a chart of the half-plane. -/
def ringWindow (φ : ℂ → ℂ) (θ : ℝ) (q : ℂ × ℝ) : ℂ × ℝ := polarWindow θ (φ q.1, q.2)

/-- In a chart of the half-plane the window around a half-plane is a window in the slab over the
annulus. -/
theorem isWindow_ringWindow (hφ : ContDiff ℝ ∞ φ) (hφi : Injective φ)
    (hφd : ∀ z, Bijective (fderiv ℝ φ z)) (θ : ℝ) :
    IsWindow (slab annulus) (ringWindow φ θ) := by
  have h : IsWindow univ (Prod.map φ (id : ℝ → ℝ)) := by
    refine ⟨hφ.prodMap contDiff_id, hφi.prodMap injective_id, fun q => ?_, subset_univ _⟩
    have h1 := ((hφ.differentiable (by simp) q.1).hasFDerivAt.prodMap q (hasFDerivAt_id q.2)).fderiv
    rw [h1]
    exact (hφd q.1).prodMap bijective_id
  have hw := isWindow_polarWindow θ
  exact h.comp hw.contDiff hw.injective hw.bijective_fderiv fun q _ =>
    hw.range_subset (mem_range_self q)

variable {C D : Curve annulus} {W V : DottedSurface C D} {k : Type*} [CommRing k]

/-- **A torus around the axis has the value `2`.**  The chart `φ` of the half-plane maps the unit
circle to the curve that goes around, and its image does not meet the rest of the surface. -/
theorem cls_eq_two_smul_of_torus (hφ : ContDiff ℝ ∞ φ) (hφi : Injective φ)
    (hφd : ∀ z, Bijective (fderiv ℝ φ z)) (hW : ∀ θ z, polar (θ, φ z) ∈ W.carrier ↔ ‖z‖ = 1)
    (hV : ∀ θ z, polar (θ, φ z) ∉ V.carrier)
    (hWV : ∀ q, (∀ θ z, polar (θ, φ z) ≠ q) → (q ∈ W.carrier ↔ q ∈ V.carrier))
    (hWd : W.dots = ∅) (hVd : V.dots = ∅) : cls k W = (2 : k) • cls k V := by
  have he := isWindow_ringWindow hφ hφi hφd
  have hneck : W.LooksLike (ringWindow φ 0) neck ∅ :=
    ⟨ext fun q => hW _ _, by rw [hWd, preimage_empty]⟩
  obtain ⟨Ψ, Ψ', hΨ, hΨ', h1, h2, hS⟩ := exists_ringBall
  have hopp : ∀ z {u : ℝ}, u ≠ 0 → ringWindow φ π (z, u) = ringWindow φ 0 (z, -u⁻¹) :=
    fun z u hu => by
      have := polarWindow_add_pi 0 (φ z) hu
      rwa [zero_add] at this
  have hzero : ∀ z, ringWindow φ π (z, 0) ∉ range (ringWindow φ 0) := by
    rintro z ⟨⟨x, v⟩, h⟩
    obtain ⟨-, n, hn⟩ := polar_eq_polar_iff.1 h
    rw [Real.arctan_zero, mul_zero, add_zero, zero_add] at hn
    have h3 := Real.arctan_lt_pi_div_two v
    have h4 := Real.neg_pi_div_two_lt_arctan v
    have h5 : (n : ℝ) < 0 := by nlinarith [Real.pi_pos]
    have h6 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos]
    have h7 : n < 0 := by exact_mod_cast h5
    have h8 : -1 < n := by exact_mod_cast h6
    omega
  -- a surface into which the neck is cut
  have key : ∀ (W' : DottedSurface C D) (s : ℝ), s ≠ 0 →
      W'.LooksLike (ringWindow φ 0) caps {(0, s)} → W.AgreeOff (ringWindow φ 0) W' →
        cls k W' = cls k V := by
    intro W' s hs hW' hoff
    have hout : ∀ q ∉ range (ringWindow φ 0), (q ∈ W'.carrier ↔ q ∈ W.carrier) ∧ q ∉ W'.dots := by
      intro q hq
      have h3 := Set.ext_iff.1 hoff.1 q
      have h4 := Set.ext_iff.1 hoff.2 q
      simp only [mem_sdiff, hq, not_false_eq_true, and_true, hWd, notMem_empty, false_iff] at h3 h4
      exact ⟨h3.symm, h4⟩
    have hin : ∀ q, ringWindow φ 0 q ∈ W'.carrier ↔ ‖q.1‖ ^ 2 = capProfile q.2 := fun q =>
      Set.ext_iff.1 hW'.1 q
    have hmem : ∀ q, ringWindow φ π q ∈ W'.carrier ↔ ‖q.1‖ ^ 2 = ringProfile q.2 := by
      rintro ⟨z, u⟩
      by_cases hu : u = 0
      · subst hu
        rw [(hout _ (hzero z)).1, ringProfile_of_le (by simp),
          pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
        exact hW _ _
      · rw [hopp z hu, hin, ringProfile, if_neg hu]
    have hrange : ∀ q ∉ range (ringWindow φ π ∘ Ψ), (q ∈ W'.carrier ↔ q ∈ V.carrier) := by
      intro q hq
      by_cases hq' : ∃ θ z, polar (θ, φ z) = q
      · obtain ⟨θ, z, rfl⟩ := hq'
        refine iff_of_false (fun h => ?_) (hV θ z)
        rcases exists_polarWindow 0 (polar_mem_slab (θ, φ z)) with ⟨x, hx⟩ | ⟨x, u, hx⟩
        · obtain ⟨rfl, -⟩ := polar_eq_polar_iff.1 hx
          rw [← hx] at h
          have h3 := (hin (z, 0)).1 h
          rw [capProfile_of_le (by norm_num)] at h3
          nlinarith [sq_nonneg ‖z‖]
        · obtain ⟨rfl, -⟩ := polar_eq_polar_iff.1 hx
          refine hq ⟨Ψ' (z, u), ?_⟩
          rw [comp_apply, h2, ← hx, zero_add]
          rfl
      · push Not at hq'
        rw [← hWV q hq']
        refine (hout q ?_).1
        rintro ⟨x, rfl⟩
        exact hq' _ _ rfl
    have hdots : W'.dots = {(ringWindow φ π ∘ Ψ) (Ψ' (0, -s⁻¹))} := by
      rw [comp_apply, h2, hopp 0 (neg_ne_zero.2 (inv_ne_zero hs)), inv_neg, inv_inv, neg_neg]
      ext q
      by_cases hq : q ∈ range (ringWindow φ 0)
      · obtain ⟨x, rfl⟩ := hq
        exact (Set.ext_iff.1 hW'.2 x).trans (he 0).injective.eq_iff.symm
      · exact iff_of_false (hout q hq).2 fun h => hq ⟨_, h.symm⟩
    have he' := (he π).comp_of_inverse hΨ hΨ' h1 h2
    refine cls_eq_of_dottedSphere he' (p := Ψ' (0, -s⁻¹)) ⟨ext fun q => (hmem _).trans (hS q), ?_⟩
      ⟨eq_empty_of_forall_notMem fun q => hV _ _, by rw [hVd, preimage_empty]⟩ ⟨?_, ?_⟩
    · rw [hdots, ← image_singleton, preimage_image_eq _ he'.injective]
    · ext q
      exact and_congr_left fun hq => hrange q hq
    · rw [hdots, hVd, empty_sdiff, sdiff_eq_empty, singleton_subset_iff]
      exact mem_range_self _
  obtain ⟨W₁, W₂, h₁, h₂, a₁, a₂, hsum⟩ := exists_neckCut (k := k) W (he 0) hneck capCentre_mem.1
    (by norm_num) capCentre_mem.2 (by norm_num)
  rw [hsum, key W₁ _ (by norm_num) h₁ a₁, key W₂ _ (by norm_num) h₂ a₂, two_smul]

end FurtherNotions.AnnularCobordism

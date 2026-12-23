/-
Bands which cross a tube at constant speed.
-/
import Canon.Lemmas.Analysis.ArcInverse
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.Defs
import Canon.Lemmas.Skein.AffineWindow

/-!
# The speed of a band across a tube

A framed link which forms a core crossing runs through the tube in one strip.  The band can be
reparametrised so that it runs through the strip at constant speed.

## Main results

* `FurtherProofs.SkeinFloer.exists_contDiff_inverse`: the inverse of a regular function on an
  interval.
* `FurtherProofs.SkeinFloer.RunsAlongDent.exists_affine`: bands of constant speed in the tube.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

/-- A smooth function with positive derivative along an interval has a smooth inverse with positive
derivative there. -/
private theorem exists_contDiff_inverse_of_pos {Y : ℝ → ℝ} {J : Set ℝ} {σ₁ σ₂ : ℝ} (hJ : IsOpen J)
    (h12 : σ₁ < σ₂) (hJσ : Icc σ₁ σ₂ ⊆ J) (hY : ContDiffOn ℝ ∞ Y J)
    (hY' : ∀ τ ∈ Icc σ₁ σ₂, 0 < deriv Y τ) :
    ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ (∀ τ ∈ Icc σ₁ σ₂, S (Y τ) = τ) ∧
      ∀ τ ∈ Icc σ₁ σ₂, 0 < deriv S (Y τ) := by
  -- the derivative stays positive beyond the ends of the interval
  have hO : IsOpen (J ∩ deriv Y ⁻¹' Ioi 0) :=
    (hY.continuousOn_deriv_of_isOpen hJ (by simp)).isOpen_inter_preimage hJ isOpen_Ioi
  obtain ⟨p, hp, hpO⟩ := exists_Ioc_subset_of_mem_nhds
    (hO.mem_nhds ⟨hJσ ⟨le_rfl, h12.le⟩, hY' _ ⟨le_rfl, h12.le⟩⟩) ⟨σ₁ - 1, by linarith⟩
  obtain ⟨q, hq, hqO⟩ := exists_Ico_subset_of_mem_nhds
    (hO.mem_nhds ⟨hJσ ⟨h12.le, le_rfl⟩, hY' _ ⟨h12.le, le_rfl⟩⟩) ⟨σ₂ + 1, by linarith⟩
  have hpq : Ioo p q ⊆ J ∩ deriv Y ⁻¹' Ioi 0 := by
    intro τ hτ
    rcases le_or_gt τ σ₁ with h1 | h1
    · exact hpO ⟨hτ.1, h1⟩
    rcases lt_or_ge τ σ₂ with h2 | h2
    · exact ⟨hJσ ⟨h1.le, h2.le⟩, hY' _ ⟨h1.le, h2.le⟩⟩
    · exact hqO ⟨h2, hτ.2⟩
  obtain ⟨h, hh, hh', hhY⟩ := Real.exists_increasing_extend (hY.mono fun τ hτ => (hpq hτ).1)
    (fun τ hτ => (hpq hτ).2) hp h12.le hq
  have hmono : StrictMono h := strictMono_of_deriv_pos hh'
  have hL : 0 < σ₂ - σ₁ := sub_pos.2 h12
  have haff : ∀ x, HasDerivAt (fun x : ℝ => σ₁ + (σ₂ - σ₁) * x) (σ₂ - σ₁) x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul (σ₂ - σ₁)).const_add σ₁
  obtain ⟨s, hs, hsinv⟩ := ArcInverse.exists_contDiff_leftInverse
    (c := fun x => h (σ₁ + (σ₂ - σ₁) * x)) (hh.comp (by fun_prop))
    (fun x _ y _ hxy => mul_left_cancel₀ hL.ne' (add_left_cancel (hmono.injective hxy)))
    fun x _ => ((hh.differentiable (by simp) _).hasDerivAt.comp x (haff x)).deriv.trans_ne
      (mul_ne_zero (hh' _).ne' hL.ne')
  have hinv : ∀ τ ∈ Icc σ₁ σ₂, σ₁ + (σ₂ - σ₁) * s (h τ) = τ := fun τ hτ => by
    have h1 : σ₁ + (σ₂ - σ₁) * ((τ - σ₁) / (σ₂ - σ₁)) = τ := by
      field_simp
      ring
    have h2 := hsinv ((τ - σ₁) / (σ₂ - σ₁)) ⟨div_nonneg (sub_nonneg.2 hτ.1) hL.le,
      (div_le_one hL).2 (by linarith [hτ.2])⟩
    simp only [h1] at h2
    rw [h2, h1]
  refine ⟨fun y => σ₁ + (σ₂ - σ₁) * s y, by fun_prop, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · rw [← hhY τ hτ]
    exact hinv τ hτ
  · rw [← hhY τ hτ]
    have hS : ContDiff ℝ ∞ fun y => σ₁ + (σ₂ - σ₁) * s y := by fun_prop
    have h1 := ((hS.differentiable (by simp) (h τ)).hasDerivAt.comp τ
      (hh.differentiable (by simp) τ).hasDerivAt).hasDerivWithinAt (s := Icc σ₁ σ₂)
    have h2 : HasDerivWithinAt (fun τ => σ₁ + (σ₂ - σ₁) * s (h τ)) 1 (Icc σ₁ σ₂) τ :=
      (hasDerivWithinAt_id τ _).congr hinv (hinv τ hτ)
    have h3 := (uniqueDiffOn_Icc h12 τ hτ).eq_deriv _ h1 h2
    exact (pos_iff_pos_of_mul_pos (by rw [h3]; exact one_pos)).2 (hh' τ)

/-- A smooth function on an interval whose derivative does not vanish has a smooth inverse whose
derivative has one sign. -/
theorem exists_contDiff_inverse {Y : ℝ → ℝ} {J : Set ℝ} {σ₁ σ₂ : ℝ} (hJ : IsOpen J)
    (h12 : σ₁ < σ₂) (hJσ : Icc σ₁ σ₂ ⊆ J) (hY : ContDiffOn ℝ ∞ Y J)
    (hY' : ∀ τ ∈ Icc σ₁ σ₂, deriv Y τ ≠ 0) :
    ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ (∀ τ ∈ Icc σ₁ σ₂, S (Y τ) = τ) ∧
      ((∀ y ∈ Y '' Icc σ₁ σ₂, 0 < deriv S y) ∨ ∀ y ∈ Y '' Icc σ₁ σ₂, deriv S y < 0) := by
  have hd : ∀ τ ∈ Icc σ₁ σ₂, HasDerivAt Y (deriv Y τ) τ := fun τ hτ =>
    ((hY.contDiffAt (hJ.mem_nhds (hJσ hτ))).differentiableAt (by simp)).hasDerivAt
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc σ₁ σ₂)
    (fun τ hτ => (hd τ hτ).hasDerivWithinAt) hY' with h | h
  · obtain ⟨S, hS, hSY, hS'⟩ := exists_contDiff_inverse_of_pos hJ h12 hJσ hY.neg (fun τ hτ => by
      rw [deriv.fun_neg]
      exact neg_pos.2 (h τ hτ))
    refine ⟨fun y => S (-y), hS.comp contDiff_neg, hSY, Or.inr ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    rw [deriv_comp_neg]
    exact neg_neg_of_pos (hS' τ hτ)
  · obtain ⟨S, hS, hSY, hS'⟩ := exists_contDiff_inverse_of_pos hJ h12 hJσ hY h
    exact ⟨S, hS, hSY, Or.inl (forall_mem_image.2 hS')⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {π : EuclideanSpace ℝ (Fin 3) → M}

/-- **Bands of constant speed in the tube.**  The bands of a framed link which runs through a tube
in one strip can be chosen so that one of them runs through the strip at constant speed. -/
theorem RunsAlongDent.exists_affine {t w e a : ℝ} {S : Set M} (h : RunsAlongDent I π t w e a S)
    (he : 0 < e) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (i : Fin n) (τ κ : ℝ), IsBandFamily I b ∧ bandSet b = S ∧
      κ ≠ 0 ∧ ∀ y ∈ Icc (-(3 * e)) (3 * e), ∀ s ∈ Icc (-1 : ℝ) 1,
        b i (τ + κ * y, s) = π !₂[t + w * s, a * hill (y / e), y] := by
  obtain ⟨n, b, i, Y, J, σ₁, σ₂, hb, hbS, h12, h21, hJ, hJσ, hY, hY', hYI, hwin⟩ := h
  obtain ⟨S', hS, hSY, hS'⟩ := exists_contDiff_inverse hJ h12 hJσ hY hY'
  rw [hYI] at hS'
  have he' : -(3 * e) < 3 * e := by linarith
  have hmem : ∀ y ∈ Icc (-(3 * e)) (3 * e), S' y ∈ Icc σ₁ σ₂ ∧ Y (S' y) = y := fun y hy => by
    rw [← hYI] at hy
    obtain ⟨τ, hτ, rfl⟩ := hy
    rw [hSY τ hτ]
    exact ⟨hτ, rfl⟩
  have h0 := hmem _ ⟨le_rfl, he'.le⟩
  have h1 := hmem _ ⟨he'.le, le_rfl⟩
  obtain ⟨b', hb', hset, -, hwin', -⟩ := hb.exists_affine_window i he' hS hS'
    (by rw [abs_lt]; constructor <;> linarith [h0.1.1, h0.1.2, h1.1.1, h1.1.2]) one_pos
  have hne : S' (3 * e) - S' (-(3 * e)) ≠ 0 := fun hc => by
    have h2 : S' (3 * e) = S' (-(3 * e)) := sub_eq_zero.1 hc
    have h3 := h1.2
    rw [h2, h0.2] at h3
    linarith
  have he2 : 3 * e - -(3 * e) ≠ 0 := by linarith
  refine ⟨n, b', i, S' (-(3 * e)) + (S' (3 * e) - S' (-(3 * e))) / (3 * e - -(3 * e)) * (3 * e),
    (S' (3 * e) - S' (-(3 * e))) / (3 * e - -(3 * e)), hb', hset.trans hbS, div_ne_zero hne he2,
    fun y hy s hs => ?_⟩
  have h4 := hwin' y hy s
  rw [hwin _ (hmem y hy).1 s hs, (hmem y hy).2] at h4
  rw [← h4]
  congr 2
  ring

end FurtherProofs.SkeinFloer

import Canon.Lemmas.FurtherNotions.WeilPetersson.GardinerShell
import Canon.Lemmas.FurtherNotions.WeilPetersson.Transport
import Canon.Lemmas.FurtherNotions.WeilPetersson.Unfolding

/-!
# Gardiner's formula for the lengths of closed geodesics

An infinitesimal deformation `D` of a hyperbolic surface with the Beltrami differential `μ` changes
the length of a closed geodesic at the rate `2 / π` times the real part of `∫ μ Θ dx dy`, where `Θ`
is the series of the closed geodesic.  The integral over the surface is unfolded to an integral over
a half-shell around the axis.

## Main results

* `FurtherNotions.WeilPetersson.exists_quadratic_of_axis`: a deformation along the axis of a deck
  transformation.
* `FurtherNotions.WeilPetersson.re_setIntegral_beltrami_mul`: Gardiner's formula, for a deformation that
  is nearly real near the real line.

## See more

* F. P. Gardiner, *Schiffer's interior variation and quasiconformal mapping*, Duke Math. J. 42
  (1975).
* S. Wolpert, *The Fenchel–Nielsen deformation*, Ann. of Math. 115 (1982).
-/

open MeasureTheory UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace FurtherNotions.WeilPetersson

open Teichmuller Teichmuller.Penner

variable {D : ℍ → ℂ}

/-- The quadratic differential of an axis in another coordinate. -/
theorem one_div_killing_slash (h : SL(2, ℝ)) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (fun z : ℍ => 1 / killing (h * A * (h⁻¹ : SL(2, ℝ))) z ^ 2) ∣[(4 : ℤ)] (h : GL (Fin 2) ℝ) =
      fun z : ℍ => 1 / killing A z ^ 2 := by
  funext z
  have hd := denom_ne_zero (h : GL (Fin 2) ℝ) z
  rw [slash_coe_apply, killing_conj]
  by_cases hk : killing A z = 0
  · simp [hk]
  · field_simp

/-- An infinitesimal deformation has the same Beltrami differential in the coordinate of a deck
transformation. -/
theorem beltrami_slash_eq (hD : ContDiffOn ℝ 1 (D ∘ ofComplex) {z | 0 < z.im}) {γ : SL(2, ℝ)}
    {a b c : ℝ} (h : ∀ z : ℍ, (D ∣[(-2 : ℤ)] (γ : GL (Fin 2) ℝ)) z - D z =
      a * (z : ℂ) ^ 2 + b * z + c) (z : ℍ) :
    beltrami (D ∣[(-2 : ℤ)] (γ : GL (Fin 2) ℝ)) z = beltrami D z := by
  have hd (f : ℍ → ℂ) (hf : ContDiffOn ℝ 1 (f ∘ ofComplex) {z | 0 < z.im}) :
      DifferentiableAt ℝ (f ∘ ofComplex) z :=
    (hf.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).differentiableAt one_ne_zero
  rw [← sub_eq_zero, ← beltrami_sub (hd _ (contDiffOn_slash γ hD)) (hd _ hD), funext h,
    beltrami_eq_zero (differentiableAt_quadratic a b c z)]

/-- Matrices with the same action give the same coordinate. -/
theorem slash_eq_of_forall_smul {γ δ : SL(2, ℝ)} (h : ∀ z : ℍ, γ • z = δ • z) :
    D ∣[(-2 : ℤ)] (γ : GL (Fin 2) ℝ) = D ∣[(-2 : ℤ)] (δ : GL (Fin 2) ℝ) := by
  obtain rfl | rfl := eq_or_eq_neg_of_forall_smul h
  · rfl
  funext z
  have e : denom (-δ : SL(2, ℝ)) z = -denom δ z := by
    change ((-δ.1 1 0 : ℝ) : ℂ) * z + ((-δ.1 1 1 : ℝ) : ℂ) =
      -(((δ.1 1 0 : ℝ) : ℂ) * z + ((δ.1 1 1 : ℝ) : ℂ))
    push_cast
    ring
  simp only [slash_coe_apply, neg_smul_eq, e, neg_neg, zpow_ofNat, neg_sq]

/-- A deck transformation stretches an infinitesimal deformation along its axis, up to an
infinitesimal isometry. -/
theorem exists_quadratic_of_axis {γ m : SL(2, ℝ)} {L : ℝ}
    (hm : ∀ w : ℍ, γ • m • w = m • dil (L / 2) • w) (hγ : ∃ a b c : ℝ, ∀ z : ℍ,
      (D ∣[(-2 : ℤ)] (γ : GL (Fin 2) ℝ)) z - D z = a * (z : ℂ) ^ 2 + b * z + c) :
    ∃ a c : ℝ, ∀ z : ℍ, (D ∣[(-2 : ℤ)] (m : GL (Fin 2) ℝ))
      ((⟨Real.exp L, Real.exp_pos L⟩ : {r : ℝ // 0 < r}) • z) / Real.exp L -
        (D ∣[(-2 : ℤ)] (m : GL (Fin 2) ℝ)) z = a * (z : ℂ) ^ 2 +
          (alongGeodesic D m ⟨Real.exp L, Real.exp_pos L⟩ -
            alongGeodesic D m ⟨1, one_pos⟩ : ℝ) * z + c := by
  obtain ⟨a, b, c, h⟩ := hγ
  obtain ⟨a', b', c', h'⟩ := exists_slash_quadratic m a b c
  have e1 : (D ∣[(-2 : ℤ)] (m : GL (Fin 2) ℝ)) ∣[(-2 : ℤ)] (dil (L / 2) : GL (Fin 2) ℝ) =
      (D ∣[(-2 : ℤ)] (γ : GL (Fin 2) ℝ)) ∣[(-2 : ℤ)] (m : GL (Fin 2) ℝ) := by
    rw [← SlashAction.slash_mul, ← SlashAction.slash_mul, ← map_mul, ← map_mul]
    exact slash_eq_of_forall_smul fun z => by rw [mul_smul, mul_smul, hm]
  have e2 (W : ℍ → ℂ) (z : ℍ) : (W ∣[(-2 : ℤ)] (dil (L / 2) : GL (Fin 2) ℝ)) z =
      W ((⟨Real.exp L, Real.exp_pos L⟩ : {r : ℝ // 0 < r}) • z) / Real.exp L := by
    have e3 : denom (dil (L / 2)) z = (Real.exp (-(L / 2)) : ℝ) := by
      change (((dil (L / 2)).1 1 0 : ℝ) : ℂ) * _ + (((dil (L / 2)).1 1 1 : ℝ) : ℂ) = _
      simp [dil_apply]
    have e4 : dil (L / 2) • z = (⟨Real.exp L, Real.exp_pos L⟩ : {r : ℝ // 0 < r}) • z := by
      apply UpperHalfPlane.ext
      rw [dil_smul_coe, mul_div_cancel₀ _ two_ne_zero]
      simp
    have e5 : ((Real.exp (-(L / 2)) : ℝ) : ℂ) ^ 2 = ((Real.exp L : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 2
      push_cast
      ring
    rw [slash_coe_apply, e4, e3, neg_neg, zpow_ofNat, e5, div_eq_mul_inv]
  have key (z : ℍ) : (D ∣[(-2 : ℤ)] (m : GL (Fin 2) ℝ))
      ((⟨Real.exp L, Real.exp_pos L⟩ : {r : ℝ // 0 < r}) • z) / Real.exp L -
        (D ∣[(-2 : ℤ)] (m : GL (Fin 2) ℝ)) z = a' * (z : ℂ) ^ 2 + b' * z + c' := by
    rw [← e2, e1, ← h', ← funext h]
    simp only [slash_coe_apply]
    ring
  have hb : alongGeodesic D m ⟨Real.exp L, Real.exp_pos L⟩ - alongGeodesic D m ⟨1, one_pos⟩ =
      b' := by
    have e := congrArg Complex.im (key I)
    have h1 : (⟨1, one_pos⟩ : {r : ℝ // 0 < r}) • I = I := one_smul _ _
    rw [Complex.sub_im, Complex.div_ofReal_im] at e
    rw [alongGeodesic, alongGeodesic, h1, div_one, e]
    simp [sq]
  exact ⟨a', c', fun z => by rw [key, hb]⟩

/-- **Gardiner's formula**: the rate with which an infinitesimal deformation changes the length of
the closed geodesic with the axis `m`, as the value of the series of this geodesic on its Beltrami
differential. -/
theorem re_setIntegral_beltrami_mul {S : Type*} [TopologicalSpace S] {p : ℍ → S}
    (hp : IsFiniteAreaUniformization p) {G : Type*} [Group G] {N : G → SL(2, ℝ)}
    (h : IsMatrixSystem N (deckGroup p)) {g : G} {Θ : ℍ → ℂ}
    (hΘ : ∀ z : ℍ, HasSum (fun k => 1 / killing (translate N g k) z ^ 2) (Θ z))
    (hD : ContDiffOn ℝ 1 (D ∘ ofComplex) {z | 0 < z.im}) {C : ℝ}
    (hC : ∀ z : ℍ, ‖beltrami D z‖ ≤ C ∧ ‖D z‖ ≤ C * (1 + ‖(z : ℂ)‖ ^ 2))
    (hinv : ∀ γ ∈ deckGroup p, ∃ a b c : ℝ, ∀ z : ℍ,
      (D ∣[(-2 : ℤ)] (γ : GL (Fin 2) ℝ)) z - D z = a * (z : ℂ) ^ 2 + b * z + c)
    {m : SL(2, ℝ)} {L : ℝ} (hL : 0 < L) (hm : ∀ w : ℍ, N g • m • w = m • dil (L / 2) • w)
    (hre : ∀ ε > 0, ∃ δ > 0, ∀ z : ℍ, ‖(z : ℂ)‖ ≤ Real.exp L → z.im < δ →
      |((D ∣[(-2 : ℤ)] (m : GL (Fin 2) ℝ)) z).im| < ε) :
    (∫ z in sheet p, beltrami D z * Θ z * z.im ^ 2).re = Real.pi / 2 *
      (alongGeodesic D m ⟨Real.exp L, Real.exp_pos L⟩ - alongGeodesic D m ⟨1, one_pos⟩) := by
  obtain ⟨Δ, hΔ⟩ := hp.1
  have hd (f : ℍ → ℂ) (hf : ContDiffOn ℝ 1 (f ∘ ofComplex) {z | 0 < z.im}) (z : ℍ) :
      DifferentiableAt ℝ (f ∘ ofComplex) z :=
    (hf.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).differentiableAt one_ne_zero
  have hWd := contDiffOn_slash m hD
  have hA := axisMat_eq_of_smul hL hm
  -- the field in the coordinate of the axis
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ z : ℍ, ‖beltrami (D ∣[(-2 : ℤ)] (m : GL (Fin 2) ℝ)) z‖ ≤ K ∧
      ‖(D ∣[(-2 : ℤ)] (m : GL (Fin 2) ℝ)) z‖ ≤ K * (1 + ‖(z : ℂ)‖ ^ 2) := by
    obtain ⟨K, hK⟩ := exists_norm_slash_le (fun z => (hC z).2) m
    refine ⟨max C K, fun z => ⟨?_, (hK z).trans ?_⟩⟩
    · have h0 := pow_pos (norm_pos_iff.2 (denom_ne_zero (m : GL (Fin 2) ℝ) z)) 2
      have h1 := congrArg norm (beltrami_slash m (z := z) (hd D hD _))
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, mul_comm] at h1
      rw [mul_left_cancel₀ h0.ne' h1]
      exact (hC _).1.trans (le_max_left _ _)
    · gcongr
      exact le_max_right _ _
  set F : ℍ → ℂ := fun z => beltrami D z * (1 / killing (axisMat (N g)) z ^ 2) * z.im ^ 2 with hF
  have hFm (w : ℍ) : F (m • w) = beltrami (D ∣[(-2 : ℤ)] (m : GL (Fin 2) ℝ)) w *
      (1 / (w : ℂ) ^ 2) * w.im ^ 2 := by
    have e := beltrami_mul_smul m (fun z : ℍ => 1 / killing (axisMat (N g)) z ^ 2) (hd D hD (m • w))
    rw [hA, one_div_killing_slash] at e
    simp only [killing_dilation] at e
    rw [← e, hF, hA]
  have hFinv (n : ℤ) (z : ℍ) : F (N (g ^ n) • z) = F z := by
    obtain ⟨a, b, c, hq⟩ := hinv _ (h.mem (g ^ n))
    have e := beltrami_mul_smul (N (g ^ n)) (fun z : ℍ => 1 / killing (axisMat (N g)) z ^ 2)
      (hd D hD (N (g ^ n) • z))
    have e' := one_div_killing_slash (N (g ^ n)) (axisMat (N g))
    rw [h.conj_axisMat ((Commute.refl g).zpow_left n).eq] at e'
    rwa [e', beltrami_slash_eq hD hq] at e
  -- the integral over the surface is an integral over a half-shell
  set T : Set ℍ := (fun z : ℍ => ‖((m⁻¹ • z : ℍ) : ℂ)‖) ⁻¹' Set.Ico 1 (Real.exp L) with hT
  have hTm : MeasurableSet T :=
    measurableSet_Ico.preimage (continuous_coe.comp (continuous_const_smul m⁻¹)).norm.measurable
  have hTu (z : ℍ) : ∃! n : ℤ, N g ^ n • z ∈ T := by
    have e := existsUnique_zpow_smul_mem (half_pos hL) hm z
    rwa [mul_div_cancel₀ _ two_ne_zero] at e
  have hpre : (fun w : ℍ => m • w) ⁻¹' T = (fun w : ℍ => ‖(w : ℂ)‖) ⁻¹' Set.Ico 1 (Real.exp L) := by
    ext w
    simp [hT]
  have hmp := measurePreserving_smul m (volume : Measure ℍ)
  have hemb := measurableEmbedding_const_smul (α := ℍ) m
  have hint : IntegrableOn F T := by
    rw [← hmp.integrableOn_comp_preimage hemb, hpre]
    exact (integrableOn_shell_beltrami hWd (fun z => (hK z).1) _).congr_fun
      (fun w _ => (hFm w).symm) (measurableSet_Ico.preimage continuous_coe.norm.measurable)
  have e0 : ∫ z in sheet p, beltrami D z * Θ z * z.im ^ 2 = ∫ z in T, F z := by
    rw [setIntegral_eq_setIntegral_sheet_tsum hp h hTm hTu hFinv hint]
    refine setIntegral_congr_fun (sheet_spec hΔ).1 fun z _ => ?_
    have e := ((hΘ z).mul_left (beltrami D z)).mul_right ((z.im : ℂ) ^ 2)
    rw [← e.tsum_eq]
    refine tsum_congr fun k => ?_
    obtain ⟨a, b, c, hq⟩ := hinv _ (h.mem k.out)
    have e1 := beltrami_mul_smul (N k.out) (fun z : ℍ => 1 / killing (translate N g k) z ^ 2)
      (hd D hD (N k.out • (N k.out)⁻¹ • z))
    rw [translate, one_div_killing_slash, beltrami_slash_eq hD hq, smul_inv_smul] at e1
    exact e1
  obtain ⟨a, c, hq⟩ := exists_quadratic_of_axis hm (hinv _ (h.mem g))
  rw [e0, ← hmp.setIntegral_preimage_emb hemb, hpre]
  simp only [hFm]
  exact re_setIntegral_shell_beltrami hWd hK hL hq hre

end FurtherNotions.WeilPetersson

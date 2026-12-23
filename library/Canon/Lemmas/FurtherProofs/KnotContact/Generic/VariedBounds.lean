/-
Bounds for the coefficients of the varied equation at all points.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Coefficients
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.UniformVariation

/-!
# Bounds for the varied equation

The coefficients of the varied equation commute with the scalings of the covectors, so they have
bounds at all points, as functions of the complex structure of the domain and of the section.  If a
section of small values solves the equation for a structure near that of the given map, then the
linearised equation of the given map is small on it, relative to the section.

## Main results

* `KnotContact.variedTerms_scaleTerms`: the coefficients and the scalings of the covectors.
* `KnotContact.IsRetraction.exists_variedTerms_bounds`: the bounds.
* `KnotContact.IsVariedFamily.exists_norm_linearised_le`: the linearised equation of a section.
-/

open Set Metric Topology Filter
open scoped ContDiff
open FloerAnalysis (HasUniformDerivBounds)

noncomputable section

namespace KnotContact

open Compactness (Target IsFamily IsLagrangianCone punctured)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {J' J W : Phase → Phase →L[ℝ] Phase}
  {μ : ℕ → Phase → Phase →L[ℝ] Phase} {T : Target} {x X Y : Phase} {τ : ℂ} {v : Vec}

/-- The coefficients are those of the scaled structures at the scaled arguments. -/
theorem variedTerms_scaleTerms (hN : IsRetraction L N) (hT : ContDiffOn ℝ ∞ T.acs {x | x.2 ≠ 0})
    (hJ : IsCylindrical J) {c : ℝ} (hc : 0 < c) {a : (Phase × Phase × Phase) × ℂ × Vec}
    (ha : a.1.1.2 ≠ 0) (hv : (a.1.1 + complexFrame (T.scale c).acs a.1.1 a.2.2).2 ≠ 0)
    (hy : (nearby N (T.scale c).acs a.1.1 a.2.2).2 ≠ 0) :
    variedTerms N T.acs J W (scaleTerms c a) = variedTerms N (T.scale c).acs J (rescale c W) a := by
  obtain ⟨e, he, he'⟩ := exists_equiv_scaleFibre hc.ne'
  have hD := fderiv_nearby_scaleFibre he hN hc ha hv
  have hE := fderiv_nearby_scaleFibre_apply he hN hT hc ha hv
  have hn := nearby_scaleFibre hN hc ha hv
  have hW (p : Phase) : W (scaleFibre c (nearby N (T.scale c).acs a.1.1 a.2.2)) (e p) =
      e (rescale c W (nearby N (T.scale c).acs a.1.1 a.2.2) p) := by
    rw [he p]
    refine (e.apply_symm_apply _).symm.trans (congrArg e (he' _))
  have hJ' (p : Phase) : J (scaleFibre c (nearby N (T.scale c).acs a.1.1 a.2.2)) (e p) =
      e (J (nearby N (T.scale c).acs a.1.1 a.2.2) p) := by
    rw [he, he]
    exact hJ.apply_scale _ c hy hc p
  simp only [variedTerms, scaleTerms, hD, hn, hE, ContinuousLinearMap.inverse_equiv_comp]
  refine Prod.ext (ContinuousLinearMap.ext fun ζ => ?_) (Prod.ext
    (ContinuousLinearMap.ext fun ζ => ?_) ?_) <;>
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.id_apply, hW, hJ', ← map_sub, ← map_add, ← map_smul,
    e.symm_apply_apply]

/-- **Bounds for the coefficients** as functions of the complex structure of the domain and of the
value of the section, at all points. -/
theorem IsRetraction.exists_variedTerms_bounds (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N)
    (hJ : IsCylindrical J) (R : ℝ) :
    ∃ ρ > 0, ∀ {ι : Type*} (W : ι → Phase → Phase →L[ℝ] Phase),
      HasUniformDerivBounds ⊤ (fun a : ι × Ioi (0 : ℝ) => rescale a.2 (W a.1))
        {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ∀ T ∈ 𝒯, ∀ x : Phase × Phase × Phase,
        (∀ b ∈ ball (0 : ℂ) R ×ˢ ball (0 : Vec) ρ, (x, b) ∈ pointDomain R ρ) →
        ∀ b ∈ ball (0 : ℂ) R ×ˢ ball (0 : Vec) ρ,
          DifferentiableAt ℝ (fun b => variedTerms N T.acs J (W i) (x, b)) b ∧
          ‖variedTerms N T.acs J (W i) (x, b)‖ ≤ M ∧
          ‖fderiv ℝ (fun b => variedTerms N T.acs J (W i) (x, b)) b‖ ≤ M ∧
          ∀ b' ∈ ball (0 : ℂ) R ×ˢ ball (0 : Vec) ρ,
            ‖variedTerms N T.acs J (W i) (x, b') - variedTerms N T.acs J (W i) (x, b)‖ ≤
              M * ‖b' - b‖ ∧
            ‖fderiv ℝ (fun b => variedTerms N T.acs J (W i) (x, b)) b' -
              fderiv ℝ (fun b => variedTerms N T.acs J (W i) (x, b)) b‖ ≤ M * ‖b' - b‖ := by
  obtain ⟨ρ₁, hρ₁, h1⟩ := hN.exists_hasUniformDerivBounds_variedTerms h𝒯 hJ.contDiffOn R
  obtain ⟨ρ₂, hρ₂, M', h2⟩ := hN.exists_domain h𝒯 R
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun {ι} W hW => ?_⟩
  set t := ball (0 : ℂ) R ×ˢ ball (0 : Vec) (min ρ₁ ρ₂) with ht
  have hto : IsOpen t := isOpen_ball.prod isOpen_ball
  obtain ⟨M, hM, hb⟩ := (h1 (fun i : 𝒯 × ι × Ioi (0 : ℝ) => i.1) (fun i => rescale i.2.2 (W i.2.1))
    (hW.comp_index Prod.snd)).exists_slice_bounds (isOpen_variedDomain R ρ₁) hto
      ((convex_ball _ _).prod (convex_ball _ _))
  refine ⟨M, hM, fun i T hT x hxt b hbt => ?_⟩
  have hc : 0 < ‖x.1.2‖ := norm_pos_iff.2 (hxt b hbt).1
  set c := ‖x.1.2‖
  have h1c : ‖(scaleFibre c⁻¹ x.1).2‖ = 1 := by
    rw [scaleFibre, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc.ne']
  have hm : ∀ b ∈ t, ((scaleTerms c⁻¹ (x, 0)).1, b) ∈ variedDomain R ρ₁ := fun b hb => by
    obtain ⟨-, h3, h4, h5, h6, -⟩ := hxt b hb
    exact ⟨⟨⟨by rw [scaleTerms, h1c]; norm_num, by rw [scaleTerms, h1c]; norm_num, h3⟩,
      mem_ball_zero_iff.2 h4, mem_ball_zero_iff.2 h5⟩, hb.1,
        ball_subset_ball (min_le_left _ _) hb.2⟩
  have heq : ∀ b ∈ t, variedTerms N T.acs J (W i) (x, b) =
      variedTerms N (T.scale c).acs J (rescale c (W i)) ((scaleTerms c⁻¹ (x, 0)).1, b) :=
    fun b hb => by
      have h3 : (scaleTerms c⁻¹ (x, 0)).1.1 ∈ shell (1 / 3) 3 R :=
        ⟨by rw [scaleTerms, h1c]; norm_num, by rw [scaleTerms, h1c]; norm_num, (hxt b hb).2.1⟩
      obtain ⟨h4, h5, -⟩ := h2 _ (h𝒯.scale_mem T hT c hc) _ h3 b.2
        (ball_subset_ball (min_le_right _ _) hb.2)
      have h6 := mem_shell_of_relDist_le h3 h5
      have h7 := scaleTerms_inv hc.ne' (x, b)
      conv_lhs => rw [← h7]
      exact variedTerms_scaleTerms hN (h𝒯.contDiffOn_acs T hT) hJ hc
        (norm_pos_iff.1 (lt_trans (by norm_num) h3.1))
        (norm_pos_iff.1 (lt_trans (by norm_num) h4.1))
        (norm_pos_iff.1 (lt_trans (by norm_num) h6.1))
  have hev : ∀ b ∈ t, (fun b => variedTerms N T.acs J (W i) (x, b)) =ᶠ[𝓝 b] fun b =>
      variedTerms N (T.scale c).acs J (rescale c (W i)) ((scaleTerms c⁻¹ (x, 0)).1, b) :=
    fun b hb => eventually_of_mem (hto.mem_nhds hb) heq
  obtain ⟨h3, h4, h5, h6⟩ := hb (⟨_, h𝒯.scale_mem T hT c hc⟩, i, ⟨c, hc⟩) _ hm b hbt
  refine ⟨h3.congr_of_eventuallyEq (hev b hbt), ?_, ?_, fun b' hb' => ?_⟩
  · rw [heq b hbt]
    exact h4
  · rw [(hev b hbt).fderiv_eq]
    exact h5
  · rw [heq b hbt, heq b' hb', (hev b hbt).fderiv_eq, (hev b' hb').fderiv_eq]
    exact h6 b' hb'

/-- Increments of a function between two ones with bounds for two derivatives. -/
theorem norm_increment_le {A V G : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Bool → A × V → G} {B : Set (A × V)} {M : ℝ}
    (h : ∀ i, ∀ b ∈ B, DifferentiableAt ℝ (f i) b ∧ ‖f i b‖ ≤ M ∧ ‖fderiv ℝ (f i) b‖ ≤ M ∧
      ∀ b' ∈ B, ‖f i b' - f i b‖ ≤ M * ‖b' - b‖ ∧
        ‖fderiv ℝ (f i) b' - fderiv ℝ (f i) b‖ ≤ M * ‖b' - b‖) {g : A × V → G} {r : ℝ}
    (hr : 0 ≤ r) (hg : ∀ b ∈ B, g b = f false b + r • (f true b - f false b)) (hB : IsOpen B)
    {a a₀ : A} {v : V} (hv : ∀ w ∈ segment ℝ 0 v, (a, w) ∈ B) (h0 : (a₀, 0) ∈ B) :
    ‖g (a, v) - f false (a₀, 0)‖ ≤ M * (2 * r + ‖a - a₀‖ + ‖v‖) ∧
      ‖g (a, v) - g (a, 0) - fderiv ℝ (f false) (a₀, 0) (0, v)‖ ≤
        M * (2 * r + ‖a - a₀‖ + ‖v‖) * ‖v‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h false _ h0).2.1
  have hn (w : V) : ‖((a, w) : A × V) - (a₀, 0)‖ ≤ ‖a - a₀‖ + ‖w‖ := by
    rw [Prod.mk_sub_mk, sub_zero]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  constructor
  · have hb := hv v (right_mem_segment ℝ 0 v)
    have h1 := ((h false _ h0).2.2.2 _ hb).1
    have h2 : ‖r • (f true (a, v) - f false (a, v))‖ ≤ r * (M + M) := by
      rw [norm_smul, Real.norm_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (h true _ hb).2.1 (h false _ hb).2.1)) hr
    rw [hg _ hb, add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    nlinarith [hn v]
  · have hd : ∀ w ∈ segment ℝ 0 v, HasFDerivWithinAt (fun w => g (a, w))
        ((fderiv ℝ (f false) (a, w) +
          r • (fderiv ℝ (f true) (a, w) - fderiv ℝ (f false) (a, w))).comp
            (ContinuousLinearMap.inr ℝ A V)) (segment ℝ 0 v) w := fun w hw => by
      have h1 := (h false _ (hv w hw)).1.hasFDerivAt
      have h2 := (h true _ (hv w hw)).1.hasFDerivAt
      have h3 := (h1.add ((h2.sub h1).const_smul r)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hB.mem_nhds (hv w hw)) hg)
      exact (h3.comp w (hasFDerivAt_prodMk_right (𝕜 := ℝ) a w)).hasFDerivWithinAt
    have h1 := (convex_segment (𝕜 := ℝ) 0 v).norm_image_sub_le_of_norm_hasFDerivWithin_le' hd
      (φ := (fderiv ℝ (f false) (a₀, 0)).comp (ContinuousLinearMap.inr ℝ A V))
      (C := M * (2 * r + ‖a - a₀‖ + ‖v‖)) (fun w hw => ?_) (left_mem_segment ℝ 0 v)
      (right_mem_segment ℝ 0 v)
    · simpa using h1
    · rw [← ContinuousLinearMap.sub_comp]
      have hb := hv w hw
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_inr_le_one ..)).trans ?_)
      have h1 := ((h false _ h0).2.2.2 _ hb).2
      have h2 : ‖r • (fderiv ℝ (f true) (a, w) - fderiv ℝ (f false) (a, w))‖ ≤ r * (M + M) := by
        rw [norm_smul, Real.norm_of_nonneg hr]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add (h true _ hb).2.2.1 (h false _ hb).2.2.1)) hr
      have h3 : ‖w‖ ≤ ‖v‖ := by
        obtain ⟨c, hc, rfl⟩ := (segment_eq_image ℝ (0 : V) v ▸ hw)
        simp only [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hc.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hc.2
      rw [add_sub_right_comm]
      refine (norm_add_le _ _).trans ?_
      nlinarith [hn w]

/-- The coefficients are affine in the field. -/
theorem variedTerms_eq_add {W₀ W₁ : Phase → Phase →L[ℝ] Phase}
    {a : (Phase × Phase × Phase) × ℂ × Vec} {r : ℝ}
    (h : W (nearby N J' a.1.1 a.2.2) = W₀ (nearby N J' a.1.1 a.2.2) +
      r • (W₁ (nearby N J' a.1.1 a.2.2) - W₀ (nearby N J' a.1.1 a.2.2))) :
    variedTerms N J' J W a = variedTerms N J' J W₀ a +
      r • (variedTerms N J' J W₁ a - variedTerms N J' J W₀ a) := by
  simp only [variedTerms, h]
  refine Prod.ext (ContinuousLinearMap.ext fun ζ => ?_) (Prod.ext
    (ContinuousLinearMap.ext fun ζ => ?_) ?_) <;>
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ← map_sub, ← map_add, ← map_smul] <;> congr 1 <;> module

/-- For the structure of the charts the equation is that of the given map, up to an isomorphism. -/
theorem variedTerms_vary (hi : (fderiv ℝ (nearby N J' x) v).IsInvertible)
    (hJ : J' (nearby N J' x v) = vary J W (nearby N J' x v))
    (hW : IsContraction (J (nearby N J' x v)) (W (nearby N J' x v))) :
    (variedTerms N J' J W ((x, X, Y), τ, v)).2 =
      ((variedTerms N J' J W ((x, X, Y), τ, v)).1.comp (leadTerm N J' x τ v),
        (variedTerms N J' J W ((x, X, Y), τ, v)).1 (lowTerm N J' x X Y τ v)) := by
  set y := nearby N J' x v with hy
  have h1 (p : Phase) : J' y p - W y (J' y p) = J y p + W y (J y p) := by
    rw [hJ]
    exact (hW.uncayley_apply_eq_iff p _).1 rfl
  have h2 (p : Phase) : turn J' y τ p - W y (turn J' y τ p) =
      τ.re • (p - W y p) + τ.im • (J y p + W y (J y p)) := by
    rw [← h1]
    simp only [turn, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul]
    module
  refine Prod.ext (ContinuousLinearMap.ext fun ζ => ?_) ?_
  · simp only [variedTerms, leadTerm, ContinuousLinearMap.comp_apply, sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.id_apply, ← hy, hi.self_apply_inverse, h2]
  · simp only [variedTerms, lowTerm, ContinuousLinearMap.comp_apply, sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.id_apply, ← hy, hi.self_apply_inverse, map_add, ← h2]

/-- The isomorphism is bounded below. -/
theorem norm_le_of_vary (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0}) (hx : x.2 ≠ 0)
    (hi : (complexFrame J' x).IsInvertible) (hJ' : ∀ v, J' x (J' x v) = -v)
    (hJ : ∀ v, J x (J x v) = -v) (hv : J' x = vary J W x) (hW : IsContraction (J x) (W x))
    {M : ℝ} (hM : ‖variedTerms N J' J 0 ((x, X, Y), Complex.I, 0)‖ ≤ M) (ζ : Vec) :
    ‖ζ‖ ≤ (1 + M) / 2 * ‖(variedTerms N J' J W ((x, X, Y), τ, 0)).1 ζ‖ := by
  set a := (variedTerms N J' J W ((x, X, Y), τ, 0)).1 ζ with ha
  set j := (variedTerms N J' J 0 ((x, X, Y), Complex.I, 0)).2.1 with hj
  have hE := (hasFDerivAt_nearby_zero (J := J') hN hx).fderiv
  have h1 : complexFrame J' x a = complexFrame J' x ζ - W x (complexFrame J' x ζ) := by
    simp only [ha, variedTerms, hE, nearby_zero, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, hi.self_apply_inverse]
  have h2 : complexFrame J' x (j a) = J x (complexFrame J' x a) := by
    simp only [hj, variedTerms, hE, nearby_zero, ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, ContinuousLinearMap.id_apply, hi.self_apply_inverse, Complex.I_re, Complex.I_im,
      zero_smul, one_smul, zero_add, Pi.zero_apply, add_zero]
  have h3 : J' x (J x (complexFrame J' x a)) =
      complexFrame J' x a - (2 : ℝ) • complexFrame J' x ζ := by
    rw [hv]
    refine (hW.uncayley_apply_eq_iff _ _).2 ?_
    rw [hJ, h1]
    simp only [map_sub, map_neg, map_smul]
    module
  have h4 : complexFrame J' x ((2 : ℝ) • ζ) = complexFrame J' x (a - Complex.I • j a) := by
    rw [map_sub, complexFrame_smul hJ', h2, map_smul]
    simp only [turn, add_apply, smul_apply, Complex.I_re, Complex.I_im, zero_smul, one_smul,
      zero_add, h3]
    module
  have h5 : (2 : ℝ) • ζ = a - Complex.I • j a := by
    rw [← hi.inverse_apply_self ((2 : ℝ) • ζ), h4, hi.inverse_apply_self]
  have h6 : ‖j a‖ ≤ M * ‖a‖ :=
    j.le_of_opNorm_le ((norm_fst_le _).trans ((norm_snd_le _).trans hM)) a
  have h7 := congrArg norm h5
  rw [norm_smul, Real.norm_ofNat] at h7
  have h8 : ‖a - Complex.I • j a‖ ≤ ‖a‖ + ‖j a‖ := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_smul, Complex.norm_I, one_mul]
  linarith

/-- The derivative of the term without derivatives, where the given map solves the equation. -/
theorem fderiv_variedTerms_vary
    (hg : DifferentiableAt ℝ (fun b => variedTerms N J' J W ((x, X, Y), b)) (Complex.I, 0))
    (hl : DifferentiableAt ℝ (lowTerm N J' x X Y Complex.I) 0)
    (h0 : lowTerm N J' x X Y Complex.I 0 = 0)
    (hev : ∀ᶠ v in 𝓝 (0 : Vec), (variedTerms N J' J W ((x, X, Y), Complex.I, v)).2.2 =
      (variedTerms N J' J W ((x, X, Y), Complex.I, v)).1 (lowTerm N J' x X Y Complex.I v))
    (v : Vec) :
    (fderiv ℝ (fun b => variedTerms N J' J W ((x, X, Y), b)) (Complex.I, 0) (0, v)).2.2 =
      (variedTerms N J' J W ((x, X, Y), Complex.I, 0)).1
        (fderiv ℝ (lowTerm N J' x X Y Complex.I) 0 v) := by
  have h1 : HasFDerivAt (fun v : Vec => variedTerms N J' J W ((x, X, Y), Complex.I, v)) _ 0 :=
    hg.hasFDerivAt.comp (0 : Vec) (hasFDerivAt_prodMk_right (𝕜 := ℝ) Complex.I (0 : Vec))
  have h2 := (h1.fst.clm_apply hl.hasFDerivAt).congr_of_eventuallyEq hev
  have h3 := congrArg (fun A : Vec →L[ℝ] Vec => A v) (h1.snd.snd.unique h2)
  simpa [h0] using h3

/-- The equation gives a bound for its linearisation. -/
theorem norm_apply_le_of_increments {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g g₀ D : (E →L[ℝ] E) × (E →L[ℝ] E) × E} {σ r : ℝ} {V V' ζ : E} (h1 : ‖g - f‖ ≤ σ)
    (h2 : ‖g - g₀ - D‖ ≤ σ * r) (heq : g.1 V + g.2.1 V' + g.2.2 = 0)
    (hζ : f.1 ζ = D.2.2 + (f.1 V + f.2.1 V')) :
    ‖f.1 ζ‖ ≤ ‖g₀.2.2‖ + σ * (r + ‖V‖ + ‖V'‖) := by
  have key : f.1 ζ = -((g - f).1 V + (g - f).2.1 V' + (g - g₀ - D).2.2 + g₀.2.2) := by
    rw [hζ]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_apply]
    linear_combination (norm := module) heq
  have hn1 : ‖(g - f).1 V‖ ≤ σ * ‖V‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ ((norm_fst_le _).trans h1) V
  have hn2 : ‖(g - f).2.1 V'‖ ≤ σ * ‖V'‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ ((norm_fst_le _).trans ((norm_snd_le _).trans h1)) V'
  have hn3 : ‖(g - g₀ - D).2.2‖ ≤ σ * r := (norm_snd_le _).trans ((norm_snd_le _).trans h2)
  rw [key, norm_neg]
  refine (norm_add_le _ _).trans ?_
  linarith [norm_add₃_le (a := (g - f).1 V) (b := (g - f).2.1 V') (c := (g - g₀ - D).2.2)]

/-- A structure near a given one lies between it and another one of the family. -/
theorem IsVariedFamily.exists_parameter (h : IsVariedFamily J W μ) {t₀ : Parameters}
    (ht₀ : ‖t₀‖ < 1) (t : Parameters) : ∃ s : Parameters, ‖s‖ ≤ 2 ∧ ∀ y : Phase, y.2 ≠ 0 →
      (W + combine μ t) y = (W + combine μ t₀) y +
        ‖t - t₀‖ • ((W + combine μ s) y - (W + combine μ t₀) y) := by
  refine ⟨t₀ + ‖t - t₀‖⁻¹ • (t - t₀), ?_, fun y hy => ?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_inv, norm_norm]
    linarith [inv_mul_le_one (a := ‖t - t₀‖)]
  · have h1 : combine μ t y = combine μ t₀ y + combine μ (t - t₀) y := by
      rw [← h.combine_add _ _ hy, add_sub_cancel]
    have h2 : ‖t - t₀‖ • ‖t - t₀‖⁻¹ • combine μ (t - t₀) y = combine μ (t - t₀) y := by
      rcases eq_or_ne ‖t - t₀‖ 0 with h0 | h0
      · have h3 : combine μ 0 y = 0 := (tsum_congr fun i => zero_smul ℝ (μ i y)).trans tsum_zero
        rw [norm_eq_zero.1 h0, h3]
        exact ContinuousLinearMap.ext fun v => by simp
      · rw [smul_inv_smul₀ h0]
    simp only [Pi.add_apply, h.combine_add _ _ hy, IsVariationFamily.combine_smul, h1,
      add_sub_add_left_eq_sub, add_sub_cancel_left, h2, add_assoc]

/-- **The linearised equation of a section of a curve.** -/
theorem IsVariedFamily.exists_norm_linearised_le (h : IsVariedFamily J W μ) (h𝒯 : IsFamily 𝒯)
    (hL : IsLagrangianCone L) (hN : IsRetraction L N) {R : ℝ} (hR : 1 < R) :
    ∃ ρ > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ T ∈ 𝒯, ∀ t₀ t : Parameters, ‖t₀‖ < 1 → ‖t - t₀‖ ≤ 1 →
      EqOn T.acs (vary J (W + combine μ t₀)) punctured →
      ∀ (x X Y : Phase) (τ : ℂ) (v V V' : Vec), ((x, X, Y), τ, v) ∈ pointDomain R ρ →
        X + T.acs x Y = 0 →
        variedEquation N T.acs J (W + combine μ t) x X Y τ v V V' = 0 →
        ‖fderiv ℝ (lowTerm N T.acs x X Y Complex.I) 0 v + (V + Complex.I • V')‖ ≤
          M * (‖variedEquation N T.acs J (W + combine μ t) x X Y τ 0 0 0‖ +
            (‖τ - Complex.I‖ + ‖v‖ + ‖t - t₀‖) * (‖v‖ + ‖V‖ + ‖V'‖)) := by
  obtain ⟨ρ₁, hρ₁, hb⟩ := hN.exists_variedTerms_bounds h𝒯 h.isCylindrical R
  obtain ⟨M₁, hM₁, hb₁⟩ := hb (fun t : closedBall (0 : Parameters) 2 => W + combine μ t)
    (h.hasUniformDerivBounds 2)
  obtain ⟨M₀, hM₀, hb₀⟩ := hb (fun _ : Unit => 0) <|
    (HasUniformDerivBounds.of_const (c := fun _ => (0 : Phase →L[ℝ] Phase)) (C := 0)
      fun _ => norm_zero.le).congr fun a x _ => by simp [rescale]
  obtain ⟨ρ₂, hρ₂, hd, hs⟩ := hN.exists_terms h𝒯 hL R
  obtain ⟨ρ₃, hρ₃, K, hK, hchart⟩ := hN.exists_chart h𝒯 hL R
  have hρ : 0 < min ρ₁ (min ρ₂ ρ₃) := lt_min hρ₁ (lt_min hρ₂ hρ₃)
  refine ⟨min ρ₁ (min ρ₂ ρ₃), hρ, (1 + M₀) / 2 * (1 + 2 * M₁), by positivity,
    fun T hT t₀ t ht₀ ht hTt x X Y τ v V V' hx hXY heq => ?_⟩
  obtain ⟨hx0, hx1, hx2, hx3, hx4, hx5⟩ := hx
  set ρ := min ρ₁ (min ρ₂ ρ₃)
  have hI : ‖Complex.I‖ < R := Complex.norm_I.trans_lt hR
  have hJ := h.isCylindrical
  have hJ' := h𝒯.contDiffOn_acs T hT
  have hc := hchart T hT x hx0 hx1.le
  set B := ball (0 : ℂ) R ×ˢ ball (0 : Vec) ρ with hB
  have hBo : IsOpen B := isOpen_ball.prod isOpen_ball
  have hB₁ : B ⊆ ball (0 : ℂ) R ×ˢ ball (0 : Vec) ρ₁ :=
    prod_mono_right (ball_subset_ball (min_le_left _ _))
  have hxB {r : ℝ} : ∀ b ∈ ball (0 : ℂ) R ×ˢ ball (0 : Vec) r, ((x, X, Y), b) ∈ pointDomain R r :=
    fun b hb => ⟨hx0, hx1, hx2, hx3, mem_ball_zero_iff.1 hb.1, mem_ball_zero_iff.1 hb.2⟩
  have h0B : ((Complex.I, 0) : ℂ × Vec) ∈ B := ⟨mem_ball_zero_iff.2 hI, mem_ball_self hρ⟩
  have hcB {w : Vec} (hw : ‖w‖ < ρ) :=
    hc.1 w (hw.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨s, hs2, hts⟩ := h.exists_parameter ht₀ t
  let p : Bool → closedBall (0 : Parameters) 2 := fun i =>
    bif i then ⟨s, mem_closedBall_zero_iff.2 hs2⟩
    else ⟨t₀, mem_closedBall_zero_iff.2 (ht₀.le.trans one_le_two)⟩
  obtain ⟨h1, h2⟩ := norm_increment_le (B := B) (M := M₁)
    (f := fun i b => variedTerms N T.acs J (W + combine μ (p i)) ((x, X, Y), b))
    (g := fun b => variedTerms N T.acs J (W + combine μ t) ((x, X, Y), b)) (r := ‖t - t₀‖)
    (fun i b hb => ⟨(hb₁ (p i) T hT _ hxB b (hB₁ hb)).1, (hb₁ (p i) T hT _ hxB b (hB₁ hb)).2.1,
      (hb₁ (p i) T hT _ hxB b (hB₁ hb)).2.2.1, fun b' hb' =>
        (hb₁ (p i) T hT _ hxB b (hB₁ hb)).2.2.2 b' (hB₁ hb')⟩) (norm_nonneg _)
    (fun b hb => variedTerms_eq_add (hts _ (hcB (mem_ball_zero_iff.1 hb.2)).2.1)) hBo (a := τ)
    (a₀ := Complex.I) (v := v) (fun w hw => ⟨mem_ball_zero_iff.2 hx4,
      (convex_ball _ _).segment_subset (mem_ball_self hρ) (mem_ball_zero_iff.2 hx5) hw⟩) h0B
  -- the equation at the given map
  have hvar {w : Vec} (hw : ‖w‖ < ρ) (τ : ℂ) := variedTerms_vary (X := X) (Y := Y) (τ := τ)
    (hcB hw).2.2 (hTt (hcB hw).2.1) (h.isContraction t₀ ht₀ _ (hcB hw).2.1)
  have h00 : ‖(0 : Vec)‖ < ρ := norm_zero.trans_lt hρ
  have hi : (complexFrame T.acs x).IsInvertible := by
    have h3 := (hcB h00).2.2
    rwa [(hasFDerivAt_nearby_zero hN.contDiffOn hx0).fderiv] at h3
  have hlow : lowTerm N T.acs x X Y Complex.I 0 = 0 := by
    rw [lowTerm_zero hN.contDiffOn hx0]
    have h3 : X + turn T.acs x Complex.I Y = X + T.acs x Y := by simp [turn]
    rw [h3, hXY, map_zero]
  have hld : DifferentiableAt ℝ (lowTerm N T.acs x X Y Complex.I) 0 := by
    have h3 := (contDiffAt_terms h𝒯 hd hs hT (hxB (r := ρ₂) (Complex.I, 0)
      ⟨mem_ball_zero_iff.2 hI, mem_ball_self hρ₂⟩)).differentiableAt (by simp)
    have h4 : HasFDerivAt (fun v : Vec => bothTerms N T.acs ((x, X, Y), Complex.I, v)) _ 0 :=
      HasFDerivAt.comp (g := bothTerms N T.acs) (f := fun v => ((x, X, Y), Complex.I, v)) 0
        h3.hasFDerivAt ((hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk
          (hasFDerivAt_id _)))
    exact h4.snd.differentiableAt
  have hD := fderiv_variedTerms_vary (hb₁ (p false) T hT _ hxB _ (hB₁ h0B)).1 hld hlow
    (eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ)) fun w hw =>
      congrArg Prod.snd (hvar (mem_ball_zero_iff.1 hw) Complex.I)) v
  have hlead := congrArg (fun A : (Vec →L[ℝ] Vec) × Vec => A.1 V') (hvar h00 Complex.I)
  have hA := norm_le_of_vary (X := X) (Y := Y) (τ := Complex.I) hN.contDiffOn hx0 hi
    (h𝒯.apply_apply T hT x hx0) (hJ.apply_apply x hx0) (hTt hx0) (h.isContraction t₀ ht₀ x hx0)
    (hb₀ () T hT _ hxB _ (hB₁ h0B)).2.1
    (fderiv ℝ (lowTerm N T.acs x X Y Complex.I) 0 v + (V + Complex.I • V'))
  have hG : variedEquation N T.acs J (W + combine μ t) x X Y τ 0 0 0 =
      (variedTerms N T.acs J (W + combine μ t) ((x, X, Y), τ, 0)).2.2 := by
    rw [variedEquation_eq, map_zero, map_zero, zero_add, zero_add]
  rw [variedEquation_eq] at heq
  rw [hG]
  simp only [ContinuousLinearMap.comp_apply, leadTerm_zero hN.contDiffOn hx0
    (h𝒯.apply_apply T hT x hx0) hi] at hlead
  have hn := norm_apply_le_of_increments (r := ‖v‖) h1 h2 heq (ζ :=
    fderiv ℝ (lowTerm N T.acs x X Y Complex.I) 0 v + (V + Complex.I • V')) (by
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hD.symm (congrArg₂ (· + ·) rfl hlead.symm))
  refine hA.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (hn.trans ?_) (by positivity)
  have h3 : 0 ≤ ‖v‖ + ‖V‖ + ‖V'‖ := by positivity
  have h4 : M₁ * (2 * ‖t - t₀‖ + ‖τ - Complex.I‖ + ‖v‖) ≤
      (1 + 2 * M₁) * (‖τ - Complex.I‖ + ‖v‖ + ‖t - t₀‖) := by
    nlinarith [norm_nonneg v, norm_nonneg (τ - Complex.I), norm_nonneg (t - t₀)]
  have h5 := norm_nonneg (variedTerms N T.acs J (W + combine μ t) ((x, X, Y), τ, 0)).2.2
  nlinarith [mul_le_mul_of_nonneg_right h4 h3]

end KnotContact

end

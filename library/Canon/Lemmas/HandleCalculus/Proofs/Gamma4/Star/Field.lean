/-
Star-like balls are contracted, through star-like balls, to balls crossed outwards by the rays.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Star.Flow
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Star.Levels
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Contracting star-like balls

Along a path of balls which are star-like from height `0` and meet it in the unit circle there
is a field which points out of the balls, moves the heights by dilation and is the radial field
near height `0`. Its backward flow keeps the balls star-like and, once they are flat enough,
leaves them crossed outwards by the rays from the origin; it then carries a field with the
heights as vertical parts to the radial field.

## Main results

* `HandleCalculus.Gamma4.exists_starField`
* `HandleCalculus.Gamma4.exists_contraction`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (sqNorm)

variable {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- If the zeros in the plane at height `0` are the unit circle, the rays cross it outwards and
the origin is inside. -/
theorem neg_zero_and_outward {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hstar : IsStarAt (φ '' unitBall) 0)
    (hplane : ∀ x : ℂ, ballFun φ (x, 0) = 0 ↔ ‖x‖ = 1) :
    ballFun φ 0 < 0 ∧
      ∀ x : ℂ, ‖x‖ = 1 → 0 < fderiv ℝ (ballFun φ) (x, 0) (x, 0) := by
  have hd : ∀ p, HasFDerivAt (ballFun φ) (fderiv ℝ (ballFun φ) p) p := fun p =>
    ((contDiff_ballFun φ).differentiable (by simp) p).hasFDerivAt
  have key : ∀ x : ℂ, ‖x‖ = 1 →
      ballFun φ 0 < 0 ∧ 0 < fderiv ℝ (ballFun φ) (x, 0) (x, 0) := by
    intro x hx
    set g : ℝ → ℝ := fun r => ballFun φ (r • x, 0) with hgdef
    have hg : Continuous g :=
      (contDiff_ballFun φ).continuous.comp ((continuous_id.smul continuous_const).prodMk
        continuous_const)
    have hzero : ∀ r, 0 ≤ r → g r = 0 → r = 1 := fun r hr h => by
      simpa [norm_smul, hx, abs_of_nonneg hr] using (hplane (r • x)).1 h
    have h1 : g 1 = 0 := by simpa [hgdef] using (hplane x).2 hx
    set D := fderiv ℝ (ballFun φ) (x, 0) (x, 0)
    have hgd : HasDerivAt g D 1 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) (hd (x, 0))
        (((hasDerivAt_id (1 : ℝ)).smul_const x).prodMk (hasDerivAt_const _ 0) |>.congr_deriv
          (by simp)) (by simp)
    have hne : D ≠ 0 := fun h0 => by
      have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (hx ▸ one_ne_zero)
      have hrot : HasDerivAt (fun θ : ℝ => ballFun φ (Complex.exp (θ * Complex.I) * x, 0))
          (fderiv ℝ (ballFun φ) (x, 0) (Complex.I * x, 0)) 0 :=
        HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hd (x, 0))
          (((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).mul_const x).prodMk
            (hasDerivAt_const _ 0) |>.congr_deriv (by simp)) (by simp)
      have hrot0 : fderiv ℝ (ballFun φ) (x, 0) (Complex.I * x, 0) = 0 :=
        hrot.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
          (.of_forall fun θ => (hplane _).2 (by simp [Complex.norm_exp, hx])))
      have h := (isStarAt_image_iff.1 hstar).2 (x, 0) ((hplane x).2 hx) fun a => by
        rw [show ((a, 0) : ℂ × ℝ) = (a / x).re • (x, (0 : ℝ)) +
            (a / x).im • (Complex.I * x, (0 : ℝ)) by
          refine Prod.ext ?_ (by simp)
          simp only [Prod.smul_mk, Prod.mk_add_mk, Complex.real_smul]
          rw [show ((a / x).re : ℂ) * x + ((a / x).im : ℂ) * (Complex.I * x) =
            ((a / x).re + (a / x).im * Complex.I) * x by ring, Complex.re_add_im,
            div_mul_cancel₀ a hx0], map_add, map_smul, map_smul,
          show fderiv ℝ (ballFun φ) (x, 0) (x, 0) = 0 from h0, hrot0]
        simp
      simp at h
    have hout : ∀ r, 1 < r → 0 < g r := by
      obtain ⟨C, hC⟩ := (isCompact_unitBall.image φ.continuous).isBounded.exists_norm_le
      intro r hr
      by_contra! hle
      have hbig : 0 < g (|C| + r + 1) := lt_of_not_ge fun h' => by
        have h := hC _ ((image_unitBall_eq φ).symm.subset h')
        rw [Prod.norm_def] at h
        have hx' : ‖(|C| + r + 1) • x‖ ≤ C := (le_max_left _ _).trans h
        rw [norm_smul, hx, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ |C| + r + 1)] at hx'
        linarith [le_abs_self C]
      obtain ⟨s, hs, h⟩ := intermediate_value_Icc (show r ≤ |C| + r + 1 by
        linarith [abs_nonneg C]) hg.continuousOn ⟨hle, hbig.le⟩
      linarith [hzero s (by linarith [hs.1]) h, hs.1]
    have hpos : 0 < D := lt_of_le_of_ne (le_of_not_gt fun hlt => by
      have hs : ∀ᶠ r in 𝓝[>] (1 : ℝ), slope g 1 r < 0 :=
        (hgd.tendsto_slope.eventually_lt_const hlt).filter_mono
          (nhdsWithin_mono _ fun r hr => ne_of_gt hr)
      obtain ⟨r, hr, hr1⟩ := (hs.and self_mem_nhdsWithin).exists
      rw [slope_def_field, h1, sub_zero] at hr
      linarith [div_pos (hout r hr1) (sub_pos.2 hr1)]) hne.symm
    refine ⟨?_, hpos⟩
    have hs : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < slope g 1 r :=
      (hgd.tendsto_slope.eventually_const_lt hpos).filter_mono
        (nhdsWithin_mono _ fun r hr => ne_of_lt hr)
    obtain ⟨r, hr, hr1⟩ := (hs.and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
    rw [slope_def_field, h1, sub_zero] at hr
    have hneg : g r < 0 := by
      rcases div_pos_iff.1 hr with ⟨-, h⟩ | ⟨h, -⟩
      · linarith [hr1.2]
      · exact h
    refine lt_of_not_ge fun h0 => ?_
    obtain ⟨s, hs, h⟩ := intermediate_value_Icc' hr1.1.le hg.continuousOn
      ⟨hneg.le, show (0 : ℝ) ≤ g 0 by simpa [hgdef, show ((0 : ℂ), (0 : ℝ)) = 0 from rfl] using h0⟩
    linarith [hzero s hs.1 h, hs.2, hr1.2]
  exact ⟨(key 1 norm_one).1, fun x hx => (key x hx).2⟩

/-- A field pointing out of star-like balls, dilating the heights and radial near height `0`. -/
theorem exists_starField (hΦ : IsDiffeoPath Φ)
    (hstar : ∀ t ∈ Icc (0 : ℝ) 1, IsStarAt (Φ t '' unitBall) 0)
    (hplane : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ, ballFun (Φ t) (x, 0) = 0 ↔ ‖x‖ = 1) :
    ∃ (v : ℝ × (ℂ × ℝ) → ℂ × ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      (∀ t, v (t, 0) = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ p, ballFun (Φ t) p ≤ 0 →
        (v (t, p)).2 = p.2 ∧ (|p.2| ≤ δ → v (t, p) = p)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ p, ballFun (Φ t) p = 0 →
        0 < fderiv ℝ (ballFun (Φ t)) p (v (t, p))) ∧
      ∀ e ∈ ({0, 1} : Set ℝ), Φ e '' unitBall = unitBall →
        ∀ p ∈ unitBall, v (e, p) = p := by
  set F : ℝ × (ℂ × ℝ) → ℝ := fun q => ballFun (Φ q.1) q.2
  have hF : ContDiff ℝ ∞ F := hΦ.contDiff_ballFun
  set D : ℂ × ℝ → ℝ × (ℂ × ℝ) → ℝ := fun u q => fderiv ℝ F q (0, u) with hDdef
  have hD : ∀ u, ContDiff ℝ ∞ (D u) := fun u =>
    (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hDF : ∀ t p u, fderiv ℝ (ballFun (Φ t)) p u = D u (t, p) := fun t p u =>
    (fderiv_ballFun_path hΦ t p u).symm
  set grad : ℝ × (ℂ × ℝ) → ℂ := fun q =>
    (D (1, 0) q : ℂ) + (D (Complex.I, 0) q : ℂ) * Complex.I with hgd
  have hgrad : ContDiff ℝ ∞ grad :=
    (Complex.ofRealCLM.contDiff.comp (hD _)).add
      ((Complex.ofRealCLM.contDiff.comp (hD _)).mul contDiff_const)
  have hlin : ∀ t p (a : ℂ), fderiv ℝ (ballFun (Φ t)) p (a, 0) =
      a.re * (grad (t, p)).re + a.im * (grad (t, p)).im := fun t p a => by
    rw [show ((a, 0) : ℂ × ℝ) = a.re • ((1 : ℂ), (0 : ℝ)) + a.im • (Complex.I, (0 : ℝ)) by
      simp [Complex.re_add_im], map_add, map_smul, map_smul, hDF, hDF]
    simp [hgd]
  set E₁ : ℝ × (ℂ × ℝ) → ℝ := fun q =>
    q.2.2 * D (0, 1) q + (q.2.1.re * (grad q).re + q.2.1.im * (grad q).im) with hE1
  set E₂ : ℝ → ℝ × (ℂ × ℝ) → ℝ := fun l q =>
    q.2.2 * D (0, 1) q + l * ((grad q).re ^ 2 + (grad q).im ^ 2) with hE2
  have hE1c : Continuous E₁ :=
    ((continuous_snd.comp continuous_snd).mul (hD _).continuous).add
      (((Complex.continuous_re.comp (continuous_fst.comp continuous_snd)).mul
        (Complex.continuous_re.comp hgrad.continuous)).add
      ((Complex.continuous_im.comp (continuous_fst.comp continuous_snd)).mul
        (Complex.continuous_im.comp hgrad.continuous)))
  have hE2c : ∀ l, Continuous (E₂ l) := fun l =>
    ((continuous_snd.comp continuous_snd).mul (hD _).continuous).add (continuous_const.mul
      (((Complex.continuous_re.comp hgrad.continuous).pow 2).add
        ((Complex.continuous_im.comp hgrad.continuous).pow 2)))
  obtain ⟨K, hK, hKm⟩ := hΦ.exists_compact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set Z := Icc (0 : ℝ) 1 ×ˢ K ∩ {q | F q = 0}
  have hZ : IsCompact Z :=
    (isCompact_Icc.prod hK).inter_right (isClosed_eq hF.continuous continuous_const)
  have hmemZ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, ballFun (Φ t) p = 0 → (t, p) ∈ Z :=
    fun t ht p hp => ⟨⟨ht, hKm t ht p hp.le⟩, hp⟩
  -- the gradient part is strong enough on all of the boundaries
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Z ⊆ {q | 0 < E₂ n q} := by
    refine hZ.elim_directed_cover (fun n : ℕ => {q | 0 < E₂ n q})
      (fun n => isOpen_lt continuous_const (hE2c n)) (fun q hq => mem_iUnion.2 ?_) ?_
    · rcases eq_or_ne (grad q) 0 with hg | hg
      · have h := (isStarAt_image_iff.1 (hstar q.1 hq.1.1)).2 q.2 hq.2 fun a => by
          rw [hlin, show grad (q.1, q.2) = 0 from hg]
          simp
        rw [hDF, sub_zero] at h
        exact ⟨0, by simpa [hE2] using h⟩
      · have hpos : 0 < (grad q).re ^ 2 + (grad q).im ^ 2 := by
          have := Complex.normSq_pos.2 hg
          rw [Complex.normSq_apply] at this
          nlinarith
        obtain ⟨n, hn⟩ :=
          exists_nat_gt (|q.2.2 * D (0, 1) q| / ((grad q).re ^ 2 + (grad q).im ^ 2))
        rw [div_lt_iff₀ hpos] at hn
        exact ⟨n, show 0 < E₂ n q by
          rw [hE2]; linarith [neg_abs_le (q.2.2 * D (0, 1) q)]⟩
    · intro m k
      refine ⟨max m k, fun q (hq : 0 < E₂ m q) => show 0 < E₂ (max m k : ℕ) q from ?_,
        fun q (hq : 0 < E₂ k q) => show 0 < E₂ (max m k : ℕ) q from ?_⟩ <;>
        refine lt_of_lt_of_le hq ?_
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left m k)
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right m k)
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  -- where the radial field does not point outwards
  set W := (fun q : ℝ × (ℂ × ℝ) => (q.1, q.2.2)) '' (Z ∩ {q | E₁ q ≤ 0})
  have hW : IsCompact W := (hZ.inter_right (isClosed_le hE1c continuous_const)).image
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hW0 : ∀ t, (t, (0 : ℝ)) ∉ W := by
    rintro t ⟨⟨s, x, z⟩, ⟨⟨⟨hs, -⟩, hz0⟩, hE⟩, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have h := (neg_zero_and_outward (hstar s hs) (hplane s hs)).2 x ((hplane s hs x).1 hz0)
    rw [hlin] at h
    simp only [hE1, mem_ofPred_eq] at hE
    linarith
  obtain ⟨δ, hδ, hδW⟩ : ∃ δ > 0, ∀ w ∈ W, δ < |w.2| := by
    have h0 : (0 : ℝ) ∉ Prod.snd '' W := fun ⟨w, hw, hw0⟩ => hW0 w.1 (hw0 ▸ hw)
    obtain ⟨δ, hδ, hb⟩ :=
      Metric.isOpen_iff.1 (hW.image continuous_snd).isClosed.isOpen_compl 0 h0
    refine ⟨δ / 2, half_pos hδ, fun w hw => lt_of_not_ge fun hle => hb ?_ (mem_image_of_mem _ hw)⟩
    simpa [Metric.mem_ball] using hle.trans_lt (half_lt_self hδ)
  set T := {e ∈ ({0, 1} : Set ℝ) | Φ e '' unitBall = unitBall}
  have hTfin : T.Finite := (toFinite ({0, 1} : Set ℝ)).subset fun e he => he.1
  have hWT : Disjoint (T ×ˢ univ ∪ univ ×ˢ Icc (-δ) δ) W := by
    refine disjoint_left.2 fun w hw hwW => ?_
    rcases hw with ⟨⟨hw01, hwU⟩, -⟩ | ⟨-, hw2⟩
    · obtain ⟨q, ⟨⟨-, hq0⟩, hE⟩, rfl⟩ := hwW
      obtain ⟨t, p⟩ := q
      have he : ballFun (Φ t) p = 0 ↔ sqNorm p = 1 := by
        rw [← mem_ofPred_eq (p := fun p => ballFun (Φ t) p = 0), ← frontier_image_unitBall, hwU,
          frontier_unitBall]
        rfl
      have hp1 := he.1 hq0
      -- the function of the round ball is also a function of this ball
      have hrad : 0 ≤ fderiv ℝ (ballFun (Φ t)) p p ∧ fderiv ℝ (ballFun (Φ t)) p p ≠ 0 := by
        have hr : fderiv ℝ (ballFun (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞)) p p = 2 := by
          have h1 : HasDerivAt
              (fun s : ℝ => ballFun (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞) (s • p))
              (fderiv ℝ (ballFun (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞)) p p) 1 :=
            HasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ)
              ((contDiff_ballFun _).differentiable (by simp) p).hasFDerivAt
              ((hasDerivAt_id (1 : ℝ)).smul_const p |>.congr_deriv (one_smul _ _)) (by simp)
          refine h1.unique ?_
          have e : (fun s : ℝ => ballFun (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞) (s • p)) =
              fun s => s ^ 2 - 1 := funext fun s => by
            show sqNorm (s • p) - 1 = _
            simp only [sqNorm, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
              smul_eq_mul, mul_pow, sq_abs] at hp1 ⊢
            linear_combination s ^ 2 * hp1
          rw [e]
          simpa using ((hasDerivAt_pow 2 (1 : ℝ)).sub_const 1)
        have himg : Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞ '' unitBall = Φ t '' unitBall := by
          rw [hwU, Diffeomorph.coe_refl, image_id]
        constructor
        · by_contra! hlt
          have h := (fderiv_ballFun_nonpos_of_image_eq himg hq0 hlt).2
          linarith [hr ▸ h]
        · intro h0
          obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ (ballFun (Φ t)) p u ≠ 0 :=
            DFunLike.ne_iff.1 (fderiv_ballFun_ne_zero (Φ t) hq0)
          obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ (ballFun (Φ t)) p u < 0 := by
            rcases hu.lt_or_gt with h | h
            · exact ⟨u, h⟩
            · exact ⟨-u, by rw [map_neg]; linarith⟩
          set l := fderiv ℝ (ballFun (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞)) p u
          have hneg : fderiv ℝ (ballFun (Φ t)) p (u + (|l| + 1) • p) < 0 := by
            rw [map_add, map_smul, h0, smul_zero, add_zero]
            exact hu
          have h := (fderiv_ballFun_nonpos_of_image_eq himg hq0 hneg).2
          rw [map_add, map_smul, hr, smul_eq_mul] at h
          linarith [neg_abs_le l, abs_nonneg l]
      have hE' : E₁ (t, p) = fderiv ℝ (ballFun (Φ t)) p p := by
        conv_rhs => rw [show (fderiv ℝ (ballFun (Φ t)) p) p =
          fderiv ℝ (ballFun (Φ t)) p ((p.1, 0) + p.2 • ((0 : ℂ), (1 : ℝ))) by simp,
          map_add, map_smul, hlin, hDF]
        simp only [hE1, smul_eq_mul]
        ring
      have hE0 : E₁ (t, p) ≤ 0 := hE
      rcases hrad.1.lt_or_eq with h | h
      · linarith
      · exact hrad.2 h.symm
    · exact (hδW w hwW).not_ge (abs_le.2 hw2)
  obtain ⟨μ, hμ0, hμ1, hμ01⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (modelWithCornersSelf ℝ (ℝ × ℝ)) (n := (⊤ : ℕ∞))
    ((hTfin.isClosed.prod isClosed_univ).union (isClosed_univ.prod isClosed_Icc)) hW.isClosed hWT
  have hμ : ContDiff ℝ ∞ μ := μ.contMDiff.contDiff
  let χ : ContDiffBump (0 : ℝ × (ℂ × ℝ)) := ⟨|R| + 2, |R| + 3, by positivity, by linarith⟩
  have hχ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, ‖p‖ ≤ |R| + 2 → χ (t, p) = 1 := fun t ht p hp =>
    χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
      exact ⟨abs_le.2 ⟨by linarith [ht.1, abs_nonneg R], by linarith [ht.2, abs_nonneg R]⟩, hp⟩)
  have hχB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, ballFun (Φ t) p ≤ 0 → χ (t, p) = 1 := fun t ht p hp =>
    hχ t ht p (by linarith [hR p (hKm t ht p hp), le_abs_self R])
  set w : ℝ × (ℂ × ℝ) → ℝ := fun q => μ (q.1, q.2.2)
  have hw : ContDiff ℝ ∞ w :=
    hμ.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  refine ⟨fun q => χ q • ((1 - w q) • q.2.1 + (w q * n) • grad q, q.2.2), δ, hδ,
    χ.contDiff.smul ((((contDiff_const.sub hw).smul (contDiff_fst.comp contDiff_snd)).add
      ((hw.mul contDiff_const).smul hgrad)).prodMk (contDiff_snd.comp contDiff_snd)),
    χ.hasCompactSupport.smul_right, fun t => ?_, fun t ht p hp => ⟨?_, fun hz => ?_⟩,
    fun t ht p hp => ?_, fun e he heU p hp => ?_⟩
  · have : w (t, 0) = 0 := hμ0 (Or.inr ⟨mem_univ _, by simp [hδ.le]⟩)
    simp [this]
  · simp [hχB t ht p hp]
  · have : w (t, p) = 0 := hμ0 (Or.inr ⟨mem_univ _, abs_le.1 hz⟩)
    simp [hχB t ht p hp, this]
  · show 0 < fderiv ℝ (ballFun (Φ t)) p
      (χ (t, p) • ((1 - w (t, p)) • p.1 + (w (t, p) * n) • grad (t, p), p.2))
    have h2 : 0 < E₂ n (t, p) := hn (hmemZ t ht p hp)
    have e : fderiv ℝ (ballFun (Φ t)) p
        (χ (t, p) • ((1 - w (t, p)) • p.1 + (w (t, p) * n) • grad (t, p), p.2)) =
        (1 - w (t, p)) * E₁ (t, p) + w (t, p) * E₂ n (t, p) := by
      rw [hχB t ht p hp.le, one_smul,
        show (((1 - w (t, p)) • p.1 + (w (t, p) * n) • grad (t, p), p.2) : ℂ × ℝ) =
          (1 - w (t, p)) • (p.1, (0 : ℝ)) + (w (t, p) * n) • (grad (t, p), (0 : ℝ)) +
            p.2 • ((0 : ℂ), (1 : ℝ)) by simp, map_add, map_add, map_smul, map_smul, map_smul,
        hlin, hlin, hDF]
      simp only [hE1, hE2, smul_eq_mul]
      ring
    rw [e]
    have hw01 : w (t, p) ∈ Icc (0 : ℝ) 1 := hμ01 _
    by_cases hm : (t, p.2) ∈ W
    · rw [show w (t, p) = 1 from hμ1 hm]
      simpa using h2
    · have h1 : 0 < E₁ (t, p) :=
        lt_of_not_ge fun hle => hm ⟨(t, p), ⟨hmemZ t ht p hp, hle⟩, rfl⟩
      rcases hw01.2.lt_or_eq with hlt | heq
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hlt) h1) (mul_nonneg hw01.1 h2.le)
      · rw [heq]
        simpa using h2
  · have het : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
    have hb : ballFun (Φ e) p ≤ 0 := (image_unitBall_eq (Φ e)).subset (heU.symm ▸ hp)
    have : w (e, p) = 0 := hμ0 (Or.inl ⟨⟨he, heU⟩, mem_univ _⟩)
    simp [hχB e het p hb, this]

/-- **Contraction of star-like balls.** Balls star-like from height `0` and meeting it in the unit
circle move through balls star-like from height `0` to balls crossed outwards by the rays from
the origin; a round ball is only dilated. -/
theorem exists_contraction (hΦ : IsDiffeoPath Φ)
    (hstar : ∀ t ∈ Icc (0 : ℝ) 1, IsStarAt (Φ t '' unitBall) 0)
    (hplane : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ, ballFun (Φ t) (x, 0) = 0 ↔ ‖x‖ = 1) :
    ∃ (S : ℝ) (C : ℝ → ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)), 0 < S ∧
      (∀ σ τ : ℝ → ℝ, ContDiff ℝ ∞ σ → ContDiff ℝ ∞ τ →
        IsDiffeoPath fun u => C (σ u) (τ u)) ∧
      (∀ t p, C 0 t p = p) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 S, IsStarAt ((Φ t).trans (C s t) '' unitBall) 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ballFun ((Φ t).trans (C S t)) 0 < 0 ∧
        ∀ q, ballFun ((Φ t).trans (C S t)) q = 0 →
          0 < fderiv ℝ (ballFun ((Φ t).trans (C S t))) q q) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, C S t 0 = 0 ∧ ∀ p, ballFun (Φ t) p ≤ 0 →
        ∃ Y : ℂ × ℝ, Y.2 = p.2 ∧ fderiv ℝ (C S t) p Y = C S t p) ∧
      ∀ e ∈ ({0, 1} : Set ℝ), Φ e '' unitBall = unitBall →
        ∀ s ∈ Icc 0 S, ∀ p ∈ unitBall, C s e p = Real.exp (-s) • p := by
  obtain ⟨v, δ, hδ, hv, hvc, hv0, hvB, hout, hend⟩ := exists_starField hΦ hstar hplane
  obtain ⟨ψ, hψ⟩ := exists_flowFamily hv hvc
  set γ : ℝ → ℂ × ℝ → ℝ → ℂ × ℝ := fun t p s => ψ (-s) t p with hγdef
  have hγd : ∀ t p s, HasDerivAt (γ t p) (-v (t, γ t p s)) s := fun t p s => by
    simpa [hγdef, comp_def] using (hψ.hasDerivAt (-s) t p).scomp s (hasDerivAt_neg s)
  have hγc : ∀ t p, Continuous (γ t p) := fun t p =>
    continuous_iff_continuousAt.2 fun s => (hγd t p s).continuousAt
  have hγ0 : ∀ t p, γ t p 0 = p := fun t p => by simp [hγdef, hψ.zero_apply]
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, ballFun (Φ t) p ≤ 0 → ∀ s, 0 ≤ s →
      ballFun (Φ t) (γ t p s) ≤ 0 := by
    intro t ht p hp s hs
    have hd : ∀ u, HasDerivAt (fun u => ballFun (Φ t) (γ t p u))
        (fderiv ℝ (ballFun (Φ t)) (γ t p u) (-v (t, γ t p u))) u := fun u =>
      ((contDiff_ballFun (Φ t)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
        (hγd t p u)
    exact image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => (0 : ℝ)) (B' := fun _ => 0)
      ((contDiff_ballFun _).continuous.comp (hγc t p)).continuousOn
      (fun u _ => (hd u).hasDerivWithinAt) (by simpa [hγ0] using hp)
      (fun u => hasDerivAt_const u 0) (fun u _ hu => by
        rw [map_neg, neg_lt_zero]
        exact hout t ht _ hu) ⟨hs, le_rfl⟩
  have hheight : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, ballFun (Φ t) p ≤ 0 → ∀ s, 0 ≤ s →
      (γ t p s).2 = Real.exp (-s) * p.2 := by
    intro t ht p hp s hs
    have hd : ∀ u, 0 ≤ u → HasDerivAt (fun u => Real.exp u * (γ t p u).2) 0 u := fun u hu => by
      have h2 : HasDerivAt (fun u => (γ t p u).2) (-(γ t p u).2) u := by
        have := (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt u (hγd t p u)
        simpa [comp_def, (hvB t ht _ (hin t ht p hp u hu)).1] using this
      exact ((Real.hasDerivAt_exp u).mul h2).congr_deriv (by ring)
    have h := constant_of_has_deriv_right_zero (a := 0) (b := s)
      (f := fun u => Real.exp u * (γ t p u).2)
      (fun u hu => (hd u hu.1).continuousAt.continuousWithinAt)
      (fun u hu => (hd u hu.1).hasDerivWithinAt) s ⟨hs, le_rfl⟩
    rw [hγ0, Real.exp_zero, one_mul] at h
    rw [Real.exp_neg, ← h, ← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero s), one_mul]
  have hround : ∀ e ∈ ({0, 1} : Set ℝ), Φ e '' unitBall = unitBall → ∀ p ∈ unitBall,
      ∀ s, 0 ≤ s → γ e p s = Real.exp (-s) • p := by
    intro e he heU p hp s hs
    have het : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
    have hiff : ∀ x, ballFun (Φ e) x ≤ 0 ↔ x ∈ unitBall := fun x => by
      rw [← heU, image_unitBall_eq]
      rfl
    have hd : ∀ u, 0 ≤ u → HasDerivAt (fun u => Real.exp u • γ e p u) 0 u := fun u hu => by
      have h := hγd e p u
      rw [hend e he heU _ ((hiff _).1 (hin e het p ((hiff p).2 hp) u hu))] at h
      exact ((Real.hasDerivAt_exp u).smul h).congr_deriv (by simp)
    have h := constant_of_has_deriv_right_zero (a := 0) (b := s)
      (f := fun u => Real.exp u • γ e p u)
      (fun u hu => (hd u hu.1).continuousAt.continuousWithinAt)
      (fun u hu => (hd u hu.1).hasDerivWithinAt) s ⟨hs, le_rfl⟩
    rw [hγ0, Real.exp_zero, one_smul] at h
    conv_rhs => rw [← h, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  -- the contracted balls
  obtain ⟨K, hK, hKm⟩ := hΦ.exists_compact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set S := |R| / δ + 1
  have hS : 0 < S := by positivity
  have hsym : ∀ t s q, ((Φ t).trans (ψ (-s) t)).symm q = (Φ t).symm (ψ s t q) := fun t s q => by
    show (Φ t).symm ((ψ (-s) t).symm q) = _
    rw [hψ.symm_apply, neg_neg]
  have hfun : ∀ t s, ballFun ((Φ t).trans (ψ (-s) t)) = fun q => ballFun (Φ t) (ψ s t q) :=
    fun t s => funext fun q => by simp only [ballFun, hsym]
  have hback : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, 0 ≤ s → ∀ q, ballFun (Φ t) (ψ s t q) = 0 →
      ballFun (Φ t) q ≤ 0 ∧ q.2 = Real.exp (-s) * (ψ s t q).2 ∧
        0 < fderiv ℝ (ballFun ((Φ t).trans (ψ (-s) t))) q (v (t, q)) := by
    intro t ht s hs q hq
    have hqe : γ t (ψ s t q) s = q := by
      simp only [hγdef]
      rw [← hψ.add_apply, neg_add_cancel, hψ.zero_apply]
    refine ⟨by simpa [hqe] using hin t ht _ hq.le s hs,
      by simpa [hqe] using hheight t ht _ hq.le s hs, ?_⟩
    have hd : HasFDerivAt (fun q => ballFun (Φ t) (ψ s t q))
        ((fderiv ℝ (ballFun (Φ t)) (ψ s t q)).comp (fderiv ℝ (ψ s t) q)) q :=
      (((contDiff_ballFun (Φ t)).differentiable (by simp) _).hasFDerivAt).comp q
        (((ψ s t).contDiff.differentiable (by simp) q).hasFDerivAt)
    rw [hfun, hd.fderiv, ContinuousLinearMap.comp_apply, hψ.fderiv_field]
    exact hout t ht _ hq
  have hR' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, ballFun (Φ t) p ≤ 0 → Real.exp (-S) * |p.2| ≤ δ := by
    intro t ht p hp
    have hle : |p.2| ≤ |R| :=
      (Real.norm_eq_abs _ ▸ norm_snd_le p).trans ((hR _ (hKm t ht _ hp)).trans (le_abs_self R))
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    have h1 : |R| ≤ S * δ := by rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul]; linarith
    nlinarith [Real.add_one_le_exp S]
  have hzero : ∀ t s, ψ s t 0 = 0 := fun t s =>
    (hψ.eq_of_hasDerivAt (t := t) (γ := fun _ => (0 : ℂ × ℝ))
      (show (0 : ℝ) ∈ Ioo (-|s| - 1) (|s| + 1) from
        ⟨by linarith [abs_nonneg s], by linarith [abs_nonneg s]⟩)
      (fun u _ => by simpa [hv0] using hasDerivAt_const u (0 : ℂ × ℝ))
      ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩).symm
  refine ⟨S, fun s t => ψ (-s) t, hS, fun σ τ hσ hτ => hψ.isDiffeoPath hσ.neg hτ,
    fun t p => by simp [hψ.zero_apply], fun t ht s hs => isStarAt_image_iff.2 ⟨?_, ?_⟩,
    fun t ht => ⟨?_, fun q hq => ?_⟩, fun t ht => ⟨hzero t (-S), fun p hp => ?_⟩,
    fun e he heU s hs p hp => hround e he heU p hp s hs.1⟩
  · have e : frontier ((Φ t).trans (ψ (-s) t) '' unitBall) ∩ Prod.snd ⁻¹' {0} =
        ψ (-s) t '' (frontier (Φ t '' unitBall) ∩ Prod.snd ⁻¹' {0}) := by
      have hi : Injective ⇑(ψ (-s) t) := (ψ (-s) t).injective
      rw [image_inter hi, frontier_image_unitBall, frontier_image_unitBall, hfun]
      ext q
      obtain ⟨p, rfl⟩ : ∃ p, ψ (-s) t p = q := (ψ (-s) t).surjective q
      rw [mem_inter_iff, mem_inter_iff, hi.mem_set_image, hi.mem_set_image, mem_ofPred_eq,
        mem_ofPred_eq, mem_preimage, mem_preimage,
        mem_singleton_iff, mem_singleton_iff]
      beta_reduce
      rw [← hψ.add_apply, add_neg_cancel, hψ.zero_apply]
      refine and_congr_right fun hp => ?_
      rw [show (ψ (-s) t p).2 = _ from hheight t ht p hp.le s hs.1]
      simp [Real.exp_ne_zero]
    rw [e]
    exact (hstar t ht).1.image _ (ψ (-s) t).continuous.continuousOn
  · intro q hq hh
    rw [hfun] at hq
    obtain ⟨hqB, -, hpos⟩ := hback t ht s hs.1 q hq
    rw [show v (t, q) = ((v (t, q)).1, 0) + (v (t, q)).2 • ((0 : ℂ), (1 : ℝ)) by simp, map_add,
      map_smul, hh, zero_add, (hvB t ht q hqB).1] at hpos
    simpa using hpos
  · rw [hfun]
    simpa [hzero] using (neg_zero_and_outward (hstar t ht) (hplane t ht)).1
  · rw [hfun] at hq
    obtain ⟨hqB, hz, hpos⟩ := hback t ht S hS.le q hq
    suffices |q.2| ≤ δ by rwa [(hvB t ht q hqB).2 this] at hpos
    rw [hz, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact hR' t ht _ hq.le
  · refine ⟨v (t, p), (hvB t ht p hp).1, ?_⟩
    have hh : |(ψ (-S) t p).2| ≤ δ := by
      rw [show (ψ (-S) t p).2 = _ from hheight t ht p hp S hS.le, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      exact hR' t ht p hp
    rw [hψ.fderiv_field]
    exact (hvB t ht _ (hin t ht p hp S hS.le)).2 hh

end HandleCalculus.Gamma4

end

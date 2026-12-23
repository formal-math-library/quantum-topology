/-
Collars of the seams of the double of a map to the circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CollarMaps
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The seams of a double

The double of the complement of a fibre is glued along two seams, which are fibres of the angle of
the double.  A collar of the old fibre gives a collar of each of them.

## Main results

* `FurtherProofs.PropertyP.IsCollar.mfderiv_ne_zero`: a fibre with a collar is regular.
* `FurtherProofs.PropertyP.IsCollar.exists_isCollar_double`
* `FurtherProofs.PropertyP.IsCollar.exists_isCollar_double_neg`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {E : N → ℂ}
  {J : S × ℝ → N} {ρ r : ℝ}

/-- A fibre with a collar is regular. -/
theorem IsCollar.mfderiv_ne_zero (hJ : IsCollar E J ρ) (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E) {x : N}
    (hx : E x = 1) : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0 := fun h0 => by
  have hρ : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  obtain ⟨s, rfl⟩ : ∃ s, J (s, 0) = x := by
    simpa [hx, arg_one] using hJ.exists_eq x (by rw [hx, arg_one, abs_zero]; exact hJ.pos)
  have h1 : HasDerivAt (fun t : ℝ => exp (t * I)) (exp ((0 : ℝ) * I) * I) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp
  have hs : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => J (s, t)) 0 :=
    (hJ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) E (J (s, 0)) := hE.mdifferentiableAt (by simp)
  have h3 := (hd.hasMFDerivAt.comp (0 : ℝ) hs.hasMFDerivAt).congr_of_eventuallyEq
    (f₁ := fun t : ℝ => exp (t * I)) (by
      filter_upwards [isOpen_Ioo.mem_nhds hρ] with u hu
      exact (hJ.apply_eq s u hu).symm)
  rw [h0] at h3
  have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h3 h1.hasFDerivAt.hasMFDerivAt) (1 : ℝ)
  have h5 : (0 : ℂ) = (1 : ℝ) • (exp ((0 : ℝ) * I) * I) := h4
  exact I_ne_zero (by simpa using h5.symm)

variable [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 2) ∞ S] [Nonempty S]

/-- Both seams at once: they differ by the sign `σ`. -/
private theorem IsCollar.exists_isCollar_double_aux (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi)
    (H : IsFold 3 E r) (hr : Real.pi - ρ < r) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ∃ (c : S × ℝ → H.Double) (δ : ℝ), δ < Real.pi / 2 ∧
      IsCollar (fun y => -(σ * I) * H.angle y) c δ ∧
        ∀ s, ∀ t ∈ Ioo (-δ) δ, ∃ t' ∈ Ioo (-ρ) 0, H.proj (c (s, t)) = J (s, σ * t') := by
  have hr0 := H.mem_Ioo.1
  have hrπ := H.mem_Ioo.2
  have hσ1 : |σ| = 1 := (abs_eq zero_le_one).2 (sq_eq_one_iff.1 hσ)
  have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hk : -(σ * I : ℂ) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (by rintro h; simp [h] at hσC) I_ne_zero)
  have hq0 : 0 < (Real.pi - ρ) / r := div_pos (by linarith) hr0
  have hq1 : (Real.pi - ρ) / r < 1 := (div_lt_one hr0).2 hr
  set ε : ℝ := Real.arccos ((Real.pi - ρ) / r)
  have hε : 0 < ε := Real.arccos_pos.2 hq1
  have hεπ : ε < Real.pi / 2 := Real.arccos_lt_pi_div_two.2 hq0
  -- a function with small values that is the identity next to zero
  let b : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let τ : ℝ → ℝ := fun t => b t * t
  have hτ : ContDiff ℝ ∞ τ := b.contDiff.mul contDiff_id
  have hτε : ∀ t, |τ t| < ε := fun t => by
    rw [abs_mul, abs_of_nonneg b.nonneg]
    rcases lt_or_ge |t| ε with h | h
    · exact (mul_le_of_le_one_left (abs_nonneg t) b.le_one).trans_lt h
    · rw [b.zero_of_le_dist (by simpa using h), zero_mul]
      exact hε
  have hτ1 : ∀ t ∈ Ioo (-(ε / 2)) (ε / 2), τ t = t := fun t ht => by
    have h1 : b t = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact (abs_lt.2 ht).le)
    rw [show τ t = b t * t from rfl, h1, one_mul]
  have hcos : ∀ t, r * Real.cos (τ t) - Real.pi ∈ Ioo (-ρ) 0 := fun t => by
    have h1 : (Real.pi - ρ) / r < Real.cos (τ t) := by
      rw [← Real.cos_arccos (by linarith) hq1.le, ← Real.cos_abs (τ t)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (abs_nonneg _) hεπ.le (hτε t)
    rw [div_lt_iff₀ hr0] at h1
    exact ⟨by linarith, by nlinarith [Real.cos_le_one (τ t)]⟩
  have hJρ : ∀ t, σ * (r * Real.cos (τ t) - Real.pi) ∈ Ioo (-ρ) ρ := fun t => abs_lt.1 (by
    rw [abs_mul, hσ1, one_mul]
    exact abs_lt.2 ⟨(hcos t).1, (hcos t).2.trans hJ.pos⟩)
  have hexp : exp (σ * Real.pi * I) = -1 := by
    rcases sq_eq_one_iff.1 hσ with rfl | rfl
    · rw [ofReal_one, one_mul, exp_pi_mul_I]
    · rw [ofReal_neg, ofReal_one, neg_one_mul, neg_mul, exp_neg, exp_pi_mul_I, inv_neg, inv_one]
  have harg : ∀ s t, arg (-E (J (s, σ * (r * Real.cos (τ t) - Real.pi)))) =
      σ * (r * Real.cos (τ t)) := fun s t => by
    have h1 := abs_lt.1 (show |σ * (r * Real.cos (τ t))| < Real.pi by
      rw [abs_mul, hσ1, one_mul, abs_lt]
      exact ⟨by linarith [(hcos t).1], by linarith [(hcos t).2]⟩)
    rw [hJ.apply_eq s _ (hJρ t), ← neg_one_mul, ← hexp, ← exp_add,
      show (σ * Real.pi * I + (σ * (r * Real.cos (τ t) - Real.pi) : ℝ) * I : ℂ) =
        (σ * (r * Real.cos (τ t)) : ℝ) * I by push_cast; ring, arg_exp_mul_I, toIocMod_eq_self]
    exact ⟨h1.1, by linarith [h1.2]⟩
  let c : S × ℝ → H.Double := fun p =>
    H.pointOf (J (p.1, σ * (r * Real.cos (τ p.2) - Real.pi))) (-(σ * (r * Real.sin (τ p.2)))) (by
      rw [harg]
      linear_combination r ^ 2 * hσ + σ ^ 2 * r ^ 2 * Real.sin_sq_add_cos_sq (τ p.2))
  have hang : ∀ s, ∀ t, -(σ * I) * H.angle (c (s, t)) = exp (τ t * I) := fun s t => by
    have h1 : H.angle (c (s, t)) =
        (-(σ * Real.sin (τ t)) : ℝ) + (σ * Real.cos (τ t) : ℝ) * I := by
      rw [← mk_eq_add_mul_I]
      refine Complex.ext ?_ ((congrArg (· / r) (harg s t)).trans ?_)
      · change -(σ * (r * Real.sin (τ t))) / r = -(σ * Real.sin (τ t))
        field_simp
      · field_simp
    rw [h1, exp_mul_I]
    push_cast
    linear_combination (cos (τ t) + sin (τ t) * I) * hσC - σ ^ 2 * cos (τ t) * I_sq
  have hc : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c := by
    have h1 : ContDiff ℝ ∞ fun t => σ * (r * Real.cos (τ t) - Real.pi) :=
      contDiff_const.mul ((contDiff_const.mul (Real.contDiff_cos.comp hτ)).sub contDiff_const)
    have h2 : ContDiff ℝ ∞ fun t => -(σ * (r * Real.sin (τ t))) :=
      (contDiff_const.mul (contDiff_const.mul (Real.contDiff_sin.comp hτ))).neg
    exact contMDiffOn_univ.1 (H.regularZero.contMDiffOn_iff_comp.2
      ⟨(hJ.contMDiff.comp (contMDiff_fst.prodMk (h1.contMDiff.comp contMDiff_snd))).contMDiffOn,
        (h2.contMDiff.comp contMDiff_snd).contMDiffOn⟩)
  have hπ : ∀ {t}, t ∈ Ioo (-(ε / 2)) (ε / 2) → arg (exp (t * I)) = t := fun ht => by
    rw [arg_exp_mul_I, toIocMod_eq_self]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hct : ∀ s, ∀ t ∈ Ioo (-(ε / 2)) (ε / 2), arg (-(σ * I) * H.angle (c (s, t))) = t :=
    fun s t ht => by rw [hang, hτ1 t ht, hπ ht]
  obtain ⟨q, hqJ, hq⟩ := hJ.exists_projection hρ.le
  have hqc : ∀ s t, q (H.proj (c (s, t))) = s := fun s t => hqJ s _ (hJρ t)
  refine ⟨c, ε / 2, by linarith, ⟨half_pos hε, hc, fun p hp p' hp' h => ?_, fun s t ht => ?_,
    fun s t ht => ?_, fun x hx => ?_⟩, fun s t _ => ⟨_, hcos t, rfl⟩⟩
  · exact Prod.ext ((hqc _ _).symm.trans ((congrArg (q ∘ H.proj) h).trans (hqc _ _)))
      ((hct _ _ hp.2).symm.trans
        ((congrArg (fun y => arg (-(σ * I) * H.angle y)) h).trans (hct _ _ hp'.2)))
  · refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun p => hc p) ?_
    let G : H.Double → S × ℝ := fun y => (q (H.proj y), arg (-(σ * I) * H.angle y))
    have hslit : -(σ * I) * H.angle (c (s, t)) ∈ slitPlane := by
      rw [hang, hτ1 t ht]
      exact Or.inl (by
        rw [exp_ofReal_mul_I_re]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hG : ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ G (c (s, t)) := by
      refine ContMDiffAt.prodMk ((hq (H.proj (c (s, t))) ?_).2.comp _
        (H.regularZero.contMDiff_proj _)) ?_
      · exact (congrArg abs (hJ.arg_apply hρ.le s (hJρ t))).trans_lt (abs_lt.2 (hJρ t))
      · exact ((Manifold.contDiffAt_arg hslit).comp (H.angle (c (s, t)))
          (contDiffAt_const.mul contDiffAt_id)).contMDiffAt.comp _ (H.contMDiff_angle _)
    have h1 : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G ∘ c) (s, t)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) := by
      refine (hasMFDerivAt_id (s, t)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)]
        with p hp
      exact Prod.ext (hqc _ _) (hct _ _ hp)
    have h2 := (hG.mdifferentiableAt (by simp)).hasMFDerivAt.comp (s, t)
      ((hc (s, t)).mdifferentiableAt (by simp)).hasMFDerivAt
    let A : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) c (s, t)
    have hA : Injective A := LeftInverse.injective (g := mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) G
      (c (s, t))) fun v => DFunLike.congr_fun (hasMFDerivAt_unique h2 h1) v
    exact ⟨hA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
      (by simp)).1 hA⟩
  · rw [hang, hτ1 t ht]
  · set t : ℝ := arg (-(σ * I) * H.angle x)
    have h1 : H.angle x = H.angle (c (q (H.proj x), t)) := by
      refine mul_left_cancel₀ hk ?_
      have h2 := norm_mul_exp_arg_mul_I (-(σ * I) * H.angle x)
      rw [norm_mul, H.norm_angle, norm_neg, norm_mul, norm_I, norm_real, Real.norm_eq_abs, hσ1,
        one_mul, one_mul, ofReal_one, one_mul] at h2
      rw [hang, hτ1 t (abs_lt.1 hx), h2]
    have h3 : arg (E (H.proj x)) = σ * (r * Real.cos (τ t) - Real.pi) := by
      rw [H.apply_proj, h1, ← H.apply_proj]
      exact hJ.arg_apply hρ.le _ (hJρ t)
    obtain ⟨s, hs⟩ := hJ.exists_eq (H.proj x) (h3 ▸ abs_lt.2 (hJρ t))
    exact ⟨s, H.regularZero.ext_double ((congrArg (fun u => J (s, u)) h3).symm.trans hs)
      ((div_left_inj' hr0.ne').1 (congrArg re h1)).symm⟩

/-- **The collar of a seam.** It lies over one side of the collar of the fibre. -/
theorem IsCollar.exists_isCollar_double (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi)
    (H : IsFold 3 E r) (hr : Real.pi - ρ < r) :
    ∃ (c : S × ℝ → H.Double) (δ : ℝ), δ < Real.pi / 2 ∧
      IsCollar (fun y => -I * H.angle y) c δ ∧
        ∀ s, ∀ t ∈ Ioo (-δ) δ, ∃ t' ∈ Ioo (-ρ) 0, H.proj (c (s, t)) = J (s, t') := by
  simpa using hJ.exists_isCollar_double_aux hρ H hr (one_pow 2)

/-- **The collar of the other seam.** It lies over the other side of the collar of the fibre. -/
theorem IsCollar.exists_isCollar_double_neg (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi)
    (H : IsFold 3 E r) (hr : Real.pi - ρ < r) :
    ∃ (c : S × ℝ → H.Double) (δ : ℝ), δ < Real.pi / 2 ∧
      IsCollar (fun y => I * H.angle y) c δ ∧
        ∀ s, ∀ t ∈ Ioo (-δ) δ, ∃ t' ∈ Ioo 0 ρ, H.proj (c (s, t)) = J (s, t') := by
  obtain ⟨c, δ, hδ, hc, hp⟩ := hJ.exists_isCollar_double_aux hρ H hr (σ := -1) (by norm_num)
  refine ⟨c, δ, hδ, by simpa using hc, fun s t ht => ?_⟩
  obtain ⟨t', ht', h⟩ := hp s t ht
  exact ⟨-t', ⟨neg_pos.2 ht'.2, neg_lt.1 ht'.1⟩, h.trans (by rw [neg_one_mul])⟩

end FurtherProofs.PropertyP

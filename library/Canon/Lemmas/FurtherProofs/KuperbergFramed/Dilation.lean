/-
Isotopies which stretch a ball in a chart.
-/
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ExtendConstant
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Shrink

/-!
# Stretching a ball in a chart

An injective chart, defined on the whole space, carries isotopies which move the points along their
rays and stretch the unit ball by all factors up to a given one.

## Main definitions

* `FurtherProofs.KuperbergFramed.IsDilation`: the isotopies.

## Main results

* `FurtherProofs.KuperbergFramed.exists_isDilation`: they exist.
* `FurtherProofs.KuperbergFramed.exists_dilationTime`: the times at which the points around the
  ball of radius `1 / 2` are reached from this ball.
-/

open Set Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {χ : EuclideanSpace ℝ (Fin 3) → M} {r : ℝ}

/-- An isotopy which moves the points of the chart along their rays, and stretches the unit ball at
the time `t` by the factor `1 + t ^ 2 * (r - 1)`. -/
structure IsDilation (χ : EuclideanSpace ℝ (Fin 3) → M) (r : ℝ) (Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Φ p.1 p.2
  zero (x : M) : Φ 0 x = x
  eq_self (t : ℝ) {x : M} (hx : x ∉ χ '' closedBall 0 (r + 1)) : Φ t x = x
  ray (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ∃ a : ℝ, 0 < a ∧ Φ t (χ q) = χ (a • q)
  apply_eq {t : ℝ} (ht : t ∈ Icc 0 1) {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ ≤ 1) :
    Φ t (χ q) = χ ((1 + t ^ 2 * (r - 1)) • q)

/-- **A ball in a chart can be stretched.** -/
theorem exists_isDilation [T2Space M] [IsManifold (𝓡 3) ∞ M]
    (hχ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ) (hinj : Function.Injective χ) (hr : 1 ≤ r) :
    ∃ Φ, IsDilation χ r Φ := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hsq : r ^ 2 < (r + 1) ^ 2 := pow_lt_pow_left₀ (lt_add_one r) hr0.le two_ne_zero
  have hinv := Function.leftInverse_invFun hinj
  have h1 (t : ℝ) : 1 ≤ 1 + t ^ 2 * (r - 1) :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg t) (sub_nonneg.2 hr))
  set w : ℝ → ℝ := fun t => (1 + t ^ 2 * (r - 1))⁻¹
  have hw (t : ℝ) : 0 < w t := inv_pos.2 (zero_lt_one.trans_le (h1 t))
  have hw1 (t : ℝ) : w t ≤ 1 := inv_le_one_of_one_le₀ (h1 t)
  have hws : ContDiff ℝ ∞ w := by
    have h2 : ContDiff ℝ ∞ fun t : ℝ => 1 + t ^ 2 * (r - 1) := by fun_prop
    exact h2.inv fun t => (zero_lt_one.trans_le (h1 t)).ne'
  set f : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
    PlaneIsotopy.radialFactor (w q.1) r (r + 1) 1 (‖q.2‖ ^ 2) • q.2
  have hf : ContDiff ℝ ∞ f := by
    have h2 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => w q.1 := hws.comp contDiff_fst
    have h3 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => ‖q.2‖ ^ 2 :=
      (contDiff_norm_sq ℝ).comp contDiff_snd
    have h4 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => Real.smoothTransition
        ((‖q.2‖ ^ 2 - r ^ 2) / ((r + 1) ^ 2 - r ^ 2)) :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp ((h3.sub contDiff_const).div_const _)
    have h5 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
        PlaneIsotopy.radialFactor (w q.1) r (r + 1) 1 (‖q.2‖ ^ 2) :=
      (contDiff_const.sub (contDiff_const.mul (contDiff_const.sub h2))).add
        ((contDiff_const.mul (contDiff_const.sub h2)).mul h4)
    exact h5.smul contDiff_snd
  have hid (t : ℝ) (q) (hq : q ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (r + 1)) :
      f (t, q) = q := by
    rw [mem_closedBall_zero_iff, not_le] at hq
    simp only [f]
    rw [PlaneIsotopy.radialFactor_of_le hsq 1 (pow_le_pow_left₀ (by linarith) hq.le 2), one_smul]
  have hsurj (t : ℝ) : Function.Surjective fun q => f (t, q) :=
    PlaneIsotopy.radial_surjective (hw t) (PlaneIsotopy.continuous_radialFactor _ _ _ 1)
      (PlaneIsotopy.le_radialFactor (hw1 t) 1)
  obtain ⟨Ψ, hΨ, hΨf⟩ := exists_diffeomorph_implant (I := 𝓡 3) (V := ℝ) (g := Function.invFun χ)
    hχ.contMDiff hχ.isOpen_range hinv
    (fun x hx => contMDiffAt_invFun_of_isLocalDiffeomorph hχ hinj hx)
    (isCompact_closedBall 0 (r + 1)) hf hid fun t => by
      have hs : ContDiff ℝ ∞ fun q => f (t, q) := hf.comp (contDiff_const.prodMk contDiff_id)
      have hb : Function.Bijective fun q => f (t, q) :=
        ⟨PlaneIsotopy.radial_injective (hw t) (PlaneIsotopy.monotone_radialFactor (hw1 t) hsq 1)
          (PlaneIsotopy.le_radialFactor (hw1 t) 1), hsurj t⟩
      exact ⟨_, PlaneIsotopy.contDiff_symm_of_bijective hs hb fun x =>
        PlaneIsotopy.exists_equiv_hasFDerivAt_of_le (hw t)
          (hs.differentiable (by simp) x).hasFDerivAt fun y z =>
            PlaneIsotopy.le_norm_radial_sub (PlaneIsotopy.monotone_radialFactor (hw1 t) hsq 1)
              (PlaneIsotopy.le_radialFactor (hw1 t) 1) z y,
        (Equiv.ofBijective _ hb).symm_apply_apply, (Equiv.ofBijective _ hb).apply_symm_apply⟩
  have hχf (t : ℝ) (q) : Ψ t (χ q) = χ (f (t, q)) := by rw [hΨf, implant_apply hinv]
  have hsymm {t : ℝ} {x y : M} (h : Ψ t x = y) : (Ψ t).symm y = x := by
    rw [← h, Diffeomorph.symm_apply_apply]
  refine ⟨fun t => (Ψ t).symm, fun q =>
    contMDiffAt_symm_family hΨ BoundarylessManifold.isInteriorPoint, fun x => hsymm ?_,
    fun t x hx => hsymm (by rw [hΨf, implant_of_notMem_image hinv (hid t) hx]), fun t q => ?_,
    fun {t} ht {q} hq => hsymm ?_⟩
  · by_cases hx : x ∈ range χ
    · obtain ⟨q, rfl⟩ := hx
      rw [hχf]
      simp [f, w, PlaneIsotopy.radialFactor]
    · rw [hΨf, implant_of_notMem _ hx]
  · obtain ⟨q', rfl⟩ := hsurj t q
    have h2 := (hw t).trans_le (PlaneIsotopy.le_radialFactor (r := r) (R := r + 1) (hw1 t) 1
      (‖q'‖ ^ 2))
    exact ⟨_, inv_pos.2 h2, hsymm ((hχf t _).trans (congrArg χ (congrArg (fun v => f (t, v))
      (inv_smul_smul₀ h2.ne' q'))))⟩
  · have h2 : 1 + t ^ 2 * (r - 1) ≤ r := by
      linarith [mul_le_of_le_one_left (sub_nonneg.2 hr) (pow_le_one₀ (n := 2) ht.1 ht.2)]
    have h3 : ‖(1 + t ^ 2 * (r - 1)) • q‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (h1 t))]
      exact (mul_le_of_le_one_right (zero_le_one.trans (h1 t)) hq).trans h2
    rw [hχf]
    simp only [f]
    rw [PlaneIsotopy.radialFactor_one_of_le hsq (pow_le_pow_left₀ (norm_nonneg _) h3 2),
      inv_smul_smul₀ (zero_lt_one.trans_le (h1 t)).ne']

/-- **The times at which the points around the ball of radius `1 / 2` are reached from this ball**
when it is stretched. -/
theorem exists_dilationTime [T2Space M] (hχ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ)
    (hinj : Function.Injective χ) (hr : 1 < r) : ∃ T : M → unitInterval, Continuous T ∧
      (∀ q, ‖q‖ ≤ 1 / 2 → T (χ q) = 0) ∧ ∀ p, T p ≠ 1 → ∃ q, χ q = p ∧ 2 * ‖q‖ < r ∧
        2 * ‖q‖ ≤ 1 + (T p : ℝ) ^ 2 * (r - 1) := by
  have hr0 : 0 < r - 1 := sub_pos.2 hr
  set f : EuclideanSpace ℝ (Fin 3) → unitInterval := fun q =>
    projIcc 0 1 zero_le_one √((2 * ‖q‖ - 1) / (r - 1))
  have h1 (q) (hq : f q ≠ 1) : 2 * ‖q‖ < r := by
    by_contra! h
    refine hq (projIcc_of_right_le _ (Real.one_le_sqrt.2 ?_))
    rw [one_le_div hr0]
    linarith
  have he : Topology.IsOpenEmbedding χ :=
    .of_continuous_injective_isOpenMap hχ.contMDiff.continuous hinj hχ.isOpenMap
  have hf : Continuous f := continuous_projIcc.comp (by fun_prop)
  refine ⟨Function.extend χ f fun _ => 1, continuous_extend_const he hf
    (isCompact_closedBall 0 r) fun q hq => ?_, fun q hq => ?_, fun p hp => ?_⟩
  · by_contra h
    rw [mem_closedBall_zero_iff, not_le] at hq
    linarith [h1 q h]
  · rw [hinj.extend_apply]
    refine projIcc_of_le_left _ (Real.sqrt_eq_zero_of_nonpos ?_).le
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hr0.le
  · obtain ⟨q, rfl⟩ : p ∈ range χ := by
      by_contra h
      exact hp (Function.extend_apply' _ _ _ h)
    rw [hinj.extend_apply] at hp ⊢
    refine ⟨q, rfl, h1 q hp, ?_⟩
    rcases le_total (2 * ‖q‖) 1 with h2 | h2
    · exact h2.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hr0.le))
    · have h3 : 0 ≤ (2 * ‖q‖ - 1) / (r - 1) := div_nonneg (by linarith) hr0.le
      have h4 : √((2 * ‖q‖ - 1) / (r - 1)) ≤ 1 := by
        rw [Real.sqrt_le_one, div_le_one hr0]
        linarith [h1 q hp]
      simp only [f]
      rw [projIcc_of_mem _ ⟨Real.sqrt_nonneg _, h4⟩, Real.sq_sqrt h3, div_mul_cancel₀ _ hr0.ne']
      linarith

end FurtherProofs.KuperbergFramed

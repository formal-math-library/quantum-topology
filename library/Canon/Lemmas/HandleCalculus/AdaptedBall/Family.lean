/-
Compactly supported isotopies of a product with the plane which keep the three sectors.
-/
import Canon.Lemmas.HandleCalculus.AdaptedBall.Rays
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.PlaneIsotopy.Bijective

/-!
# Isotopies that keep the three sectors

The displacements that satisfy the criterion of `Rays` may be cut off without spoiling it.  So a
small displacement which vanishes at the origin gives an isotopy with small support whose end is
the displaced identity near the origin.

## Main results

* `HandleCalculus.IsSectorFamily`: supported isotopies all whose stages keep the sectors.
* `HandleCalculus.IsSectorFamily.exists_id_add`: the isotopy of a small displacement.
* `HandleCalculus.exists_sectorFamily_of_small`: cutting off at any scale.
* `HandleCalculus.exists_sectorFamily_translation`: small moves of the origin along `V`.
-/

open Set Function Metric Filter Manifold
open scoped NNReal Topology ContDiff Manifold

noncomputable section

namespace HandleCalculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A compactly supported isotopy of `V × ℝ²` all whose stages keep the three sectors. -/
def IsSectorFamily (O : Set (V × EuclideanSpace ℝ (Fin 2)))
    (Θ : ℝ → V × EuclideanSpace ℝ (Fin 2) → V × EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsSupportedFamily O Θ ∧ ∀ t, KeepsSectors (Θ t)

namespace IsSectorFamily

variable {O O' : Set (V × EuclideanSpace ℝ (Fin 2))}
  {Θ Θ₁ Θ₂ : ℝ → V × EuclideanSpace ℝ (Fin 2) → V × EuclideanSpace ℝ (Fin 2)}

/-- The constant family. -/
theorem refl (O : Set (V × EuclideanSpace ℝ (Fin 2))) : IsSectorFamily O fun _ x => x :=
  ⟨IsSupportedFamily.refl O, fun _ _ _ => Iff.rfl⟩

/-- A family supported in a set is supported in every larger one. -/
theorem mono (h : IsSectorFamily O Θ) (hO : O ⊆ O') : IsSectorFamily O' Θ :=
  ⟨h.1.mono hO, h.2⟩

/-- The families compose stage by stage. -/
theorem comp (h₂ : IsSectorFamily O Θ₂) (h₁ : IsSectorFamily O Θ₁) :
    IsSectorFamily O fun t x => Θ₂ t (Θ₁ t x) :=
  ⟨h₂.1.comp h₁.1, fun t c p => (h₂.2 t c _).trans (h₁.2 t c p)⟩

/-- The inverse stages form such a family. -/
theorem exists_inverse (h : IsSectorFamily O Θ) :
    ∃ Θ', IsSectorFamily O Θ' ∧ ∀ t x, Θ' t (Θ t x) = x ∧ Θ t (Θ' t x) = x := by
  obtain ⟨Θ', h1, h2⟩ := h.1.exists_inverse
  refine ⟨Θ', ⟨h1, fun t c p => ?_⟩, h2⟩
  conv_rhs => rw [← (h2 t p).2]
  exact (h.2 t c _).symm

variable [FiniteDimensional ℝ V]

/-- A small displacement with compact support which keeps the rays is the end of such a family,
and the family stays inside the support. -/
theorem exists_id_add {g : V × EuclideanSpace ℝ (Fin 2) → V × EuclideanSpace ℝ (Fin 2)}
    (hg : ContDiff ℝ ∞ g) {C : Set (V × EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C)
    (hCO : C ⊆ O) (hC0 : ∀ p ∉ C, g p = 0) {K : ℝ≥0} (hK : K ≤ 1 / 2)
    (hd : ∀ p, ‖fderiv ℝ g p‖₊ ≤ K) (hr : KeepsRays g) :
    ∃ Θ, IsSectorFamily O Θ ∧ ∀ p, Θ 1 p = p + g p := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ∀ t, τ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hlip : ∀ t, LipschitzWith K (τ t • g) := fun t =>
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [Pi.smul_apply, Pi.smul_apply, dist_smul₀, Real.norm_of_nonneg (hτ t).1]
      exact (mul_le_of_le_one_left dist_nonneg (hτ t).2).trans
        ((lipschitzWith_of_nnnorm_fderiv_le (hg.differentiable (by simp)) hd).dist_le_mul a b)
  have hdiff : ∀ t, Differentiable ℝ (τ t • g) := fun t =>
    (hg.differentiable (by simp)).const_smul (τ t)
  have hK1 : K < 1 := hK.trans_lt (by norm_num)
  let h : ℝ → V × EuclideanSpace ℝ (Fin 2) → V × EuclideanSpace ℝ (Fin 2) :=
    fun t p => p + τ t • g p
  have hh : ContDiff ℝ ∞ (uncurry h) :=
    contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      (hg.comp contDiff_snd))
  have hbij : ∀ t, Bijective (h t) := fun t => by
    obtain ⟨J, -, h1, h2⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (by simp)
      (hg.const_smul (τ t)) hK1 fun p => by
        rw [fderiv_fun_const_smul (hg.differentiable (by simp) p), nnnorm_smul]
        refine (mul_le_of_le_one_left (by positivity) ?_).trans (hd p)
        rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one, Real.norm_of_nonneg (hτ t).1]
        exact (hτ t).2
    exact bijective_iff_has_inverse.2 ⟨J, h1, h2⟩
  obtain ⟨G, hG⟩ := PlaneIsotopy.exists_isotopy_of_bijective hh hbij fun t x =>
    PlaneIsotopy.exists_equiv_hasFDerivAt_id_add hK1 (hlip t) (hdiff t) x
  have hGinv : ContDiff ℝ ∞ fun q : ℝ × V × EuclideanSpace ℝ (Fin 2) => (G.symm q).2 := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V × EuclideanSpace ℝ (Fin 2)))
        𝓘(ℝ, V × EuclideanSpace ℝ (Fin 2)) ∞ fun q => (G.symm q).2 :=
      contMDiff_snd.comp G.symm.contMDiff
    have h : ∀ k : ℝ × V × EuclideanSpace ℝ (Fin 2) → V × EuclideanSpace ℝ (Fin 2),
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V × EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, V × EuclideanSpace ℝ (Fin 2)) ∞ k → ContDiff ℝ ∞ k := fun k hk => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hk
      exact hk.contDiff
    exact h _ h1
  have hl : ∀ t x, (G.symm (t, h t x)).2 = x := fun t x => by
    rw [← hG, G.symm_apply_apply]
  have hr' : ∀ t x, h t (G.symm (t, x)).2 = x := fun t x => by
    obtain ⟨z, rfl⟩ := (hbij t).2 x
    rw [hl]
  refine ⟨h, ⟨⟨hh, fun x => ?_, ⟨fun t x => (G.symm (t, x)).2, hGinv, fun t x => ⟨hl t x, hr' t x⟩⟩,
    C, hC, hCO, fun t x hx => ?_⟩, fun t => keepsSectors_id_add (hr.smul (τ t)) (hlip t) hK⟩,
    fun p => ?_⟩
  · simp [h, τ, Real.smoothTransition.zero]
  · simp [h, hC0 x hx]
  · simp [h, τ, Real.smoothTransition.one]

end IsSectorFamily

variable [FiniteDimensional ℝ V]

/-- A fixed cut-off at the origin, of every scale: the derivative is bounded by a multiple of the
inverse of the radius. -/
theorem exists_cutoff_scale :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R > 0, ∃ (χ : V × EuclideanSpace ℝ (Fin 2) → ℝ)
      (C : Set (V × EuclideanSpace ℝ (Fin 2))), ContDiff ℝ ∞ χ ∧ IsCompact C ∧ C ⊆ ball 0 R ∧
      (∀ p ∉ C, χ p = 0) ∧ (∀ p, χ p ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ p in 𝓝 0, χ p = 1) ∧
      ∀ p, ‖fderiv ℝ χ p‖ ≤ M / R := by
  obtain ⟨χ, hχ, hχI, hχ1, C, hC, hCU, hC0⟩ := exists_contDiff_eq_one_near
    (isCompact_singleton (x := (0 : V × EuclideanSpace ℝ (Fin 2)))) isOpen_ball
    (singleton_subset_iff.2 (mem_ball_self (zero_lt_one' ℝ)))
  rw [nhdsSet_singleton] at hχ1
  obtain ⟨M, hM⟩ := (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((HasCompactSupport.intro hC hC0).fderiv ℝ)
  refine ⟨M, (norm_nonneg _).trans (hM 0), fun R hR =>
    ⟨fun p => χ (R⁻¹ • p), (fun p => R • p) '' C, hχ.comp (contDiff_const_smul _),
      hC.image (by fun_prop), ?_, fun p hp => hC0 _ fun h => hp ⟨_, h, smul_inv_smul₀ hR.ne' p⟩,
      fun p => hχI _, ?_, fun p => ?_⟩⟩
  · rintro _ ⟨q, hq, rfl⟩
    have hq' := mem_ball_zero_iff.1 (hCU hq)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]
    nlinarith
  · have h : Tendsto (fun q : V × EuclideanSpace ℝ (Fin 2) => R⁻¹ • q) (𝓝 0) (𝓝 0) := by
      exact (continuous_id.const_smul (R⁻¹ : ℝ)).tendsto' 0 0 (by simp)
    exact h.eventually hχ1
  · have hlin : HasFDerivAt (fun q : V × EuclideanSpace ℝ (Fin 2) => R⁻¹ • q)
        (R⁻¹ • ContinuousLinearMap.id ℝ (V × EuclideanSpace ℝ (Fin 2))) p :=
      (hasFDerivAt_id p).const_smul R⁻¹
    have hc : HasFDerivAt (fun q => χ (R⁻¹ • q))
        ((fderiv ℝ χ (R⁻¹ • p)).comp
          (R⁻¹ • ContinuousLinearMap.id ℝ (V × EuclideanSpace ℝ (Fin 2)))) p :=
      (hχ.differentiable (by simp) (R⁻¹ • p)).hasFDerivAt.comp p hlin
    rw [hc.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), div_eq_mul_inv]
    exact mul_le_mul (hM _) (mul_le_of_le_one_right (inv_nonneg.2 hR.le)
      ContinuousLinearMap.norm_id_le) (by positivity) ((norm_nonneg _).trans (hM 0))

/-- **Cutting off at any scale.**  A displacement which vanishes at the origin, keeps the rays
and has small derivative on a ball is, near the origin, the end of an isotopy supported in that
ball which keeps the sectors.  The bound does not depend on the radius. -/
theorem exists_sectorFamily_of_small :
    ∃ η > 0, ∀ (R : ℝ) (W : Set (V × EuclideanSpace ℝ (Fin 2)))
      (g : V × EuclideanSpace ℝ (Fin 2) → V × EuclideanSpace ℝ (Fin 2)), 0 < R → IsOpen W →
      ball 0 R ⊆ W → ContDiffOn ℝ ∞ g W → g 0 = 0 →
      (∀ p ∈ ball (0 : V × EuclideanSpace ℝ (Fin 2)) R, ‖fderiv ℝ g p‖ ≤ η) →
      (∀ p ∈ W, ∀ c, p.2 ∈ Trisection.sector (c + 2) ∩ Trisection.sector c →
        ∃ a : ℝ, (g p).2 = a • p.2) →
      ∃ Θ, IsSectorFamily (ball 0 R) Θ ∧ Θ 1 =ᶠ[𝓝 0] fun p => p + g p := by
  obtain ⟨M, hM, hcut⟩ := exists_cutoff_scale (V := V)
  refine ⟨1 / (2 * (1 + M)), by positivity, fun R W g hR hW hRW hg hg0 hd hr => ?_⟩
  obtain ⟨χ, C, hχ, hC, hCR, hC0, hχI, hχ1, hdχ⟩ := hcut R hR
  classical
  let u : V × EuclideanSpace ℝ (Fin 2) → V × EuclideanSpace ℝ (Fin 2) :=
    fun p => if p ∈ W then χ p • g p else 0
  have hloc : ∀ p ∈ ball (0 : V × EuclideanSpace ℝ (Fin 2)) R, u =ᶠ[𝓝 p] fun q => χ q • g q :=
    fun p hp => by
      filter_upwards [hW.mem_nhds (hRW hp)] with q hq using if_pos hq
  have hout : ∀ p ∉ C, u p = 0 := fun p hp => by
    simp only [u]
    split_ifs
    · rw [hC0 p hp, zero_smul]
    · rfl
  have hnear : ∀ p ∉ C, u =ᶠ[𝓝 p] fun _ => 0 := fun p hp => by
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hp] with q hq using hout q hq
  have hu : ContDiff ℝ ∞ u := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : p ∈ C
    · exact (hχ.contDiffAt.smul (hg.contDiffAt (hW.mem_nhds (hRW (hCR hp))))).congr_of_eventuallyEq
        (hloc p (hCR hp))
    · exact (contDiffAt_const (c := (0 : V × EuclideanSpace ℝ (Fin 2)))).congr_of_eventuallyEq
        (hnear p hp)
  have hgd : ∀ p ∈ ball (0 : V × EuclideanSpace ℝ (Fin 2)) R, DifferentiableAt ℝ g p :=
    fun p hp => (hg.contDiffAt (hW.mem_nhds (hRW hp))).differentiableAt (by simp)
  have hbound : ∀ p, ‖fderiv ℝ u p‖ ≤ 1 / 2 := by
    intro p
    by_cases hp : p ∈ C
    · have hpR := hCR hp
      have hn : ‖g p‖ ≤ 1 / (2 * (1 + M)) * R := by
        have h := (convex_ball (0 : V × EuclideanSpace ℝ (Fin 2)) R).norm_image_sub_le_of_norm_fderiv_le
          hgd hd (mem_ball_self hR) hpR
        rw [hg0, sub_zero, sub_zero] at h
        exact h.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hpR).le (by positivity))
      rw [(hloc p hpR).fderiv_eq, fderiv_fun_smul (hχ.differentiable (by simp) p) (hgd p hpR)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_of_nonneg (hχI p).1]
      calc χ p * ‖fderiv ℝ g p‖ + ‖fderiv ℝ χ p‖ * ‖g p‖
          ≤ 1 * (1 / (2 * (1 + M))) + M / R * (1 / (2 * (1 + M)) * R) :=
            add_le_add (mul_le_mul (hχI p).2 (hd p hpR) (norm_nonneg _) zero_le_one)
              (mul_le_mul (hdχ p) hn (norm_nonneg _) (by positivity))
        _ = 1 / 2 := by field_simp
    · rw [(hnear p hp).fderiv_eq, fderiv_fun_const]
      simp
  have hrays : KeepsRays u := fun p c hp => by
    simp only [u]
    split_ifs with hpW
    · obtain ⟨a, ha⟩ := hr p hpW c hp
      exact ⟨χ p * a, by simp [ha, mul_smul]⟩
    · exact ⟨0, by simp⟩
  obtain ⟨Θ, hΘ, h1⟩ := IsSectorFamily.exists_id_add hu hC hCR hout (le_refl (1 / 2))
    (fun p => by rw [← NNReal.coe_le_coe, coe_nnnorm]; push_cast; exact hbound p) hrays
  refine ⟨Θ, hΘ, ?_⟩
  filter_upwards [hχ1, hloc 0 (mem_ball_self hR)] with p hp hp'
  rw [h1, hp', hp, one_smul]

/-- Every nearby point of `V × 0` is the image of the origin under the end of an isotopy with
small support which keeps the sectors. -/
theorem exists_sectorFamily_translation {R : ℝ} (hR : 0 < R) :
    ∃ δ > 0, ∀ v : V, ‖v‖ ≤ δ → ∃ Θ, IsSectorFamily (ball 0 R) Θ ∧ Θ 1 0 = (v, 0) := by
  obtain ⟨M, hM, hcut⟩ := exists_cutoff_scale (V := V)
  obtain ⟨χ, C, hχ, hC, hCR, hC0, -, hχ1, hdχ⟩ := hcut R hR
  refine ⟨R / (2 * (1 + M)), by positivity, fun v hv => ?_⟩
  have hd : ∀ p, ‖fderiv ℝ (fun q => χ q • ((v, 0) : V × EuclideanSpace ℝ (Fin 2))) p‖₊ ≤ 1 / 2 := by
    intro p
    rw [← NNReal.coe_le_coe, coe_nnnorm, fderiv_smul_const (hχ.differentiable (by simp) p),
      ContinuousLinearMap.norm_smulRight_apply]
    push_cast
    calc ‖fderiv ℝ χ p‖ * ‖((v, 0) : V × EuclideanSpace ℝ (Fin 2))‖
        ≤ M / R * (R / (2 * (1 + M))) :=
          mul_le_mul (hdχ p) (by simpa [Prod.norm_def] using hv) (norm_nonneg _) (by positivity)
      _ ≤ 1 / 2 := by
          field_simp
          linarith
  obtain ⟨Θ, hΘ, h1⟩ := IsSectorFamily.exists_id_add
    (g := fun q => χ q • ((v, 0) : V × EuclideanSpace ℝ (Fin 2))) (hχ.smul contDiff_const) hC hCR
    (fun p hp => by simp [hC0 p hp]) (le_refl (1 / 2)) hd fun p c _ => ⟨0, by simp⟩
  exact ⟨Θ, hΘ, by rw [h1, hχ1.self_of_nhds]; simp⟩

end HandleCalculus

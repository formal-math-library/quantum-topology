/-
Extension of a germ along a compact part of the three-sphere to a diffeomorphism of `ℝ⁴`.
-/
import Canon.Lemmas.Knot.SliceLevel
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Germs along the three-sphere

A germ of a smooth map of `ℝ⁴` along a compact proper subset `K` of the unit sphere, which fixes
the sphere pointwise and whose differential points outwards on the outward normal, extends to a
diffeomorphism of `ℝ⁴` that keeps the ball, the sphere and the outside of the ball.  The inversion
at a pole outside `K` turns the sphere into a hyperplane, and there the segment from the identity
to the germ is an isotopy that keeps the sides of the hyperplane.

## Main result

* `Knot.exists_diffeomorph_extending_sphereGerm`: the extension.
-/

open Set Function Filter Metric
open scoped ContDiff Topology InnerProductSpace

namespace Knot.SphereGerm

/-- `ℝ⁴`. -/
abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The pole `(0, 0, 0, 1)`. -/
noncomputable abbrev pole : R4 := EuclideanSpace.single 3 1

/-- The inversion at the pole sends no other point to the pole. -/
theorem poleInversion_ne_pole {x : R4} (hx : x ≠ pole) : poleInversion x ≠ pole :=
  fun h => hx (poleInversion_eq_pole.1 h)

/-- The inversion at the pole is smooth off the pole. -/
theorem contDiffAt_poleInversion {x : R4} (hx : x ≠ pole) : ContDiffAt ℝ ∞ poleInversion x :=
  contDiffOn_poleInversion.contDiffAt (isOpen_compl_singleton.mem_nhds hx)

/-- Far from the pole after inversion is near the pole before. -/
theorem norm_poleInversion_sub_pole (x : R4) :
    ‖poleInversion x - pole‖ = 2 / ‖x - pole‖ := by
  have h := EuclideanGeometry.dist_inversion_center pole x √2
  rw [dist_eq_norm, dist_eq_norm, Real.sq_sqrt zero_le_two] at h
  exact h

/-- The differential of the height of the inverted point, at a point of the sphere. -/
theorem hasFDerivAt_height {x : R4} (hx : ‖x‖ = 1) (hp : x ≠ pole) :
    HasFDerivAt (fun y => poleInversion y 3) ((1 - x 3)⁻¹ • innerSL ℝ x) x := by
  have hpos : 0 < 1 - x 3 := by
    have := norm_sub_pole_sq_pos hp
    rw [hx] at this
    linarith
  have hnum : HasFDerivAt (fun y : R4 => ‖y‖ ^ 2 - 1) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
  have hden : DifferentiableAt ℝ (fun y : R4 => (‖y‖ ^ 2 - 2 * y 3 + 1)⁻¹) x := by
    refine DifferentiableAt.inv ?_ (norm_sub_pole_sq_pos hp).ne'
    exact (((hasStrictFDerivAt_norm_sq x).differentiableAt.sub
      ((EuclideanSpace.proj (3 : Fin 4) : R4 →L[ℝ] ℝ).differentiableAt.const_mul 2)).add_const 1)
  have h := hnum.mul hden.hasFDerivAt
  have heq : (fun y => poleInversion y 3) =ᶠ[𝓝 x]
      ((fun y : R4 => ‖y‖ ^ 2 - 1) * fun y : R4 => (‖y‖ ^ 2 - 2 * y 3 + 1)⁻¹) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hp] with y hy
    rw [poleInversion_apply_three y hy, div_eq_mul_inv]
    rfl
  refine (h.congr_of_eventuallyEq heq).congr_fderiv ?_
  simp only [hx, one_pow, sub_self, zero_smul, zero_add]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  rw [show (1 : ℝ) - 2 * x 3 + 1 = 2 * (1 - x 3) by ring, mul_inv]
  push_cast
  field_simp

/-- The extension, when the pole is not in `K`. -/
theorem exists_extending_of_pole_notMem {K U : Set R4} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hKS : K ⊆ sphere 0 1) (hpK : pole ∉ K) {f : R4 → R4}
    (hf : ContDiffOn ℝ ∞ f U) (hfix : ∀ x ∈ U, ‖x‖ = 1 → f x = x)
    (hpos : ∀ x ∈ K, 0 < ⟪fderiv ℝ f x x, x⟫_ℝ) :
    ∃ Θ Θ' : R4 → R4, ContDiff ℝ ∞ Θ ∧ ContDiff ℝ ∞ Θ' ∧ (∀ x, Θ' (Θ x) = x) ∧
      (∀ x, Θ (Θ' x) = x) ∧ (∀ x, ‖Θ x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧ (∀ x, ‖Θ x‖ = 1 ↔ ‖x‖ = 1) ∧
      ∀ᶠ x in 𝓝ˢ K, Θ x = f x := by
  let ℓ : R4 →L[ℝ] ℝ := EuclideanSpace.proj (3 : Fin 4)
  have hℓ : ∀ y : R4, ℓ y = y 3 := fun _ => rfl
  have hℓp : ℓ pole = 1 := by simp [ℓ]
  have hne : ∀ y : R4, y 3 = 0 → y ≠ pole := by
    rintro y hy rfl
    simp at hy
  have hsph : ∀ y : R4, y 3 = 0 → ‖poleInversion y‖ = 1 := fun y hy => by
    rw [← poleInversion_apply_three_eq_zero_iff (poleInversion_ne_pole (hne y hy)),
      poleInversion_poleInversion]
    exact hy
  -- the germ in inverted coordinates
  have hinvc : ContinuousOn poleInversion {pole}ᶜ := contDiffOn_poleInversion.continuousOn
  set U₁ : Set R4 := {pole}ᶜ ∩ poleInversion ⁻¹' U with hU₁def
  have hU₁ : IsOpen U₁ := hinvc.isOpen_inter_preimage isOpen_compl_singleton hU
  have hfI : ContinuousOn (f ∘ poleInversion) U₁ :=
    hf.continuousOn.comp (hinvc.mono inter_subset_left) fun y hy => hy.2
  set W₀ : Set R4 := U₁ ∩ (f ∘ poleInversion) ⁻¹' {pole}ᶜ with hW₀def
  have hW₀ : IsOpen W₀ := hfI.isOpen_inter_preimage hU₁ isOpen_compl_singleton
  set F : R4 → R4 := fun y => poleInversion (f (poleInversion y)) with hFdef
  have hF : ContDiffOn ℝ ∞ F W₀ :=
    contDiffOn_poleInversion.comp (hf.comp (contDiffOn_poleInversion.mono fun y hy => hy.1.1)
      fun y hy => hy.1.2) fun y hy => hy.2
  have hFfix : ∀ y ∈ W₀, y 3 = 0 → F y = y := fun y hy h3 => by
    show poleInversion (f (poleInversion y)) = y
    rw [hfix _ hy.1.2 (hsph y h3), poleInversion_poleInversion]
  set K' : Set R4 := poleInversion '' K with hK'def
  have hKp : ∀ x ∈ K, x ≠ pole := fun x hx e => hpK (e ▸ hx)
  have hK' : IsCompact K' := hK.image_of_continuousOn (hinvc.mono fun x hx => hKp x hx)
  have hKn : ∀ x ∈ K, ‖x‖ = 1 := fun x hx => mem_sphere_zero_iff_norm.1 (hKS hx)
  have hK'3 : ∀ y ∈ K', y 3 = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact (poleInversion_apply_three_eq_zero_iff (hKp x hx)).2 (hKn x hx)
  have hK'W : K' ⊆ W₀ := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨poleInversion_ne_pole (hKp x hx), ?_⟩, ?_⟩
    · show poleInversion (poleInversion x) ∈ U
      rw [poleInversion_poleInversion]
      exact hKU hx
    · show f (poleInversion (poleInversion x)) ≠ pole
      rw [poleInversion_poleInversion, hfix x (hKU hx) (hKn x hx)]
      exact hKp x hx
  have hFat : ∀ y ∈ W₀, ContDiffAt ℝ ∞ F y := fun y hy => hF.contDiffAt (hW₀.mem_nhds hy)
  -- the differential on the hyperplane
  have hDfix : ∀ y ∈ W₀, y 3 = 0 → ∀ v : R4, v 3 = 0 → fderiv ℝ F y v = v := by
    intro y hy h3 v hv
    have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have h1 : HasDerivAt (fun t : ℝ => F (y + t • v)) (fderiv ℝ F y v) 0 := by
      refine ((hFat y hy).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline ?_
      simp
    have h2 : (fun t : ℝ => F (y + t • v)) =ᶠ[𝓝 0] fun t => y + t • v := by
      have hc : Continuous fun t : ℝ => y + t • v := by fun_prop
      have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • v ∈ W₀ :=
        hc.continuousAt.preimage_mem_nhds (hW₀.mem_nhds (by simpa using hy))
      filter_upwards [hmem] with t ht
      exact hFfix _ ht (by simp [h3, hv])
    exact (h1.unique (hline.congr_of_eventuallyEq h2))
  have hsplit : ∀ v : R4, (v - v 3 • pole) 3 = 0 := fun v => by simp
  have hcoef : ∀ y ∈ W₀, y 3 = 0 → ∀ v : R4,
      ℓ (fderiv ℝ F y v) = v 3 * ℓ (fderiv ℝ F y pole) := by
    intro y hy h3 v
    conv_lhs => rw [← sub_add_cancel v (v 3 • pole), map_add, map_smul,
      hDfix y hy h3 _ (hsplit v), map_add, map_smul, hℓ, hsplit v, zero_add]
    rfl
  -- it points to the positive side
  have hcpos : ∀ y ∈ K', 0 < ℓ (fderiv ℝ F y pole) := by
    intro y hy
    have h3 := hK'3 y hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hxp := hKp x hx
    have hx1 := hKn x hx
    have hd : HasFDerivAt poleInversion (fderiv ℝ poleInversion x) x :=
      ((contDiffAt_poleInversion hxp).differentiableAt (by simp)).hasFDerivAt
    have hlhs : HasFDerivAt (fun z => ℓ (F (poleInversion z)))
        (ℓ.comp ((fderiv ℝ F (poleInversion x)).comp (fderiv ℝ poleInversion x))) x :=
      ℓ.hasFDerivAt.comp x (((hFat _ (hK'W ⟨x, hx, rfl⟩)).differentiableAt
        (by simp)).hasFDerivAt.comp x hd)
    have hfx : f x = x := hfix x (hKU hx) hx1
    have hrhs : HasFDerivAt (fun z => ℓ (F (poleInversion z)))
        (((1 - x 3)⁻¹ • innerSL ℝ x).comp (fderiv ℝ f x)) x := by
      have h := hasFDerivAt_height hx1 hxp
      rw [← hfx] at h
      refine (h.comp x ((hf.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt
        (by simp)).hasFDerivAt).congr_of_eventuallyEq ?_ |>.congr_fderiv (by rw [hfx])
      exact .of_eq (funext fun z => by simp [F, hℓ, poleInversion_poleInversion])
    have e := congrArg (fun L : R4 →L[ℝ] ℝ => L x) (hlhs.unique hrhs)
    have hc : (fderiv ℝ poleInversion x x) 3 = (1 - x 3)⁻¹ * 1 := by
      have h2 : HasFDerivAt (fun z => poleInversion z 3) (ℓ.comp (fderiv ℝ poleInversion x)) x :=
        ℓ.hasFDerivAt.comp x hd
      have := congrArg (fun L : R4 →L[ℝ] ℝ => L x) (h2.unique (hasFDerivAt_height hx1 hxp))
      simpa [hℓ, real_inner_self_eq_norm_sq, hx1] using this
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul] at e
    rw [hcoef _ (hK'W ⟨x, hx, rfl⟩) h3, hc, mul_one] at e
    have hpos' : 0 < 1 - x 3 := by
      have := norm_sub_pole_sq_pos hxp
      rw [hx1] at this
      linarith
    have he := mul_left_cancel₀ (inv_ne_zero hpos'.ne') e
    rw [he, real_inner_comm]
    exact hpos x hx
  -- near `K'` the sides are kept
  have hball : ∀ y ∈ K', ∃ r > 0, ball y r ⊆ W₀ ∧
      ∀ z ∈ ball y r, 0 < ℓ (fderiv ℝ F z pole) := by
    intro y hy
    have hc : ContinuousAt (fun z => ℓ (fderiv ℝ F z pole)) y :=
      ℓ.continuous.continuousAt.comp
        (((hFat y (hK'W hy)).continuousAt_fderiv (by simp)).clm_apply continuousAt_const)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem (hW₀.mem_nhds (hK'W hy)) (hc.eventually_const_lt (hcpos y hy)))
    exact ⟨r, hr, fun z hz => (hsub hz).1, fun z hz => (hsub hz).2⟩
  choose r hr hrW hrpos using hball
  set W : Set R4 := ⋃ (y) (h : y ∈ K'), ball y (r y h) with hWdef
  have hW : IsOpen W := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have hWW₀ : W ⊆ W₀ := iUnion₂_subset hrW
  have hK'sub : K' ⊆ W := fun y hy => mem_iUnion₂.2 ⟨y, hy, mem_ball_self (hr y hy)⟩
  have hside : ∀ z ∈ W, SignType.sign (ℓ (F z)) = SignType.sign (ℓ z) := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz
    set z₀ : R4 := z - z 3 • pole with hz₀
    have h₀ : z₀ 3 = 0 := hsplit z
    have hz₀y : z₀ ∈ ball y (r y hy) := by
      rw [mem_ball, dist_eq_norm] at hzy ⊢
      refine lt_of_le_of_lt (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero
        |>.1 ?_) hzy
      rw [norm_sq_eq_sum_four, norm_sq_eq_sum_four]
      simp [hz₀, hK'3 y hy]
      positivity
    let S : Set ℝ := {t | z₀ + t • pole ∈ ball y (r y hy)}
    have hS : Convex ℝ S := convex_iff_forall_pos.2 fun a ha b hb s t hs ht hst => by
      show z₀ + (s • a + t • b) • pole ∈ ball y (r y hy)
      have : z₀ + (s • a + t • b) • pole = s • (z₀ + a • pole) + t • (z₀ + b • pole) := by
        rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul s t z₀, hst,
          one_smul, ← add_smul]
        simp only [smul_eq_mul]
      rw [this]
      exact convex_ball _ _ ha hb hs.le ht.le hst
    have hder : ∀ t ∈ S, HasDerivAt (fun t => ℓ (F (z₀ + t • pole)))
        (ℓ (fderiv ℝ F (z₀ + t • pole) pole)) t := fun t ht => by
      have hl : HasDerivAt (fun t : ℝ => z₀ + t • pole) pole t := by
        simpa using ((hasDerivAt_id t).smul_const pole).const_add z₀
      have hF' : HasFDerivAt F (fderiv ℝ F (z₀ + t • pole)) (z₀ + t • pole) :=
        ((hFat _ (hrW y hy ht)).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => F (z₀ + t • pole))
          (fderiv ℝ F (z₀ + t • pole) pole) t :=
        HasFDerivAt.comp_hasDerivAt (l := F) t hF' hl
      exact ℓ.hasFDerivAt.comp_hasDerivAt t h2
    have hmono : StrictMonoOn (fun t => ℓ (F (z₀ + t • pole))) S :=
      strictMonoOn_of_deriv_pos hS (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
        fun t ht => by
          have htS : t ∈ S := interior_subset ht
          rw [(hder t htS).deriv]
          exact hrpos y hy _ htS
    have h0S : (0 : ℝ) ∈ S := by simpa [S] using hz₀y
    have hzS : z 3 ∈ S := by simpa [S, hz₀] using hzy
    have e0 : ℓ (F (z₀ + (0 : ℝ) • pole)) = 0 := by
      rw [zero_smul, add_zero, hFfix z₀ (hrW y hy hz₀y) h₀]
      exact h₀
    have ez : z₀ + z 3 • pole = z := by simp [hz₀]
    rcases lt_trichotomy (z 3) 0 with h | h | h
    · have := hmono hzS h0S h
      simp only [ez, e0] at this
      rw [sign_neg this, hℓ, sign_neg h]
    · rw [show F z = z from hFfix z (hWW₀ hz) h]
    · have := hmono h0S hzS h
      simp only [ez, e0] at this
      rw [sign_pos this, hℓ, sign_pos h]
  -- the isotopy
  set G : ℝ → R4 → R4 := fun s y => (1 - s) • y + s • F y with hGdef
  have hG : ContDiffOn ℝ ∞ (uncurry G) (univ ×ˢ W) :=
    ((contDiff_const.sub contDiff_fst).smul contDiff_snd).contDiffOn.add
      (contDiff_fst.contDiffOn.smul ((hF.mono hWW₀).comp contDiff_snd.contDiffOn
        fun p hp => hp.2))
  have hGK : ∀ s, ∀ y ∈ K', G s y = y := fun s y hy => by
    simp only [G, hFfix y (hK'W hy) (hK'3 y hy)]
    module
  have hline : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, ℓ (G s y) = 0 ↔ ℓ y = 0 := by
    intro s hs y hy
    have e := hside y hy
    simp only [G, map_add, map_smul, smul_eq_mul]
    constructor
    · intro h
      rcases lt_trichotomy (ℓ y) 0 with h' | h' | h'
      · rw [sign_neg h', sign_eq_neg_one_iff] at e
        rcases hs.1.eq_or_lt with rfl | h0
        · linarith
        · nlinarith [mul_neg_of_pos_of_neg h0 e,
            mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs.2) h'.le]
      · exact h'
      · rw [sign_pos h', sign_eq_one_iff] at e
        rcases hs.1.eq_or_lt with rfl | h0
        · linarith
        · nlinarith [mul_pos h0 e, mul_nonneg (sub_nonneg.2 hs.2) h'.le]
    · intro h
      rw [h, sign_zero, sign_eq_zero_iff] at e
      rw [h, e]
      ring
  obtain ⟨Θ, τ, hΘ, hsides, -, -, hτ1, -, hag⟩ :=
    Manifold.exists_supportedFamily_extending (f := G) hK' hW hK'sub hG
      (fun y _ => by simp [G]) (O := {pole}ᶜ) isOpen_compl_singleton (V := ∅) isOpen_empty
      (fun _ y hy => absurd hy.1 (notMem_empty y))
      (fun s _ a ha b hb e => by rwa [hGK s a ha, hGK s b hb] at e)
      (fun s hs y hy => by
        have hW0 := hK'W hy
        have hd : HasFDerivAt (G s)
            ((1 - s) • ContinuousLinearMap.id ℝ R4 + s • fderiv ℝ F y) y :=
          ((hasFDerivAt_id y).const_smul (1 - s)).add
            (((hFat y hW0).differentiableAt (by simp)).hasFDerivAt.const_smul s)
        rw [hd.fderiv]
        have hinj : Injective ((1 - s) • ContinuousLinearMap.id ℝ R4 + s • fderiv ℝ F y) := by
          rw [injective_iff_map_eq_zero]
          intro v hv
          have h1 := congrArg ℓ hv
          simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
            map_add, map_smul, map_zero, smul_eq_mul, hcoef y hW0 (hK'3 y hy) v] at h1
          have h2 : v 3 = 0 := by
            rw [hℓ] at h1
            have hc := hcpos y hy
            by_contra hne
            have h4 : (1 - s) + s * ℓ (fderiv ℝ F y pole) = 0 :=
              (mul_left_inj' hne).1 (by linear_combination h1)
            rcases hs.1.eq_or_lt with rfl | h0
            · linarith
            · nlinarith [mul_pos h0 hc, hs.2]
          simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
            hDfix y hW0 (hK'3 y hy) v h2] at hv
          rw [← hv]
          module
        exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩)
      (fun s _ y hy => Or.inl (by rw [hGK s y hy]; exact hne y (hK'3 y hy)))
  have hkeep := hsides ℓ 0 pole hℓp (by
    rw [show ‖pole‖ = 1 by simp, mul_one]
    refine ℓ.opNorm_le_bound zero_le_one fun v => ?_
    simpa [hℓ] using PiLp.norm_apply_le v 3) hline 1
  simp only [sub_zero] at hkeep
  -- back to the sphere
  obtain ⟨Θi, hΘi, hinv⟩ := hΘ.exists_inverse
  classical
  let P : (R4 → R4) → R4 → R4 := fun θ x =>
    if x = pole then pole else poleInversion (θ (poleInversion x))
  have hfixp : ∀ {Φ : ℝ → R4 → R4}, Manifold.IsSupportedFamily {pole}ᶜ Φ → Φ 1 pole = pole :=
    fun h => h.eq_of_notMem 1 (by simp)
  have hPne : ∀ {Φ : ℝ → R4 → R4}, Manifold.IsSupportedFamily {pole}ᶜ Φ → ∀ {x : R4},
      x ≠ pole → Φ 1 (poleInversion x) ≠ pole := fun h x hx =>
    h.mapsTo 1 (poleInversion_ne_pole hx)
  have hsmooth : ∀ {Φ : ℝ → R4 → R4}, Manifold.IsSupportedFamily {pole}ᶜ Φ →
      ContDiff ℝ ∞ (P (Φ 1)) := by
    intro Φ h
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x = pole
    · obtain ⟨-, -, -, C, hC, -, hid⟩ := id h
      obtain ⟨B, hB0, hB⟩ := hC.isBounded.subset_closedBall_lt 0 (pole : R4)
      refine contDiffAt_id.congr_of_eventuallyEq ?_
      subst hx
      filter_upwards [ball_mem_nhds (pole : R4) (show 0 < 2 / (B + 1) by positivity)] with z hz
      simp only [P, id]
      split_ifs with hzp
      · exact hzp.symm
      · rw [hid 1 (poleInversion z) fun hzC => ?_, poleInversion_poleInversion]
        have hzB : ‖poleInversion z - pole‖ ≤ B := by
          simpa [dist_eq_norm] using hB hzC
        rw [mem_ball, dist_eq_norm] at hz
        have hpz : 0 < ‖z - pole‖ := norm_pos_iff.2 (sub_ne_zero.2 hzp)
        rw [norm_poleInversion_sub_pole, div_le_iff₀ hpz] at hzB
        rw [lt_div_iff₀ (by positivity)] at hz
        nlinarith
    · refine ((contDiffAt_poleInversion (hPne h hx)).comp x
        ((h.contDiff 1).contDiffAt.comp x (contDiffAt_poleInversion hx))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
      simp only [P, if_neg (show z ≠ pole from hz)]
      rfl
  have hcancel : ∀ {Φ Ψ : ℝ → R4 → R4}, Manifold.IsSupportedFamily {pole}ᶜ Φ →
      (∀ t x, Ψ t (Φ t x) = x) → ∀ x, P (Ψ 1) (P (Φ 1) x) = x := by
    intro Φ Ψ h hl x
    by_cases hx : x = pole
    · simp [P, hx]
    · simp only [P, if_neg hx, if_neg (poleInversion_ne_pole (hPne h hx)),
        poleInversion_poleInversion, hl]
  refine ⟨P (Θ 1), P (Θi 1), hsmooth hΘ, hsmooth hΘi, hcancel hΘ fun t x => (hinv t x).1,
    hcancel hΘi fun t x => (hinv t x).2, fun x => ?_, fun x => ?_, ?_⟩
  · by_cases hx : x = pole
    · simp [P, hx]
    · simp only [P, if_neg hx, ← mem_closedBall_zero_iff]
      rw [← poleInversion_apply_three_nonpos_iff (poleInversion_ne_pole (hPne hΘ hx)),
        ← poleInversion_apply_three_nonpos_iff hx, poleInversion_poleInversion]
      have := hkeep (poleInversion x)
      rw [hℓ, hℓ] at this
      rw [← not_lt, ← not_lt, ← sign_eq_one_iff, ← sign_eq_one_iff, this]
  · by_cases hx : x = pole
    · simp [P, hx]
    · simp only [P, if_neg hx]
      rw [← poleInversion_apply_three_eq_zero_iff (poleInversion_ne_pole (hPne hΘ hx)),
        ← poleInversion_apply_three_eq_zero_iff hx, poleInversion_poleInversion]
      have := hkeep (poleInversion x)
      rw [hℓ, hℓ] at this
      rw [← sign_eq_zero_iff, this, sign_eq_zero_iff]
  · have h1 : ∀ᶠ y in 𝓝ˢ K', y ∈ W ∧ ∀ t, Θ t y = G (τ t) y :=
      Filter.Eventually.and (hW.mem_nhdsSet.2 hK'sub) hag
    rw [eventually_nhdsSet_iff_forall] at h1 ⊢
    intro x hx
    filter_upwards [isOpen_compl_singleton.mem_nhds (hKp x hx),
      (contDiffAt_poleInversion (hKp x hx)).continuousAt.eventually (h1 _ ⟨x, hx, rfl⟩)]
      with z hz hzW
    simp only [P, if_neg (show z ≠ pole from hz), hzW.2 1, hτ1, G]
    rw [sub_self, zero_smul, zero_add, one_smul]
    simp only [F, poleInversion_poleInversion]

end Knot.SphereGerm

namespace Knot

open SphereGerm in
/-- **A germ along the sphere extends to a diffeomorphism.**  A map which is smooth near a compact
proper subset `K` of the unit sphere of `ℝ⁴`, fixes the sphere there and whose differential sends
the outward normal to an outward vector agrees near `K` with a diffeomorphism of `ℝ⁴` that keeps
the closed ball and the sphere. -/
theorem exists_diffeomorph_extending_sphereGerm {K U : Set R4} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hKS : K ⊆ sphere 0 1) {v : R4} (hv : ‖v‖ = 1) (hvK : v ∉ K) {f : R4 → R4}
    (hf : ContDiffOn ℝ ∞ f U) (hfix : ∀ x ∈ U, ‖x‖ = 1 → f x = x)
    (hpos : ∀ x ∈ K, 0 < ⟪fderiv ℝ f x x, x⟫_ℝ) :
    ∃ Θ : R4 → R4, ContDiff ℝ ∞ Θ ∧ Bijective Θ ∧ (∀ x, Bijective (fderiv ℝ Θ x)) ∧
      (∀ x, ‖Θ x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧ (∀ x, ‖Θ x‖ = 1 ↔ ‖x‖ = 1) ∧
      ∀ᶠ x in 𝓝ˢ K, Θ x = f x := by
  -- a rotation that takes `v` to the pole
  let R : R4 ≃ₗᵢ[ℝ] R4 := Submodule.reflection (ℝ ∙ (v - pole))ᗮ
  have hRv : R v = pole := Submodule.reflection_sub (by simp [hv])
  have hKR : IsCompact (R '' K) := hK.image R.continuous
  obtain ⟨Θ, Θ', hΘ, hΘ', hl, hr, hle, heq, hag⟩ :=
    exists_extending_of_pole_notMem (f := fun y => R (f (R.symm y))) hKR
      (hU.preimage R.symm.continuous) (fun y ⟨x, hx, e⟩ => by
        show R.symm y ∈ U
        rw [← e, R.symm_apply_apply]
        exact hKU hx)
      (fun y ⟨x, hx, e⟩ => by simpa [← e] using hKS hx)
      (fun ⟨x, hx, e⟩ => hvK (by rw [← hRv, R.injective.eq_iff] at e; exact e ▸ hx))
      (R.toLinearIsometry.contDiff.comp_contDiffOn
        (hf.comp R.symm.toLinearIsometry.contDiff.contDiffOn fun y hy => hy))
      (fun y hy hy1 => by rw [hfix _ hy (by simpa using hy1), R.apply_symm_apply])
      (fun y ⟨x, hx, e⟩ => by
        have hd : HasFDerivAt (fun y => R (f (R.symm y)))
            ((R.toContinuousLinearEquiv : R4 →L[ℝ] R4).comp ((fderiv ℝ f x).comp
              (R.symm.toContinuousLinearEquiv : R4 →L[ℝ] R4))) y := by
          refine R.toContinuousLinearEquiv.hasFDerivAt.comp y ?_
          refine HasFDerivAt.comp y ?_ R.symm.toContinuousLinearEquiv.hasFDerivAt
          have hx' : R.symm y = x := by simp [← e]
          rw [hx']
          exact ((hf.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt (by simp)).hasFDerivAt
        rw [hd.fderiv, ← e]
        simpa using hpos x hx)
  have hΨ : ContDiff ℝ ∞ fun x => R.symm (Θ (R x)) :=
    R.symm.toLinearIsometry.contDiff.comp (hΘ.comp R.toLinearIsometry.contDiff)
  have hΨ' : ContDiff ℝ ∞ fun x => R.symm (Θ' (R x)) :=
    R.symm.toLinearIsometry.contDiff.comp (hΘ'.comp R.toLinearIsometry.contDiff)
  have e1 : ∀ x, R.symm (Θ' (R (R.symm (Θ (R x))))) = x := fun x => by simp [hl]
  have e2 : ∀ x, R.symm (Θ (R (R.symm (Θ' (R x))))) = x := fun x => by simp [hr]
  refine ⟨fun x => R.symm (Θ (R x)), hΨ, bijective_iff_has_inverse.2 ⟨fun x => R.symm (Θ' (R x)), e1, e2⟩, fun x => ?_,
    fun x => by simpa using hle (R x), fun x => by simpa using heq (R x), ?_⟩
  · have hinj : Injective (fderiv ℝ (fun x => R.symm (Θ (R x))) x) := by
      have h := fderiv_comp x ((hΨ'.differentiable (by simp)) _) ((hΨ.differentiable (by simp)) x)
      rw [show (fun x => R.symm (Θ' (R x))) ∘ (fun x => R.symm (Θ (R x))) = id from funext e1,
        fderiv_id] at h
      exact LeftInverse.injective fun w => (congrArg (fun L : R4 →L[ℝ] R4 => L w) h).symm
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  · rw [eventually_nhdsSet_iff_forall] at hag ⊢
    intro x hx
    filter_upwards [R.continuous.continuousAt.eventually (hag _ ⟨x, hx, rfl⟩)] with z hz
    simp [hz]

end Knot

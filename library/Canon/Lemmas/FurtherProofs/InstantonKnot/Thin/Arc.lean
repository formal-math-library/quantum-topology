/-
The link and the arc lie in few small balls of the double cover.
-/
import Canon.Lemmas.GaugeAnalysis.DefiningFunction

/-!
# The singular set in small balls

The double cover of the 3-sphere branched along a link is the set of pairs `(x, w)` with
`w ^ 2 = ζ x`, for a defining function `ζ` of the link. The part over the link and the arc is a
family of curves, also at the ends of the arc, where `ζ` vanishes to the first order: it lies in
about `1 / r` balls of radius `r`, for every small `r`.

## Main results

* `FurtherProofs.InstantonKnot.exists_cover_of_curves`: sets on finitely many curves.
* `FurtherProofs.InstantonKnot.deriv_definingFunction_ne_zero`: a defining function vanishes to
  the first order along a curve that is not tangent to the link.
* `FurtherProofs.InstantonKnot.exists_cover_singularSet`: the theorem.
-/

open Set Metric SingularInstanton
open scoped Manifold ContDiff Quaternion RealInnerProductSpace ComplexConjugate

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A set whose points are close to finitely many curves, in the sense that the distance from the
values of some of them is at most a multiple of the difference of the parameters, lies in about
`1 / r` balls of radius `r`. -/
theorem exists_cover_of_curves {W ι κ : Type*} [NormedAddCommGroup W] [Fintype ι] [Fintype κ]
    (p : ι → κ → ℝ → W) (K : ι → ℝ) {A : Set W} (h : ∀ x ∈ A, ∃ i, ∃ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ k, ‖x - p i k t‖ ≤ K i * |s - t|) :
    ∃ C : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, ∃ s : Finset W, s.card * r ≤ C ∧
      ∀ x ∈ A, ∃ q ∈ s, ‖x - q‖ ≤ r := by
  classical
  set K' := 1 + ∑ i, |K i|
  have hK : 0 < K' := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => abs_nonneg _)
  refine ⟨Fintype.card (ι × κ) * (K' + 2), fun r ⟨hr, hr1⟩ => ?_⟩
  set N := ⌈K' / r⌉₊
  have hN : K' / r ≤ N := Nat.le_ceil _
  have hN0 : (0 : ℝ) < N := (div_pos hK hr).trans_le hN
  have hN1 : N < K' / r + 1 := Nat.ceil_lt_add_one (div_pos hK hr).le
  let g (z : (ι × κ) × ℕ) : W := p z.1.1 z.1.2 (z.2 / N)
  refine ⟨(Finset.univ ×ˢ Finset.range (N + 1)).image g, ?_, fun x hx => ?_⟩
  · have h1 : (((Finset.univ ×ˢ Finset.range (N + 1)).image g).card : ℝ) ≤
        Fintype.card (ι × κ) * (N + 1) := by
      have := Finset.card_image_le (s := Finset.univ ×ˢ Finset.range (N + 1)) (f := g)
      rw [Finset.card_product, Finset.card_univ, Finset.card_range] at this
      exact_mod_cast this
    have h2 : (N + 1) * r ≤ K' + 2 := by
      have h3 := mul_le_mul_of_nonneg_right hN1.le hr.le
      rw [add_mul, div_mul_cancel₀ _ hr.ne'] at h3
      linarith
    refine (mul_le_mul_of_nonneg_right h1 hr.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  · obtain ⟨i, s, hs, hst⟩ := h x hx
    have hj := Nat.floor_le (mul_nonneg hN0.le hs.1)
    have hj1 := Nat.lt_floor_add_one (N * s)
    have hjN : ⌊N * s⌋₊ ≤ N := Nat.floor_le_of_le (mul_le_of_le_one_right hN0.le hs.2)
    obtain ⟨k, hk⟩ := hst (⌊N * s⌋₊ / N)
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hjN) hN0.le⟩
    refine ⟨g ((i, k), ⌊N * s⌋₊), Finset.mem_image_of_mem g (Finset.mem_product.2
      ⟨Finset.mem_univ _, Finset.mem_range.2 (Nat.lt_succ_of_le hjN)⟩), hk.trans ?_⟩
    have h1 : |s - ⌊N * s⌋₊ / N| ≤ 1 / N := by
      rw [abs_of_nonneg (sub_nonneg.2 ((div_le_iff₀' hN0).2 hj)), sub_le_iff_le_add, ← add_div,
        le_div_iff₀' hN0, add_comm]
      exact hj1.le
    have h2 : K i ≤ K' := (le_abs_self _).trans ((Finset.single_le_sum (fun i _ => abs_nonneg (K i))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
    refine (mul_le_mul h2 h1 (abs_nonneg _) hK.le).trans ?_
    rw [mul_one_div, div_le_iff₀ hN0]
    exact (div_le_iff₀' hr).1 hN

/-- Square roots of complex numbers which grow at least like squares of parameters: up to the sign
they are close if the parameters are. -/
theorem norm_sub_le_or_norm_add_le {m L s t : ℝ} (hm : 0 < m) (hs : 0 ≤ s) (ht : 0 ≤ t)
    {v w : ℂ} (hv : m * s ≤ ‖v‖) (hw : m * t ≤ ‖w‖) (h : ‖v ^ 2 - w ^ 2‖ ≤ L * |s ^ 2 - t ^ 2|) :
    ‖v - w‖ ≤ 2 * L / m * |s - t| ∨ ‖v + w‖ ≤ 2 * L / m * |s - t| := by
  wlog hle : ‖v - w‖ ≤ ‖v + w‖ generalizing w
  · have := this (w := -w) (by rwa [norm_neg]) (by rwa [neg_sq])
      (by rw [sub_neg_eq_add, ← sub_eq_add_neg]; exact (not_le.1 hle).le)
    rw [sub_neg_eq_add, ← sub_eq_add_neg] at this
    exact this.symm
  have h1 : 2 * ‖v‖ ≤ 2 * ‖v + w‖ := by
    have := norm_add_le (v + w) (v - w)
    rw [show v + w + (v - w) = 2 * v by ring, norm_mul, RCLike.norm_ofNat] at this
    linarith
  have h2 : 2 * ‖w‖ ≤ 2 * ‖v + w‖ := by
    have := norm_sub_le (v + w) (v - w)
    rw [show v + w - (v - w) = 2 * w by ring, norm_mul, RCLike.norm_ofNat] at this
    linarith
  rw [sq_sub_sq, norm_mul, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hs ht)] at h
  left
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  rcases (add_nonneg hs ht).eq_or_lt with h0 | h0
  · obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg hs ht).1 h0.symm
    have h3 : ‖v - w‖ * ‖v - w‖ ≤ 0 := (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans
      (h.trans_eq (by simp))
    rw [mul_self_eq_zero.1 (le_antisymm h3 (mul_self_nonneg _))]
    simp
  · refine le_of_mul_le_mul_left ?_ h0
    have h3 : m * (s + t) * ‖v - w‖ ≤ 2 * ‖v + w‖ * ‖v - w‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith

/-- Along a curve starting at a simple zero of a function, without further zeros, the square roots
of the function are Lipschitz functions of the square root of the parameter, up to the sign. -/
theorem exists_norm_sub_le_of_sq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {c : ℝ → W}
    {f : ℝ → ℂ} (hc : ContDiff ℝ 1 c) (hf : ContDiff ℝ 1 f) (h0 : f 0 = 0) (h1 : deriv f 0 ≠ 0)
    (h2 : ∀ s ∈ Ioc (0 : ℝ) 1, f s ≠ 0) : ∃ K : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ v w : ℂ, v ^ 2 = f (s ^ 2) → w ^ 2 = f (t ^ 2) →
        ‖(c (s ^ 2), v) - (c (t ^ 2), w)‖ ≤ K * |s - t| ∨
          ‖(c (s ^ 2), v) - (c (t ^ 2), -w)‖ ≤ K * |s - t| := by
  have hd : Continuous (dslope f 0) := continuousOn_univ.1 ((continuousOn_dslope Filter.univ_mem).2
    ⟨hf.continuous.continuousOn, hf.differentiable one_ne_zero 0⟩)
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    hd.norm.continuousOn
  have hm : 0 < ‖dslope f 0 a‖ := norm_pos_iff.2 (by
    rcases ha.1.eq_or_lt with rfl | h
    · rwa [dslope_same]
    · intro h3
      have h4 := sub_smul_dslope f 0 a
      rw [h3, smul_zero, h0, sub_zero] at h4
      exact h2 a ⟨h, ha.2⟩ h4.symm)
  set m := √‖dslope f 0 a‖
  have hms : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : ℂ, v ^ 2 = f (s ^ 2) → m * s ≤ ‖v‖ := fun s hs v hv => by
    have h4 := sub_smul_dslope f 0 (s ^ 2)
    rw [h0, sub_zero, sub_zero, ← hv] at h4
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg v) |>.2
    rw [← norm_pow, ← h4, norm_smul, Real.norm_of_nonneg (sq_nonneg s), mul_pow,
      Real.sq_sqrt hm.le, mul_comm]
    exact mul_le_mul_of_nonneg_left (hmin ⟨sq_nonneg s, pow_le_one₀ hs.1 hs.2⟩) (sq_nonneg s)
  obtain ⟨L, hL⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc (0 : ℝ) 1)
    isCompact_Icc
  obtain ⟨B, hB⟩ := hc.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc (0 : ℝ) 1)
    isCompact_Icc
  refine ⟨max (2 * (B : ℝ)) (2 * L / m), fun s hs t ht v w hv hw => ?_⟩
  have hs2 : s ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg s, pow_le_one₀ hs.1 hs.2⟩
  have ht2 : t ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg t, pow_le_one₀ ht.1 ht.2⟩
  have h3 : ‖c (s ^ 2) - c (t ^ 2)‖ ≤ max (2 * (B : ℝ)) (2 * L / m) * |s - t| := by
    refine (hB.norm_sub_le hs2 ht2).trans ?_
    have h4 : |s ^ 2 - t ^ 2| ≤ 2 * |s - t| := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hs.1 ht.1)]
      exact mul_le_mul_of_nonneg_right (by linarith [hs.2, ht.2]) (abs_nonneg _)
    calc _ ≤ B * (2 * |s - t|) := mul_le_mul_of_nonneg_left h4 B.2
      _ = 2 * B * |s - t| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have h5 := norm_sub_le_or_norm_add_le (Real.sqrt_pos.2 hm) hs.1 ht.1 (hms s hs v hv)
    (hms t ht w hw) (by rw [hv, hw]; exact hL.norm_sub_le hs2 ht2)
  have h6 := mul_le_mul_of_nonneg_right (le_max_right (2 * (B : ℝ)) (2 * L / m))
    (abs_nonneg (s - t))
  refine h5.imp (fun h => norm_prod_le_iff.2 ⟨h3, h.trans h6⟩) fun h => norm_prod_le_iff.2 ⟨h3, ?_⟩
  rw [Prod.snd_sub, sub_neg_eq_add]
  exact h.trans h6

/-- The only direction tangent to a link of the 3-sphere in which a defining function is constant
to the first order is that of the link. -/
theorem exists_smul_of_frameDeriv {q v w : ℍ[ℝ]} (hq : ‖q‖ = 1) {z : Fin 3 → ℂ}
    (hz : ∃ a b, (z a * conj (z b)).im ≠ 0) (hv : ⟪q, v⟫ = 0) (hw : ⟪q, w⟫ = 0) (hv0 : v ≠ 0)
    (hvz : ∑ a, ⟪v, q * imUnit a⟫ • z a = 0) (hwz : ∑ a, ⟪w, q * imUnit a⟫ • z a = 0) :
    ∃ c : ℝ, w = c • v := by
  let F := Fintype.linearCombination ℝ z
  have hF : Function.Surjective F := by
    obtain ⟨a, b, hab⟩ := hz
    intro y
    refine ⟨Pi.single a ((y * conj (z b)).im / (z a * conj (z b)).im) -
      Pi.single b ((y * conj (z a)).im / (z a * conj (z b)).im), ?_⟩
    rw [map_sub, Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single]
    have h1 : (z a * conj (z b)).im • y =
        (y * conj (z b)).im • z a - (y * conj (z a)).im • z b := by
      apply Complex.ext <;> simp <;> ring
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_sub, ← h1, smul_smul,
      inv_mul_cancel₀ hab, one_smul]
  have hk : Module.finrank ℝ (LinearMap.ker F) = 1 := by
    have h1 := F.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hF, finrank_top, Complex.finrank_real_complex,
      Module.finrank_fin_fun] at h1
    omega
  let g (u : ℍ[ℝ]) (a : Fin 3) : ℝ := ⟪u, q * imUnit a⟫
  have hg0 : (⟨g v, by simpa [F, Fintype.linearCombination_apply] using hvz⟩ :
      LinearMap.ker F) ≠ 0 := fun h => hv0 (by
    rw [← sum_inner_smul_mul_imUnit hq hv]
    exact Finset.sum_eq_zero fun a _ => by
      rw [show ⟪v, q * imUnit a⟫ = 0 from congrFun (congrArg Subtype.val h) a, zero_smul])
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hg0).1 hk
    ⟨g w, by simpa [F, Fintype.linearCombination_apply] using hwz⟩
  refine ⟨c, ?_⟩
  rw [← sum_inner_smul_mul_imUnit hq hw, ← sum_inner_smul_mul_imUnit hq hv, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul]
  exact congrArg (· • _) (congrFun (congrArg Subtype.val hc) a).symm

attribute [local instance] fact_finrank_four

/-- The velocity of a curve on the 3-sphere, in the quaternions. -/
theorem hasDerivAt_toQuaternion {γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {s : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 3) γ s) : HasDerivAt (fun s => toQuaternion (γ s))
      (toQuaternion (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val (γ s)
        (mfderiv 𝓘(ℝ) (𝓡 3) γ s (1 : ℝ)))) s := by
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) (γ s) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun s => (γ s : EuclideanSpace ℝ (Fin 4))) s :=
    (h1.comp s hγ).differentiableAt
  have h3 := h2.hasFDerivAt.hasDerivAt
  rw [Manifold.mfderiv_coe_sphere_comp hγ] at h3
  exact Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt s h3

/-- The derivative of a function on the 3-sphere along a curve, by its derivatives along the
frame. -/
theorem hasDerivAt_comp_of_smoothOn {ζ : ℍ[ℝ] → ℂ} (hζ : SmoothOn ζ (sphere 0 1)) {c : ℝ → ℍ[ℝ]}
    {v : ℍ[ℝ]} {s : ℝ} (hc : HasDerivAt c v s) (hc1 : ∀ s, ‖c s‖ = 1) : ⟪c s, v⟫ = 0 ∧
      HasDerivAt (fun s => ζ (c s)) (∑ a, ⟪v, c s * imUnit a⟫ • frameDeriv a ζ (c s)) s := by
  have h0 : ⟪c s, v⟫ = 0 := by
    have h1 := hc.norm_sq
    simp only [hc1] at h1
    have h2 := h1.unique (hasDerivAt_const s _)
    linarith
  refine ⟨h0, ?_⟩
  have hd := (GaugeAnalysis.differentiableAt_radial_of_smoothOn hζ (hc1 s)).hasFDerivAt
  have hframe : ∀ a, fderiv ℝ (fun y => ζ (‖y‖⁻¹ • y)) (c s) (c s * imUnit a) =
      frameDeriv a ζ (c s) := fun a => by
    rw [← frameDeriv_eq_of_hasFDerivAt a hd]
    simp only [frameDeriv, norm_frameCurve, hc1, inv_one, one_smul]
  have h1 := hd.comp_hasDerivAt s hc
  conv at h1 => enter [2]; rw [← sum_inner_smul_mul_imUnit (hc1 s) h0, map_sum]
  simp only [map_smul, hframe] at h1
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply, hc1, inv_one, one_smul]

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {ζ : ℍ[ℝ] → ℂ}

/-- A defining function of a link vanishes to the first order only along a curve that meets the link
without being tangent to it. -/
theorem deriv_definingFunction_ne_zero (hζ : IsDefiningFunction Γ ζ)
    {γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {s : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 3) γ s) {i : Fin n} {t : ℝ} (h : γ s = Γ.link i t)
    (hn : ∀ c : ℝ, mfderiv 𝓘(ℝ) (𝓡 3) γ s (1 : ℝ) ≠
      c • mfderiv 𝓘(ℝ) (𝓡 3) (Γ.link i) t (1 : ℝ)) :
    deriv (fun s => ζ (toQuaternion (γ s))) s ≠ 0 := by
  have hu : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖toQuaternion (x : EuclideanSpace ℝ (Fin 4))‖ = 1 := fun x =>
    (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 x.2)
  have hl : MDifferentiableAt 𝓘(ℝ) (𝓡 3) (Γ.link i) t :=
    (Γ.link.contMDiff i).mdifferentiableAt (by simp)
  obtain ⟨h1, h2⟩ := hasDerivAt_comp_of_smoothOn hζ.1 (hasDerivAt_toQuaternion hγ) fun s => hu (γ s)
  obtain ⟨h3, h4⟩ := hasDerivAt_comp_of_smoothOn hζ.1 (hasDerivAt_toQuaternion hl) fun s =>
    hu (Γ.link i s)
  have h5 : (fun s => ζ (toQuaternion (Γ.link i s))) = fun _ => 0 := funext fun s =>
    (hζ.2.1 _ (hu _)).2 ⟨i, s, rfl⟩
  rw [h5] at h4
  have hA : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x = y →
      ∀ (u : TangentSpace (𝓡 3) x) (u' : TangentSpace (𝓡 3) y) (c : ℝ),
        toQuaternion (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val x u) =
          c • toQuaternion (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val y u') →
        u = c • u' := by
    rintro x _ rfl u u' c hc
    refine Manifold.injective_mfderiv_coe_sphere x
      (Quaternion.linearIsometryEquivTuple.symm.injective (hc.trans ?_))
    rw [map_smul]
    exact (map_smul Quaternion.linearIsometryEquivTuple.symm c _).symm
  have h0 : toQuaternion (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val (Γ.link i t)
      (mfderiv 𝓘(ℝ) (𝓡 3) (Γ.link i) t (1 : ℝ))) ≠ 0 := fun h7 => by
    have h8 := hA _ _ rfl _ 0 0 (h7.trans (zero_smul ℝ _).symm)
    rw [zero_smul] at h8
    exact Γ.link.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring h8)
  rw [h2.deriv]
  intro h6
  obtain ⟨c, hc⟩ := exists_smul_of_frameDeriv (hu (Γ.link i t)) (hζ.2.2 i t) h3
    (by rw [← h]; exact h1) h0 (h4.unique (hasDerivAt_const t 0)) (by rw [← h]; exact h6)
  exact hn c (hA _ _ h _ _ c hc)

variable (Γ) in
/-- **The singular set lies in few small balls**: the part of the double cover over the link and the
arc is covered by about `1 / r` balls of radius `r`. -/
theorem exists_cover_singularSet (hζ : IsDefiningFunction Γ ζ) : ∃ C : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1,
    ∃ s : Finset (ℍ[ℝ] × ℂ), s.card * r ≤ C ∧ ∀ x w, x ∈ Γ.singularSet → w ^ 2 = ζ x →
      ∃ p ∈ s, ‖(x, w) - p‖ ≤ r := by
  have hu : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖toQuaternion (x : EuclideanSpace ℝ (Fin 4))‖ = 1 := fun x =>
    (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 x.2)
  have hs : ∀ γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ →
      ContDiff ℝ ∞ fun s => toQuaternion (γ s) := fun γ hγ =>
    Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.comp
      (contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp hγ))
  let c (s : ℝ) : ℍ[ℝ] := toQuaternion (Γ.arc s)
  let f (s : ℝ) : ℂ := ζ (c s)
  have hc : ContDiff ℝ ∞ c := hs _ Γ.contMDiff_arc
  have hf : ContDiff ℝ ∞ f := by
    have h := hζ.1.comp_contDiff hc fun s => by simp [c, hu]
    rwa [show (fun x => ζ (‖x‖⁻¹ • x)) ∘ c = f from funext fun s => by simp [f, c, hu]] at h
  obtain ⟨i, j, t₀, t₁, -, h0, h1, hn0, hn1⟩ := Γ.exists_ends
  let d (e : Bool) (s : ℝ) : ℝ := bif e then s / 2 else 1 - s / 2
  have hd (e : Bool) : ContDiff ℝ ∞ (d e) := by
    cases e
    · exact contDiff_const.sub (contDiff_id.div_const 2)
    · exact contDiff_id.div_const 2
  have hK : ∀ e, ∃ K : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v w : ℂ,
      v ^ 2 = f (d e (s ^ 2)) → w ^ 2 = f (d e (t ^ 2)) →
        ‖(c (d e (s ^ 2)), v) - (c (d e (t ^ 2)), w)‖ ≤ K * |s - t| ∨
          ‖(c (d e (s ^ 2)), v) - (c (d e (t ^ 2)), -w)‖ ≤ K * |s - t| := by
    intro e
    refine exists_norm_sub_le_of_sq (c := c ∘ d e) (f := f ∘ d e)
      ((hc.comp (hd e)).of_le (by simp)) ((hf.comp (hd e)).of_le (by simp)) ?_ ?_ fun s hs => ?_
    · cases e
      · exact (hζ.2.1 _ (hu _)).2 ⟨j, t₁, by simp [d, h1]⟩
      · exact (hζ.2.1 _ (hu _)).2 ⟨i, t₀, by simp [d, h0]⟩
    · have h2 : HasDerivAt (d e) (bif e then 1 / 2 else -(1 / 2)) 0 := by
        cases e
        · exact ((hasDerivAt_id (0 : ℝ)).div_const 2).const_sub 1
        · exact (hasDerivAt_id (0 : ℝ)).div_const 2
      rw [((hf.differentiable (by simp) (d e 0)).hasDerivAt.scomp 0 h2).deriv]
      refine smul_ne_zero (by cases e <;> norm_num) ?_
      have hm (s : ℝ) := Γ.contMDiff_arc.mdifferentiableAt (x := s) (by simp)
      cases e
      · rw [show d false 0 = 1 by simp [d]]
        exact deriv_definingFunction_ne_zero hζ (hm 1) h1 hn1
      · rw [show d true 0 = 0 by simp [d]]
        exact deriv_definingFunction_ne_zero hζ (hm 0) h0 hn0
    · intro h
      obtain ⟨k, t, h2⟩ := (hζ.2.1 _ (hu _)).1 h
      refine Γ.arc_ne_link (d e s) ?_ k t
        (Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective h2))
      cases e
      all_goals
        simp only [d, cond_false, cond_true]
        exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
  choose K hK using hK
  choose ρ hρ using fun z : ℂ => IsAlgClosed.exists_pow_nat_eq z two_pos
  choose L hL using fun i => ((hs (Γ.link i) (Γ.link.contMDiff i)).comp
    (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.pi * t)).contDiffOn
      |>.exists_lipschitzOnWith (by simp) (convex_Icc (0 : ℝ) 1) isCompact_Icc
  let p : Fin n ⊕ Bool → Bool → ℝ → ℍ[ℝ] × ℂ := Sum.elim
    (fun i _ t => (toQuaternion (Γ.link i (2 * Real.pi * t)), 0))
    fun e b t => (c (d e (t ^ 2)), bif b then ρ (f (d e (t ^ 2))) else -ρ (f (d e (t ^ 2))))
  obtain ⟨C, hC⟩ := exists_cover_of_curves p (Sum.elim (fun i => L i) K)
    (A := {z | z.1 ∈ Γ.singularSet ∧ z.2 ^ 2 = ζ z.1}) fun ⟨x, w⟩ ⟨hx, hw⟩ => by
      dsimp only at hx hw
      rcases hx with ⟨i, t, rfl⟩ | ⟨s, hs, rfl⟩
      · obtain ⟨y, hy, hty⟩ := (Γ.link.periodic i).exists_mem_Ico₀ Real.two_pi_pos t
        have hy1 : y / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hy.1 Real.two_pi_pos.le,
          div_le_one_of_le₀ hy.2.le Real.two_pi_pos.le⟩
        refine ⟨.inl i, y / (2 * Real.pi), hy1, fun t' ht' => ⟨true, ?_⟩⟩
        have h2 := (hL i).norm_sub_le hy1 ht'
        rw [Function.comp_apply, Function.comp_apply, mul_div_cancel₀ _ Real.two_pi_pos.ne',
          ← hty] at h2
        rw [(hζ.2.1 _ (hu _)).2 ⟨i, t, rfl⟩] at hw
        rw [pow_eq_zero_iff two_ne_zero |>.1 hw]
        refine norm_prod_le_iff.2 ⟨h2, ?_⟩
        simpa [p] using mul_nonneg (L i).2 (abs_nonneg _)
      · obtain ⟨e, σ, hσ, rfl⟩ : ∃ e, ∃ σ ∈ Icc (0 : ℝ) 1, d e (σ ^ 2) = s := by
          rcases le_total s (1 / 2) with h | h
          · refine ⟨true, √(2 * s), ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 (by linarith)⟩, ?_⟩
            rw [Real.sq_sqrt (by linarith [hs.1])]
            simp [d]
          · refine ⟨false, √(2 * (1 - s)), ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 (by linarith)⟩,
              ?_⟩
            rw [Real.sq_sqrt (by linarith [hs.2])]
            simp [d]
        exact ⟨.inr e, σ, hσ, fun t ht => (hK e σ hσ t ht w _ hw (hρ _)).elim
          (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩⟩
  exact ⟨C, fun r hr => (hC r hr).imp fun s h => ⟨h.1, fun x w hx hw => h.2 (x, w) ⟨hx, hw⟩⟩⟩

end FurtherProofs.InstantonKnot

end

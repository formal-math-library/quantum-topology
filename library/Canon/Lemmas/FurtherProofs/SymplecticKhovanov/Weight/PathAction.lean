/-
The action of paths between points of an exact submanifold.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.TamedSolution
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Moved
import Canon.Lemmas.FloerAnalysis.REG.Removal.Movement
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Kahler
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.RegularFibre

/-!
# The action of short paths

Let the Liouville form restrict to a submanifold as the differential of a function `k`.  The action
of a path between two of its points is the integral of the Liouville form less the change of `k`.
It is at most a constant times the square of the length.

## Main definitions

* `SymplecticKhovanov.IsSquarePrimitive k W C`: on `W` the function `k` changes like the Liouville
  form.

## Main results

* `SymplecticKhovanov.IsSquarePrimitive.abs_action_le`: the isoperimetric inequality.
* `SymplecticKhovanov.exists_isSquarePrimitive`: compact parts of exact submanifolds.
-/

open Set Filter Function HeegaardFloer EmbeddedKahler FloerAnalysis SeidelSmith MeasureTheory
open FloerAnalysis.TorusChart (coordIm coordIm_eq_zero_iff)
open scoped Manifold ContDiff InnerProductSpace Topology

noncomputable section

namespace SymplecticKhovanov

section Form

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem abs_liouvilleForm_le (v w : E) : |liouvilleForm v w| ≤ ‖v‖ * ‖w‖ / 2 := by
  rw [liouvilleForm, abs_div, abs_two]
  gcongr
  exact (Complex.abs_im_le_norm _).trans (norm_inner_le_norm v w)

theorem liouvilleForm_sub_left (v v' w : E) :
    liouvilleForm (v - v') w = liouvilleForm v w - liouvilleForm v' w := by
  simp only [liouvilleForm, symplecticForm, inner_sub_left, Complex.sub_im, sub_div]

/-- The Liouville form at a point as a linear form. -/
theorem liouvilleForm_eq (v w : E) : liouvilleForm v w = (1 / 2 : ℝ) * imInner E v w := by
  rw [imInner_apply, liouvilleForm, symplecticForm, one_div_mul_eq_div]

/-- An injective derivative bounds the distance of the arguments by that of the values. -/
theorem exists_eventually_norm_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {g : F → E} {g' : F →L[ℝ] E} {a : F} (hg : HasStrictFDerivAt g g' a)
    (hinj : Injective g') :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (a, a), ‖p.1 - p.2‖ ≤ C * ‖g p.1 - g p.2‖ := by
  obtain ⟨K, hK0, hK⟩ := LinearMap.exists_antilipschitzWith (g' : F →ₗ[ℝ] E)
    (LinearMap.ker_eq_bot.2 hinj)
  have hK0' : (0 : ℝ) < K := hK0
  refine ⟨2 * K, by positivity, ?_⟩
  filter_upwards [hg.isLittleO.def (c := 1 / (2 * K)) (by positivity)] with p hp
  have h1 : ‖p.1 - p.2‖ ≤ K * ‖g' (p.1 - p.2)‖ := by
    simpa [dist_eq_norm] using hK.le_mul_dist (p.1 - p.2) 0
  have h2 : ‖g' (p.1 - p.2)‖ ≤ ‖g p.1 - g p.2‖ + 1 / (2 * K) * ‖p.1 - p.2‖ := by
    have h3 := norm_sub_le (g p.1 - g p.2) (g p.1 - g p.2 - g' (p.1 - p.2))
    rw [sub_sub_cancel] at h3
    linarith
  have h3 : K * ‖g' (p.1 - p.2)‖ ≤ K * ‖g p.1 - g p.2‖ + 1 / 2 * ‖p.1 - p.2‖ := by
    refine (mul_le_mul_of_nonneg_left h2 hK0'.le).trans_eq ?_
    field_simp
  linarith

/-- On the subset `W` the function `k` changes like the Liouville form, up to `C` times the square
of the distance. -/
def IsSquarePrimitive (k : E → ℝ) (W : Set E) (C : ℝ) : Prop :=
  ∀ p ∈ W, ∀ q ∈ W, |k q - k p - liouvilleForm p (q - p)| ≤ C * ‖q - p‖ ^ 2

namespace IsSquarePrimitive

variable {k : E → ℝ} {W : Set E} {C : ℝ}

/-- **The isoperimetric inequality.**  The action of a path between points of `W` is at most a
constant times the square of its length. -/
theorem abs_action_le [CompleteSpace E] (h : IsSquarePrimitive k W C) (hC : 0 ≤ C) {a b : ℝ}
    (hab : a ≤ b) {γ γ' : ℝ → E} (hγ : ContinuousOn γ (Icc a b)) (hγ' : ContinuousOn γ' (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t) (ha : γ a ∈ W) (hb : γ b ∈ W) :
    |(∫ t in a..b, liouvilleForm (γ t) (γ' t)) - (k (γ b) - k (γ a))| ≤
      (C + 1 / 2) * (∫ t in a..b, ‖γ' t‖) ^ 2 := by
  set I := ∫ t in a..b, ‖γ' t‖ with hI
  have hi := hγ'.intervalIntegrable_of_Icc (μ := volume) hab
  have h1 : ∫ x in a..b, γ' x = γ b - γ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hγ hd hi
  have h2 : ∀ t ∈ Icc a b, ‖γ t - γ a‖ ≤ I := fun t ht =>
    norm_sub_le_integral_norm_deriv hab hγ hd hγ' (left_mem_Icc.2 hab) ht
  have h3 : ContinuousOn (fun t => liouvilleForm (γ t - γ a) (γ' t)) (Icc a b) := by
    simp only [liouvilleForm, symplecticForm]
    fun_prop
  have h4 : (∫ t in a..b, liouvilleForm (γ t) (γ' t)) =
      (∫ t in a..b, liouvilleForm (γ t - γ a) (γ' t)) + liouvilleForm (γ a) (γ b - γ a) := by
    have h5 : ContinuousOn (fun t => imInner E (γ a) (γ' t)) (Icc a b) := by fun_prop
    rw [← h1, liouvilleForm_eq, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hi,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        (h3.intervalIntegrable_of_Icc hab) ((h5.intervalIntegrable_of_Icc hab).const_mul _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [liouvilleForm_sub_left, ← liouvilleForm_eq, sub_add_cancel]
  have h5 : |∫ t in a..b, liouvilleForm (γ t - γ a) (γ' t)| ≤ I / 2 * I := by
    rw [← Real.norm_eq_abs]
    refine le_trans ?_ (intervalIntegral.integral_const_mul (I / 2) fun t => ‖γ' t‖).le
    refine intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hab
      (ae_of_all _ fun t ht => ?_) ((hγ'.norm.intervalIntegrable_of_Icc hab).const_mul _)
    refine (abs_liouvilleForm_le _ _).trans ?_
    rw [mul_div_right_comm]
    gcongr
    exact h2 t (Ioc_subset_Icc_self ht)
  have h6 := h _ ha _ hb
  have h7 : C * ‖γ b - γ a‖ ^ 2 ≤ C * I ^ 2 := by
    gcongr
    exact h2 b (right_mem_Icc.2 hab)
  rw [h4]
  rw [abs_le] at h5 h6 ⊢
  constructor <;> linarith

/-- Along a curve in `W` the derivative of `k` is the value of the Liouville form. -/
theorem hasDerivAt (h : IsSquarePrimitive k W C) {γ : ℝ → E} {v : E} {t : ℝ} (hγ : HasDerivAt γ v t)
    (hW : ∀ᶠ r in 𝓝 t, γ r ∈ W) : HasDerivAt (fun r => k (γ r)) (liouvilleForm (γ t) v) t := by
  have h1 : HasDerivAt (fun r => (1 / 2 : ℝ) * imInner E (γ t) (γ r)) (liouvilleForm (γ t) v) t :=
    (((imInner E (γ t)).hasFDerivAt.comp_hasDerivAt t hγ).const_mul _).congr_deriv
      (liouvilleForm_eq _ _).symm
  have h2 : (fun r => ‖γ r - γ t‖ ^ 2) =o[𝓝 t] fun r => r - t :=
    (hγ.hasFDerivAt.isBigO_sub.norm_norm.pow 2).trans_isLittleO
      (Asymptotics.isLittleO_pow_sub_sub t one_lt_two)
  have h3 : (fun r => k (γ r) - k (γ t) - liouvilleForm (γ t) (γ r - γ t)) =o[𝓝 t]
      fun r => r - t := by
    refine Asymptotics.IsBigO.trans_isLittleO (.of_bound C ?_) h2
    filter_upwards [hW] with r hr
    rw [norm_pow, norm_norm]
    exact h _ hW.self_of_nhds _ hr
  rw [hasDerivAt_iff_isLittleO] at h1 ⊢
  refine (h3.add h1).congr_left fun r => ?_
  rw [liouvilleForm_eq, map_sub]
  ring

end IsSquarePrimitive

end Form

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E}
  {L W : Set M} {k : M → ℝ}

variable (hι : IsKahlerEmbedding (d := d) ι) (hL : GLUB.IsFlattened (d := d) L)
  (hk : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ k)
  (hkL : ∀ m ∈ L, ∀ v ∈ tangentVectors (d := d) L m,
    liouvilleForm (ι m) (differentialAt (d := d) ι m v) = derivAt k m v)

include hι hL hk hkL

/-- Near a point the primitive changes like the Liouville form, up to the square of the distance. -/
theorem exists_eventually_abs_sub_le {x : M} (hx : x ∈ L) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 (x, x), z.1 ∈ L → z.2 ∈ L →
      |k z.2 - k z.1 - liouvilleForm (ι z.1) (ι z.2 - ι z.1)| ≤ C * ‖ι z.2 - ι z.1‖ ^ 2 := by
  obtain ⟨φ, hφ, hxφ, hφL⟩ := hL x hx
  set g : (Fin d → ℂ) → E := fun a => ι (φ.symm a) with hg
  set κ : (Fin d → ℂ) → ℝ := fun a => k (φ.symm a) with hκ
  have hφs := contMDiffOn_symm_of_mem_maximalAtlas hφ
  have hgs : ContDiffOn ℝ ∞ g φ.target := (hι.1.contMDiff.comp_contMDiffOn hφs).contDiffOn
  have hκs : ContDiffOn ℝ ∞ κ φ.target := (hk.comp_contMDiffOn hφs).contDiffOn
  have hφd : ∀ a ∈ φ.target, HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ.symm a
      (Orientation.invDeriv φ a) := fun a ha =>
    ((hφs.contMDiffAt (φ.open_target.mem_nhds ha)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hgd : ∀ a ∈ φ.target, HasFDerivAt g
      ((differentialAt (d := d) ι (φ.symm a)).comp (Orientation.invDeriv φ a)) a := fun a ha =>
    (((hι.1.contMDiff (φ.symm a)).mdifferentiableAt (by simp)).hasMFDerivAt.comp a
      (hφd a ha)).hasFDerivAt
  have hκd : ∀ a ∈ φ.target, HasFDerivAt κ
      ((derivAt k (φ.symm a) : (Fin d → ℂ) →L[ℝ] ℝ).comp (Orientation.invDeriv φ a)) a :=
    fun a ha => (((hk (φ.symm a)).mdifferentiableAt (by simp)).hasMFDerivAt.comp a
      (hφd a ha)).hasFDerivAt
  -- the derivatives agree in real directions
  have hd : ∀ a ∈ φ.target, coordIm d a = 0 → ∀ v, coordIm d v = 0 →
      fderiv ℝ κ a v = liouvilleForm (g a) (fderiv ℝ g a v) := fun a ha har v hv => by
    have hz : φ.symm a ∈ φ.source := φ.map_target ha
    have h0 : ∀ z ∈ φ.source, z ∈ L ↔
        φ z ∈ LinearMap.ker (coordIm d : (Fin d → ℂ) →ₗ[ℝ] Fin d → ℝ) := fun z hz =>
      (hφL z hz).trans coordIm_eq_zero_iff.symm
    have hzL : φ.symm a ∈ L := (h0 _ hz).2 (by rwa [φ.right_inv ha])
    have h1 : Orientation.invDeriv φ a v ∈ tangentVectors L (φ.symm a) := by
      rw [Orientation.tangentVectors_eq_of_isFlatIn hφ h0 hz hzL, φ.right_inv ha]
      exact mem_image_of_mem _ hv
    rw [(hκd a ha).fderiv, (hgd a ha).fderiv]
    exact (hkL _ hzL _ h1).symm
  -- bounds near the point
  have hx' : φ x ∈ φ.target := φ.map_source hxφ
  have hnhds : φ.target ∈ 𝓝 (φ x) := φ.open_target.mem_nhds hx'
  obtain ⟨C₁, hC₁, h₁⟩ := exists_eventually_norm_sub_le
    (((hgs.contDiffAt hnhds).hasStrictFDerivAt (by simp))) (by
      rw [(hgd _ hx').fderiv]
      refine (injective_mfderiv_of_isKahlerEmbedding hι _).comp fun v w h => ?_
      have h1 := (Orientation.mdifferentiable_chart hφ).comp_symm_deriv hx'
      have h2 := fun u => DFunLike.congr_fun h1 u
      exact (h2 v).symm.trans ((congrArg _ h).trans (h2 w)))
  set C₂ := ‖fderiv ℝ g (φ x)‖ + 1 with hC₂
  have h₂ : ∀ᶠ a in 𝓝 (φ x), a ∈ φ.target ∧ ‖fderiv ℝ g a‖ ≤ C₂ := by
    refine (eventually_mem_set.2 hnhds).and ?_
    have h3 : ContinuousAt (fun a => ‖fderiv ℝ g a‖) (φ x) :=
      ((hgs.continuousOn_fderiv_of_isOpen φ.open_target (by simp)).continuousAt hnhds).norm
    exact (h3.eventually_lt_const (lt_add_one _)).mono fun _ => le_of_lt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 h₂
  have h₃ : Tendsto (fun z : M × M => (φ z.1, φ z.2)) (𝓝 (x, x)) (𝓝 (φ x, φ x)) :=
    ((φ.continuousAt hxφ).comp continuousAt_fst).prodMk ((φ.continuousAt hxφ).comp continuousAt_snd)
  refine ⟨C₂ ^ 2 / 2 * C₁ ^ 2, ?_⟩
  filter_upwards [h₃.eventually h₁, h₃.eventually (prod_mem_nhds (Metric.ball_mem_nhds _ hr)
    (Metric.ball_mem_nhds _ hr)), prod_mem_nhds (φ.open_source.mem_nhds hxφ)
    (φ.open_source.mem_nhds hxφ)] with z hz₁ hz₂ hz₃ hzL hzL'
  -- the segment between the two points in the chart
  set a := φ z.1 with ha
  set v := φ z.2 - a with hv
  have haL : coordIm d a = 0 := coordIm_eq_zero_iff.2 ((hφL _ hz₃.1).1 hzL)
  have hvL : coordIm d v = 0 := by
    rw [hv, map_sub, haL, sub_zero]
    exact coordIm_eq_zero_iff.2 ((hφL _ hz₃.2).1 hzL')
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, a + t • v ∈ Metric.ball (φ x) r := fun t ht =>
    (convex_ball (φ x) r).add_smul_sub_mem hz₂.1 hz₂.2 ht
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => a + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add a
  have hgseg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => g (a + t • v))
      (fderiv ℝ g (a + t • v) v) t := fun t ht =>
    HasFDerivAt.comp_hasDerivAt (l := g) t
      (hgd _ (hball _ (hseg t ht)).1).differentiableAt.hasFDerivAt (hline t)
  have hκseg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => κ (a + t • v))
      (fderiv ℝ κ (a + t • v) v) t := fun t ht =>
    HasFDerivAt.comp_hasDerivAt (l := κ) t
      (hκd _ (hball _ (hseg t ht)).1).differentiableAt.hasFDerivAt (hline t)
  have hmove : ∀ t ∈ Icc (0 : ℝ) 1, ‖g (a + t • v) - g a‖ ≤ C₂ * ‖v‖ := fun t ht => by
    refine ((convex_ball (φ x) r).norm_image_sub_le_of_norm_fderiv_le
      (fun b hb => (hgd b (hball b hb).1).differentiableAt) (fun b hb => (hball b hb).2) hz₂.1
      (hseg t ht)).trans ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg v) ht.2) (by positivity)
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => κ (a + t • v) - (1 / 2 : ℝ) * imInner E (g a) (g (a + t • v)))
    (C := C₂ ^ 2 / 2 * ‖v‖ ^ 2)
    (fun t ht => ((hκseg t ht).sub (((imInner E (g a)).hasFDerivAt.comp_hasDerivAt t
      (hgseg t ht)).const_mul _)).hasDerivWithinAt) fun t ht => by
    have ht' := Ico_subset_Icc_self ht
    obtain ⟨h4, h5⟩ := hball _ (hseg t ht')
    have h6 : ‖fderiv ℝ g (a + t • v) v‖ ≤ C₂ * ‖v‖ := (ContinuousLinearMap.le_of_opNorm_le _ h5 v)
    rw [hd _ h4 (by rw [map_add, map_smul, haL, hvL, smul_zero, add_zero]) v hvL,
      ← liouvilleForm_eq, ← liouvilleForm_sub_left, Real.norm_eq_abs]
    refine (abs_liouvilleForm_le _ _).trans ?_
    calc ‖g (a + t • v) - g a‖ * ‖fderiv ℝ g (a + t • v) v‖ / 2
        ≤ C₂ * ‖v‖ * (C₂ * ‖v‖) / 2 := by gcongr; exact hmove t ht'
      _ = C₂ ^ 2 / 2 * ‖v‖ ^ 2 := by ring
  have h4 : g a = ι z.1 := congrArg ι (φ.left_inv hz₃.1)
  have h5 : g (a + (1 : ℝ) • v) = ι z.2 := by
    rw [one_smul, hv, add_sub_cancel]
    exact congrArg ι (φ.left_inv hz₃.2)
  have h6 : κ a = k z.1 := congrArg k (φ.left_inv hz₃.1)
  have h7 : κ (a + (1 : ℝ) • v) = k z.2 := by
    rw [one_smul, hv, add_sub_cancel]
    exact congrArg k (φ.left_inv hz₃.2)
  have h8 : ‖v‖ ≤ C₁ * ‖ι z.2 - ι z.1‖ := by
    have h9 : ‖a - φ z.2‖ ≤ C₁ * ‖g a - g (φ z.2)‖ := hz₁
    rw [norm_sub_rev, norm_sub_rev (g a), h4] at h9
    rwa [show g (φ z.2) = ι z.2 from congrArg ι (φ.left_inv hz₃.2)] at h9
  simp only [h5, h7, zero_smul, add_zero, h4, h6, Real.norm_eq_abs] at key
  rw [liouvilleForm_eq, map_sub, mul_sub, sub_sub_sub_comm]
  refine key.trans ?_
  rw [mul_assoc, ← mul_pow]
  gcongr

/-- **Compact parts of exact submanifolds** have a primitive of the Liouville form. -/
theorem exists_isSquarePrimitive (hW : IsCompact W) (hWL : W ⊆ L) :
    ∃ (k' : E → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ m, k' (ι m) = k m) ∧ IsSquarePrimitive k' (ι '' W) C := by
  have key : ∃ C : ℝ, ∀ z ∈ W ×ˢ W,
      |k z.2 - k z.1 - liouvilleForm (ι z.1) (ι z.2 - ι z.1)| ≤ C * ‖ι z.2 - ι z.1‖ ^ 2 := by
    refine (hW.prod hW).induction_on (p := fun S => ∃ C : ℝ, ∀ z ∈ S,
      |k z.2 - k z.1 - liouvilleForm (ι z.1) (ι z.2 - ι z.1)| ≤ C * ‖ι z.2 - ι z.1‖ ^ 2)
      ⟨0, by simp⟩ ?_ ?_ ?_
    · rintro S T hST ⟨C, hC⟩
      exact ⟨C, fun z hz => hC z (hST hz)⟩
    · rintro S T ⟨C, hC⟩ ⟨C', hC'⟩
      refine ⟨max C C', ?_⟩
      rintro z (hz | hz)
      · exact (hC z hz).trans (by gcongr; exact le_max_left C C')
      · exact (hC' z hz).trans (by gcongr; exact le_max_right C C')
    · rintro ⟨p, q⟩ ⟨hp, hq⟩
      by_cases hpq : p = q
      · obtain rfl : p = q := hpq
        obtain ⟨C, hC⟩ := exists_eventually_abs_sub_le hι hL hk hkL (hWL hp)
        refine ⟨_, inter_mem_nhdsWithin _ hC, C, fun z hz => hz.2 (hWL hz.1.1) (hWL hz.1.2)⟩
      · have hne : ‖ι q - ι p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 fun h =>
          hpq (hι.1.isEmbedding.injective h).symm)
        have hιc := hι.1.isEmbedding.continuous
        have h1 : Continuous fun z : M × M => ‖ι z.2 - ι z.1‖ := by fun_prop
        have h2 : Continuous fun z : M × M =>
            |k z.2 - k z.1 - liouvilleForm (ι z.1) (ι z.2 - ι z.1)| := by
          have hkc := hk.continuous
          simp only [liouvilleForm, symplecticForm]
          fun_prop
        have h3 : ContinuousAt (fun z : M × M => |k z.2 - k z.1 -
            liouvilleForm (ι z.1) (ι z.2 - ι z.1)| / ‖ι z.2 - ι z.1‖ ^ 2) (p, q) :=
          h2.continuousAt.div (h1.pow 2).continuousAt (pow_ne_zero 2 hne)
        obtain ⟨B, hB⟩ := exists_gt (|k q - k p - liouvilleForm (ι p) (ι q - ι p)| /
          ‖ι q - ι p‖ ^ 2)
        replace hB := h3.eventually_lt_const hB
        refine ⟨_, mem_nhdsWithin_of_mem_nhds (hB.and (h1.continuousAt.eventually_ne hne)), B,
          fun z hz => (div_le_iff₀ ?_).1 hz.1.le⟩
        have := hz.2
        positivity
  obtain ⟨C, hC⟩ := key
  have hk' : ∀ m, extend ι k 0 (ι m) = k m := hι.1.isEmbedding.injective.extend_apply k 0
  refine ⟨extend ι k 0, max C 0, le_max_right C 0, hk', ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  rw [hk', hk']
  refine (hC (p, q) ⟨hp, hq⟩).trans ?_
  gcongr
  exact le_max_left C 0

end SymplecticKhovanov

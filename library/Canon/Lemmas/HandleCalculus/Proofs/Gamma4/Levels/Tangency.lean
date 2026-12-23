/-
Tangencies, regular levels and sheets of a marked ball, read in any of its markings.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Sides

/-!
# Tangencies of a marked ball

A marked ball is the sublevel set of the function of any of its markings, whose differential
vanishes nowhere on the boundary. Tangencies, their signs and regular levels can be read in any
marking. A sheet lies between two neighbouring levels.

## Main results

* `HandleCalculus.Gamma4.isTangency_image_iff`
* `HandleCalculus.Gamma4.isRegularLevel_image_iff`
* `HandleCalculus.Gamma4.isValid_of_separated`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (sqNorm contDiff_sqNorm)

variable (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ))

/-- The function of a marking is smooth. -/
theorem contDiff_ballFun : ContDiff ℝ ∞ (ballFun φ) :=
  (contDiff_sqNorm.comp φ.symm.contDiff).sub contDiff_const

/-- The function of a marking is smooth in time and point along a path. -/
theorem IsDiffeoPath.contDiff_ballFun {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hΦ : IsDiffeoPath Φ) :
    ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => ballFun (Φ q.1) q.2 :=
  (contDiff_sqNorm.comp hΦ.contDiff_symm).sub contDiff_const

/-- The marked ball is where the function is nonpositive. -/
theorem image_unitBall_eq : φ '' unitBall = {p | ballFun φ p ≤ 0} := by
  ext p
  refine ⟨?_, fun (h : sqNorm (φ.symm p) - 1 ≤ 0) =>
    ⟨φ.symm p, sub_nonpos.1 h, φ.apply_symm_apply p⟩⟩
  rintro ⟨q, hq, rfl⟩
  show sqNorm (φ.symm (φ q)) - 1 ≤ 0
  rw [φ.symm_apply_apply]
  exact sub_nonpos.2 hq

/-- The function of a marking has nonzero differential at its zeros. -/
theorem fderiv_ballFun_ne_zero {x : ℂ × ℝ} (hx : ballFun φ x = 0) :
    fderiv ℝ (ballFun φ) x ≠ 0 := fun h0 => by
  have hφ := φ.contDiff.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hn : sqNorm (φ.symm x) = 1 := sub_eq_zero.1 hx
  have e : (fun q => ballFun φ (φ q)) = fun q => sqNorm q - 1 := funext fun q => by
    simp [ballFun]
  have h1 := ((contDiff_ballFun φ).differentiable (by simp) _).hasFDerivAt.comp (φ.symm x)
    (hφ (φ.symm x)).hasFDerivAt
  rw [φ.apply_symm_apply, h0, ContinuousLinearMap.zero_comp, comp_def, e] at h1
  set q := φ.symm x
  have h2 : HasDerivAt (fun s : ℝ => sqNorm (s • q) - 1) 0 1 := by
    have := h1.comp_hasDerivAt_of_eq (f := fun s : ℝ => s • q) (1 : ℝ)
      ((hasDerivAt_id (1 : ℝ)).smul_const q) (one_smul ℝ q).symm
    simpa [comp_def] using this
  have h3 : HasDerivAt (fun s : ℝ => sqNorm (s • q) - 1) (2 * sqNorm q) 1 := by
    have e' : (fun s : ℝ => sqNorm (s • q) - 1) = fun s : ℝ => s ^ 2 * sqNorm q - 1 :=
      funext fun s => by
        simp only [sqNorm, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs, smul_eq_mul]
        ring
    rw [e']
    simpa using (((hasDerivAt_pow 2 (1 : ℝ)).mul_const (sqNorm q)).sub_const 1)
  have := h2.unique h3
  rw [hn] at this
  norm_num at this

/-- Near a zero there are negative and positive values of the function, in the directions in
which it falls and rises. -/
theorem eventually_neg_of_fderiv_neg {F : ℂ × ℝ → ℝ} {x v : ℂ × ℝ} (hF : DifferentiableAt ℝ F x)
    (hx : F x = 0) (hv : fderiv ℝ F x v < 0) : ∀ᶠ s : ℝ in 𝓝[>] 0, F (x + s • v) < 0 := by
  have h : HasDerivAt (fun s : ℝ => F (x + s • v)) (fderiv ℝ F x v) 0 := by
    have := hF.hasFDerivAt.comp_hasDerivAt_of_eq (f := fun s : ℝ => x + s • v) (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x) (by simp)
    simpa [comp_def] using this
  have := (hasDerivAt_iff_tendsto_slope.1 h).mono_left
    (nhdsWithin_mono 0 fun s (hs : (0 : ℝ) < s) => hs.ne') |>.eventually_lt_const hv
  filter_upwards [this, self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
  rw [slope_def_field] at hs
  simpa [hx, div_lt_iff₀ hs0] using hs

/-- The boundary of a marked ball is the zero set of the function. -/
theorem frontier_image_unitBall : frontier (φ '' unitBall) = {p | ballFun φ p = 0} := by
  have hc := (contDiff_ballFun φ).continuous
  refine subset_antisymm (image_unitBall_eq φ ▸ frontier_le_subset_eq hc continuous_const)
    fun p (hp : ballFun φ p = 0) => ?_
  rw [image_unitBall_eq]
  refine ⟨subset_closure (show ballFun φ p ≤ 0 from hp.le), fun hint => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, 0 < fderiv ℝ (ballFun φ) p v := by
    by_contra! h
    exact fderiv_ballFun_ne_zero φ hp (ContinuousLinearMap.ext fun v =>
      le_antisymm (h v) (by simpa using h (-v)))
  have h : ∀ᶠ s : ℝ in 𝓝[>] 0, -ballFun φ (p + s • v) < 0 :=
    eventually_neg_of_fderiv_neg (F := fun q => -ballFun φ q)
      ((contDiff_ballFun φ).differentiable (by simp) p).neg (by simp [hp])
      (by rw [fderiv_fun_neg]; simpa using hv)
  have h' : ∀ᶠ s : ℝ in 𝓝[>] 0, ballFun φ (p + s • v) ≤ 0 := by
    have ht : Tendsto (fun s : ℝ => p + s • v) (𝓝[>] 0) (𝓝 p) := by
      exact ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) p
        (by simp)).mono_left nhdsWithin_le_nhds
    exact ht.eventually (mem_interior_iff_mem_nhds.1 hint)
  obtain ⟨s, hs, hs'⟩ := (h.and h').exists
  linarith

/-- The boundary of a marked ball is compact. -/
theorem isCompact_frontier_image_unitBall : IsCompact (frontier (φ '' unitBall)) :=
  ((isCompact_unitBall.image φ.continuous).of_isClosed_subset isClosed_frontier
    (isCompact_unitBall.image φ.continuous).isClosed.frontier_subset)

variable {φ}

/-- Two markings of one ball have differentials falling in the same directions. -/
theorem fderiv_ballFun_nonpos_of_image_eq {φ' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (h : φ' '' unitBall = φ '' unitBall) {x v : ℂ × ℝ} (hx : ballFun φ x = 0)
    (hv : fderiv ℝ (ballFun φ) x v < 0) :
    ballFun φ' x = 0 ∧ fderiv ℝ (ballFun φ') x v ≤ 0 := by
  have hx' : ballFun φ' x = 0 := by
    have hm : x ∈ frontier (φ' '' unitBall) := by rw [h, frontier_image_unitBall]; exact hx
    rwa [frontier_image_unitBall] at hm
  refine ⟨hx', ?_⟩
  by_contra! hpos
  have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, -ballFun φ' (x + s • v) < 0 :=
    eventually_neg_of_fderiv_neg (F := fun q => -ballFun φ' q)
      ((contDiff_ballFun φ').differentiable (by simp) x).neg (by simp [hx'])
      (by rw [fderiv_fun_neg]; simpa using hpos)
  obtain ⟨s, hs, hs'⟩ := (h1.and (eventually_neg_of_fderiv_neg
    ((contDiff_ballFun φ).differentiable (by simp) x) hx hv)).exists
  have hm : x + s • v ∈ φ' '' unitBall := by
    rw [h, image_unitBall_eq]; exact hs'.le
  rw [image_unitBall_eq] at hm
  have : ballFun φ' (x + s • v) ≤ 0 := hm
  linarith

/-- **Tangencies are read in any marking.** -/
theorem isTangency_image_iff {x : ℂ × ℝ} {τ : ℝ} :
    IsTangency (φ '' unitBall) x τ ↔ ballFun φ x = 0 ∧
      (∀ a : ℂ, fderiv ℝ (ballFun φ) x (a, 0) = 0) ∧ 0 < τ * fderiv ℝ (ballFun φ) x (0, 1) := by
  refine ⟨?_, fun h => ⟨φ, rfl, h⟩⟩
  rintro ⟨φ', himg, hx, hh, hτ⟩
  have hx0 : ballFun φ x = 0 := by
    have hm : x ∈ frontier (φ '' unitBall) := by rw [← himg, frontier_image_unitBall]; exact hx
    rwa [frontier_image_unitBall] at hm
  set T := fderiv ℝ (ballFun φ') x
  set T' := fderiv ℝ (ballFun φ) x
  have hT : T (0, 1) ≠ 0 := fun h0 => by simp [h0] at hτ
  have key : ∀ (a : ℂ) (r : ℝ), r * T (0, 1) < 0 → T' (a, 0) + r * T' (0, 1) ≤ 0 := by
    intro a r hr
    have e : ((a, r) : ℂ × ℝ) = (a, 0) + r • ((0 : ℂ), (1 : ℝ)) := by simp
    have hv : T (a, r) < 0 := by
      rw [e, map_add, map_smul, hh a, zero_add]; exact hr
    have h2 : T' (a, r) ≤ 0 := (fderiv_ballFun_nonpos_of_image_eq himg.symm hx hv).2
    rwa [e, map_add, map_smul] at h2
  set r₀ : ℝ := -T (0, 1)
  have hr₀ : r₀ * T (0, 1) < 0 := by
    simp only [r₀, neg_mul, neg_neg_iff_pos]; exact mul_self_pos.2 hT
  have hhor : ∀ a : ℂ, T' (a, 0) = 0 := fun a => by
    have hle : ∀ b : ℂ, T' (b, 0) ≤ 0 := fun b => by
      by_contra! hb
      have h1 := key (((|r₀ * T' (0, 1)| + 1) / T' (b, 0)) • b) r₀ hr₀
      rw [show ((((|r₀ * T' (0, 1)| + 1) / T' (b, 0)) • b, 0) : ℂ × ℝ) =
        ((|r₀ * T' (0, 1)| + 1) / T' (b, 0)) • (b, (0 : ℝ)) by simp, map_smul, smul_eq_mul,
        div_mul_cancel₀ _ hb.ne'] at h1
      linarith [neg_abs_le (r₀ * T' (0, 1))]
    refine le_antisymm (hle a) ?_
    have := hle (-a)
    rwa [show ((-a, 0) : ℂ × ℝ) = -(a, (0 : ℝ)) by simp, map_neg, neg_nonpos] at this
  refine ⟨hx0, hhor, ?_⟩
  have hvert : T' (0, 1) ≠ 0 := fun h0 => fderiv_ballFun_ne_zero φ hx0 <| by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [show v = (v.1, 0) + v.2 • ((0 : ℂ), (1 : ℝ)) by simp]
    show T' _ = _
    rw [map_add, map_smul, hhor, h0]
    simp
  have h1 := key 0 r₀ hr₀
  rw [hhor, zero_add] at h1
  have h3 : 0 < T (0, 1) * T' (0, 1) := by
    rcases h1.lt_or_eq with h | h
    · simpa [r₀] using h
    · simp [r₀, hT, hvert] at h
  have h4 : 0 < (τ * T (0, 1)) * (T (0, 1) * T' (0, 1)) := mul_pos hτ h3
  refine (mul_pos_iff_of_pos_right (mul_self_pos.2 hT)).1 ?_
  calc (0 : ℝ) < τ * T (0, 1) * (T (0, 1) * T' (0, 1)) := h4
    _ = τ * T' (0, 1) * (T (0, 1) * T (0, 1)) := by ring

/-- A level is regular when the horizontal differential vanishes at none of its zeros. -/
theorem isRegularLevel_image_iff {z : ℝ} :
    IsRegularLevel (φ '' unitBall) z ↔
      ∀ x : ℂ, ballFun φ (x, z) = 0 → ∃ a : ℂ, fderiv ℝ (ballFun φ) (x, z) (a, 0) ≠ 0 := by
  refine ⟨fun h x hx => ?_, fun h x τ hx hz => ?_⟩
  · by_contra! hh
    refine h (x, z) (fderiv ℝ (ballFun φ) (x, z) (0, 1))
      (isTangency_image_iff.2 ⟨hx, hh, mul_self_pos.2 fun h0 => ?_⟩) rfl
    refine fderiv_ballFun_ne_zero φ hx (ContinuousLinearMap.ext fun v => ?_)
    rw [show v = (v.1, 0) + v.2 • ((0 : ℂ), (1 : ℝ)) by simp, map_add, map_smul, hh, h0]
    simp
  · obtain ⟨hx0, hh, -⟩ := isTangency_image_iff.1 hx
    obtain ⟨a, ha⟩ := h x.1 (by rw [← hz]; exact hx0)
    rw [← hz] at ha
    exact ha (hh a)

variable {A : Finset ℝ} {B : Set (ℂ × ℝ)} {x y : ℂ × ℝ}

/-- No level lies between two points of one sheet. -/
theorem notMem_uIcc_of_mem_sheet (hy : y ∈ sheet A B x) {z : ℝ} (hz : z ∈ uIcc x.2 y.2) :
    z ∉ A := by
  have hx : x ∈ sheet A B x :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩)
  obtain ⟨p, hp, rfl⟩ := (isPreconnected_connectedComponentIn.image Prod.snd
    continuous_snd.continuousOn).ordConnected.uIcc_subset (mem_image_of_mem _ hx)
    (mem_image_of_mem _ hy) hz
  exact (connectedComponentIn_subset _ _ hp).2

/-- The levels are valid if a level separates any two tangencies of opposite signs. -/
theorem isValid_of_separated (hreg : ∀ a ∈ A, IsRegularLevel B a)
    (hsep : ∀ y τ y' τ', IsTangency B y τ → IsTangency B y' τ' → τ * τ' < 0 →
      ∃ a ∈ A, a ∈ uIcc y.2 y'.2) : IsValid A B := by
  refine ⟨hreg, fun x _ _ => ?_⟩
  by_cases h : ∃ y ∈ sheet A B x, ∃ τ, IsTangency B y τ
  · obtain ⟨y, hy, τ, hτ⟩ := h
    refine ⟨τ, fun y' hy' τ' hτ' => ?_⟩
    by_contra! hle
    have hne : τ * τ' ≠ 0 := by
      obtain ⟨_, -, -, -, h1⟩ := hτ
      obtain ⟨_, -, -, -, h2⟩ := hτ'
      exact mul_ne_zero (left_ne_zero_of_mul h1.ne') (left_ne_zero_of_mul h2.ne')
    obtain ⟨a, ha, haz⟩ := hsep y τ y' τ' hτ hτ' (lt_of_le_of_ne hle hne)
    refine notMem_uIcc_of_mem_sheet (B := B) (x := y) (y := y') ?_ haz ha
    rwa [sheet, ← connectedComponentIn_eq hy]
  · exact ⟨1, fun y hy τ hτ => absurd ⟨y, hy, τ, hτ⟩ h⟩

end HandleCalculus.Gamma4

end

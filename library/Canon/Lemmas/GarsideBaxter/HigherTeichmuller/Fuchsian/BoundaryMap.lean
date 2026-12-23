/-
The equivariant map of the projective line between two cocompact Fuchsian representations.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.Coding
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Endpoints
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.FrameDirection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The boundary map of two cocompact representations

Let `ρ₀, ρ₁ : Γ → PSL₂(ℝ)` be discrete, faithful and cocompact.  Elements `g n` whose images
under `ρ₀` follow the ray of a frame `k` have images under `ρ₁` that run to infinity
exponentially by bounded steps, so their points of the disc converge, to a line that depends only
on the line `frameInfty k`.  The map so defined is continuous, equivariant and takes attracting
fixed lines to attracting fixed lines; the map in the other direction inverts it on the dense set of
these lines, so everywhere.

## Main definitions

* `GarsideBaxter.HigherTeichmuller.boundaryMap ρ₀ ρ₁`: the map.

## Main statements

* `GarsideBaxter.HigherTeichmuller.boundaryMap_smul`: equivariance.
* `GarsideBaxter.HigherTeichmuller.continuousAt_boundaryMap`: continuity.
* `GarsideBaxter.HigherTeichmuller.isAttracting_boundaryMap`: attracting lines go to attracting
  lines.
* `GarsideBaxter.HigherTeichmuller.boundaryMap_leftInverse`: the map back is the inverse.
-/

open Matrix Filter Topology Projectivization FockGoncharov GarsideBaxter.Anosov
open scoped MatrixGroups LinearAlgebra.Projectivization

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {Γ : Type*} [Group Γ] {ρ₀ ρ₁ : Γ →* PSL(2, ℝ)}

/-- A compact set of frames meets every orbit of the lifts of the image. -/
def IsCocompactRep (ρ : Γ →* PSL(2, ℝ)) : Prop :=
  ∃ C : Set SL(2, ℝ), IsCompact C ∧
    ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ γ ∧ M⁻¹ * e ∈ C

/-- A lift to `SL₂(ℝ)` of the image of an element. -/
def frameLift (ρ : Γ →* PSL(2, ℝ)) (γ : Γ) : SL(2, ℝ) :=
  (QuotientGroup.mk_surjective (ρ γ)).choose

/-- The chosen lift lifts. -/
theorem coe_frameLift (ρ : Γ →* PSL(2, ℝ)) (γ : Γ) : (frameLift ρ γ : PSL(2, ℝ)) = ρ γ :=
  (QuotientGroup.mk_surjective (ρ γ)).choose_spec

/-- How far the image of an element moves the base frame. -/
def orbitSq (ρ : Γ →* PSL(2, ℝ)) (γ : Γ) : ℝ :=
  frameSq (frameLift ρ γ)

/-- The point of the disc of the image of an element. -/
def orbitPoint (ρ : Γ →* PSL(2, ℝ)) (γ : Γ) : ℝ × ℝ :=
  diskPoint (frameLift ρ γ)

/-- The sum of squares of an element may be read on any lift. -/
theorem orbitSq_eq {ρ : Γ →* PSL(2, ℝ)} {γ : Γ} {M : SL(2, ℝ)} (hM : (M : PSL(2, ℝ)) = ρ γ) :
    orbitSq ρ γ = frameSq M := by
  rcases eq_or_eq_neg_of_coe_eq (hM.trans (coe_frameLift ρ γ).symm) with h | h <;>
    simp [orbitSq, h, frameSq_neg]

/-- The point of an element may be read on any lift. -/
theorem orbitPoint_eq {ρ : Γ →* PSL(2, ℝ)} {γ : Γ} {M : SL(2, ℝ)} (hM : (M : PSL(2, ℝ)) = ρ γ) :
    orbitPoint ρ γ = diskPoint M := by
  rcases eq_or_eq_neg_of_coe_eq (hM.trans (coe_frameLift ρ γ).symm) with h | h <;>
    simp [orbitPoint, h, diskPoint_neg]

/-- The place of a frame seen from an element may be read on any lift. -/
theorem frameSq_lift_inv_mul {ρ : Γ →* PSL(2, ℝ)} {γ : Γ} {M : SL(2, ℝ)}
    (hM : (M : PSL(2, ℝ)) = ρ γ) (e : SL(2, ℝ)) :
    frameSq ((frameLift ρ γ)⁻¹ * e) = frameSq (M⁻¹ * e) := by
  rcases eq_or_eq_neg_of_coe_eq (hM.trans (coe_frameLift ρ γ).symm) with h | h
  · rw [h]
  · rw [h, show (-M)⁻¹ * e = -(M⁻¹ * e) by
      rw [inv_neg, neg_mul], frameSq_neg]

/-- The product of two chosen lifts lifts the product. -/
theorem coe_frameLift_mul (ρ : Γ →* PSL(2, ℝ)) (γ δ : Γ) :
    ((frameLift ρ γ * frameLift ρ δ : SL(2, ℝ)) : PSL(2, ℝ)) = ρ (γ * δ) := by
  rw [map_mul, ← coe_frameLift ρ γ, ← coe_frameLift ρ δ]
  rfl

/-- The size of a product is at most the product of the sizes. -/
theorem orbitSq_mul_le (ρ : Γ →* PSL(2, ℝ)) (γ δ : Γ) :
    orbitSq ρ (γ * δ) ≤ orbitSq ρ γ * orbitSq ρ δ := by
  rw [orbitSq_eq (coe_frameLift_mul ρ γ δ)]
  exact frameSq_mul_le _ _

/-- The size of an element is positive. -/
theorem orbitSq_pos (ρ : Γ →* PSL(2, ℝ)) (γ : Γ) : 0 < orbitSq ρ γ :=
  frameSq_pos _

/-- The points of two elements are near when their quotient is small against one. -/
theorem dist_orbitPoint_le (ρ : Γ →* PSL(2, ℝ)) (γ δ : Γ) :
    dist (orbitPoint ρ γ) (orbitPoint ρ δ) ≤ orbitSq ρ (γ⁻¹ * δ) / orbitSq ρ γ := by
  have h := coe_frameLift_mul ρ γ (γ⁻¹ * δ)
  rw [mul_inv_cancel_left] at h
  rw [orbitPoint_eq h]
  exact dist_diskPoint_mul_le _ _

/-- Elements near two frames differ by little when the frames do. -/
theorem orbitSq_inv_mul_le {ρ : Γ →* PSL(2, ℝ)} {γ δ : Γ} {e e' : SL(2, ℝ)} {R R' B : ℝ}
    (hγ : frameSq ((frameLift ρ γ)⁻¹ * e) ≤ R) (he : frameSq (e⁻¹ * e') ≤ B)
    (hδ : frameSq ((frameLift ρ δ)⁻¹ * e') ≤ R') : orbitSq ρ (γ⁻¹ * δ) ≤ R * B * R' := by
  have h : (((frameLift ρ γ)⁻¹ * frameLift ρ δ : SL(2, ℝ)) : PSL(2, ℝ)) = ρ (γ⁻¹ * δ) := by
    rw [map_mul, map_inv, ← coe_frameLift ρ γ, ← coe_frameLift ρ δ]
    rfl
  rw [orbitSq_eq h, show (frameLift ρ γ)⁻¹ * frameLift ρ δ =
    ((frameLift ρ γ)⁻¹ * e) * (e⁻¹ * e') * ((frameLift ρ δ)⁻¹ * e')⁻¹ by
      simp [mul_assoc]]
  have hR : 0 ≤ R := (frameSq_pos _).le.trans hγ
  have hB : 0 ≤ B := (frameSq_pos _).le.trans he
  refine (frameSq_mul_le _ _).trans (mul_le_mul ((frameSq_mul_le _ _).trans
    (mul_le_mul hγ he (frameSq_pos _).le hR)) ?_ (frameSq_pos _).le (mul_nonneg hR hB))
  rwa [frameSq_inv]

/-- The elements that move the base frame little under a discrete representation move it
boundedly under every other. -/
theorem exists_orbitSq_le (h₀ : IsDiscreteFaithful ρ₀) (ρ : Γ →* PSL(2, ℝ)) (R : ℝ) :
    ∃ D, 1 ≤ D ∧ ∀ δ, orbitSq ρ₀ δ ≤ R → orbitSq ρ δ ≤ D := by
  obtain ⟨D, hD⟩ := ((finite_setOf_exists_lift h₀ (isCompact_setOf_frameSq_le R)).image
    (orbitSq ρ)).bddAbove
  exact ⟨max D 1, le_max_right _ _, fun δ h => le_max_of_le_left
    (hD ⟨δ, ⟨frameLift ρ₀ δ, h, coe_frameLift ρ₀ δ⟩, rfl⟩)⟩

/-- A matrix with entries bounded by `4` has a sum of squares of at most `64`. -/
theorem frameSq_le_of_abs_le {k : SL(2, ℝ)}
    (h : ∀ i j, |(k : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 4) : frameSq k ≤ 64 := by
  have hs : ∀ i j, (k : Matrix (Fin 2) (Fin 2) ℝ) i j ^ 2 ≤ 16 := fun i j => by
    nlinarith [abs_le.1 (h i j)]
  unfold frameSq
  linarith [hs 0 0, hs 0 1, hs 1 0, hs 1 1]

/-- **Švarc–Milnor, multiplicatively**: one orbit grows at most like a power of the other. -/
theorem exists_orbitSq_le_pow (h₁ : IsDiscreteFaithful ρ₁) (hc₁ : IsCocompactRep ρ₁)
    (ρ : Γ →* PSL(2, ℝ)) :
    ∃ (K : ℝ) (N : ℕ), 0 < K ∧ N ≠ 0 ∧ ∀ γ, orbitSq ρ γ ≤ K * orbitSq ρ₁ γ ^ N := by
  obtain ⟨C, hC, hcov⟩ := hc₁
  obtain ⟨R, hR⟩ := exists_frameSq_le hC
  obtain ⟨D, hD1, hD⟩ :=
    exists_orbitSq_le h₁ ρ (max (128 * R) (R * frameSq stretch * R))
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt D (show (1 : ℝ) < 16 by norm_num)
  have hD0 : 0 < D := one_pos.trans_le hD1
  refine ⟨D ^ 2 * 4096 ^ (N + 1), N + 1, by positivity, N.succ_ne_zero, fun γ => ?_⟩
  obtain ⟨k, k', n, hL, hk, hk'⟩ := exists_cartan (frameLift ρ₁ γ)
  replace hk := frameSq_le_of_abs_le hk
  replace hk' := frameSq_le_of_abs_le hk'
  choose h M hM hMC using fun j : ℕ => hcov (k * stretch ^ j)
  have hb : ∀ j, frameSq ((frameLift ρ₁ (h j))⁻¹ * (k * stretch ^ j)) ≤ R := fun j => by
    rw [frameSq_lift_inv_mul (hM j)]
    exact hR _ (hMC j)
  have hR0 : 0 ≤ R := (frameSq_pos _).le.trans (hb 0)
  have h0 : orbitSq ρ (h 0) ≤ D := hD _ <| le_max_of_le_left <| by
    have := (frameSq_le_mul_inv (frameLift ρ₁ (h 0))
      ((frameLift ρ₁ (h 0))⁻¹ * (k * stretch ^ 0))).trans
        (mul_le_mul (le_refl _) (hb 0) (frameSq_pos _).le (frameSq_pos _).le)
    rw [mul_inv_cancel_left, pow_zero, mul_one] at this
    exact this.trans ((mul_le_mul_of_nonneg_right hk hR0).trans (by linarith))
  have hj : ∀ j, orbitSq ρ (h j) ≤ D ^ (j + 1) := fun j => by
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      have hs := hD _ ((orbitSq_inv_mul_le (hb j) (le_of_eq (congrArg frameSq
        (show (k * stretch ^ j)⁻¹ * (k * stretch ^ (j + 1)) = stretch by
          simp [pow_succ, mul_assoc]))) (hb (j + 1))).trans (le_max_right _ _))
      have hm := orbitSq_mul_le ρ (h j) ((h j)⁻¹ * h (j + 1))
      rw [mul_inv_cancel_left] at hm
      exact hm.trans ((mul_le_mul ih hs (orbitSq_pos _ _).le (by positivity)).trans_eq
        (pow_succ D (j + 1)).symm)
  have hlast := hD _ ((orbitSq_inv_mul_le (hb n) (B := 64)
    (e' := frameLift ρ₁ γ) (δ := γ) (by rw [hL]; simpa [mul_assoc] using hk') (R' := 2)
    (by simp [frameSq]; norm_num)).trans (le_max_of_le_left (le_of_eq (by ring))))
  have hm := orbitSq_mul_le ρ (h n) ((h n)⁻¹ * γ)
  rw [mul_inv_cancel_left] at hm
  have h16 : (16 : ℝ) ^ n ≤ 4096 * orbitSq ρ₁ γ := by
    have e : stretch ^ n = k⁻¹ * frameLift ρ₁ γ * k'⁻¹ := by rw [hL]; simp [mul_assoc]
    calc (16 : ℝ) ^ n ≤ frameSq (stretch ^ n) := sixteen_pow_le_frameSq_stretch n
      _ ≤ frameSq k * orbitSq ρ₁ γ * frameSq k' := by
        rw [e]
        refine (frameSq_mul_le _ _).trans ?_
        rw [frameSq_inv]
        refine mul_le_mul_of_nonneg_right ((frameSq_mul_le _ _).trans ?_) (frameSq_pos _).le
        rw [frameSq_inv]
        rfl
      _ ≤ 64 * orbitSq ρ₁ γ * 64 := by
        have := orbitSq_pos ρ₁ γ
        have := frameSq_pos k'
        gcongr
      _ = 4096 * orbitSq ρ₁ γ := by ring
  calc orbitSq ρ γ ≤ D ^ (n + 1) * D :=
        hm.trans (mul_le_mul (hj n) hlast (orbitSq_pos _ _).le (by positivity))
    _ = D ^ 2 * D ^ n := by ring
    _ ≤ D ^ 2 * ((16 : ℝ) ^ (N + 1)) ^ n := by
      gcongr
      exact hN.le.trans (pow_le_pow_right₀ (by norm_num) N.le_succ)
    _ = D ^ 2 * ((16 : ℝ) ^ n) ^ (N + 1) := by rw [← pow_mul, ← pow_mul, mul_comm (N + 1) n]
    _ ≤ D ^ 2 * (4096 * orbitSq ρ₁ γ) ^ (N + 1) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- Exponential growth of a power is exponential growth. -/
theorem exists_inv_le_geometric {N : ℕ} (hN : N ≠ 0) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    ∀ (B T : ℝ) (n : ℕ), 0 < T → 16 ^ n ≤ B * T ^ N → T⁻¹ ≤ max B 1 * r ^ n := by
  refine ⟨(1 / 16 : ℝ) ^ ((N : ℝ)⁻¹), by positivity, Real.rpow_lt_one (by norm_num) (by norm_num)
    (by positivity), fun B T n hT h => ?_⟩
  set r := (1 / 16 : ℝ) ^ ((N : ℝ)⁻¹)
  have hr : r ^ N = 1 / 16 := Real.rpow_inv_natCast_pow (by norm_num) hN
  by_contra! hlt
  replace hlt : max B 1 * r ^ n * T < 1 := (lt_div_iff₀ hT).1 (by rwa [one_div])
  have h1 : (max B 1 * r ^ n * T) ^ N < 1 := pow_lt_one₀ (by positivity) hlt hN
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm n N, pow_mul, hr] at h1
  have h2 : B ≤ max B 1 ^ N := (le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) hN)
  have h3 : (1 : ℝ) ≤ B * T ^ N * (1 / 16) ^ n := by
    calc (1 : ℝ) = 16 ^ n * (1 / 16) ^ n := by rw [← mul_pow]; norm_num
      _ ≤ _ := by gcongr
  have h4 : B * T ^ N * (1 / 16 : ℝ) ^ n ≤ max B 1 ^ N * T ^ N * (1 / 16) ^ n := by gcongr
  nlinarith

/-- The point of the first coordinate line. -/
theorem lineDirection_frameInfty_one : lineDirection (frameInfty 1) = (1, 0) := by
  simp [frameInfty, slopeInfty, lineDirection_mk]

/-- The first line of a product is the translate of the first line. -/
theorem frameInfty_mul (M k : SL(2, ℝ)) : frameInfty (M * k) = M • frameInfty k :=
  mul_smul M k _

/-- Every line is the first line of a frame. -/
theorem exists_frameInfty_eq (x : ℙ ℝ (Fin 2 → ℝ)) : ∃ k : SL(2, ℝ), frameInfty k = x := by
  induction x using Projectivization.ind with
  | h v hv =>
  have h := (sq_add_sq_pos hv).ne'
  obtain ⟨k, hk⟩ : ∃ k : SL(2, ℝ), (k : Matrix (Fin 2) (Fin 2) ℝ) =
      !![v 0, -(v 1) / (v 0 ^ 2 + v 1 ^ 2); v 1, v 0 / (v 0 ^ 2 + v 1 ^ 2)] :=
    ⟨⟨_, by rw [Matrix.det_fin_two_of]; field_simp; ring⟩, rfl⟩
  refine ⟨k, (smul_mk_eq k _ _).trans (mk_eq_of_eq_smul _ _ 1 (funext fun i => ?_))⟩
  fin_cases i <;> simp [hk, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The elements `g n` follow the ray of the frame `k` within the bound `R`. -/
def IsRayAt (ρ : Γ →* PSL(2, ℝ)) (k : SL(2, ℝ)) (R : ℝ) (g : ℕ → Γ) : Prop :=
  ∀ n, frameSq ((frameLift ρ (g n))⁻¹ * (k * stretch ^ n)) ≤ R

/-- A larger bound keeps a ray. -/
theorem IsRayAt.mono {ρ : Γ →* PSL(2, ℝ)} {k : SL(2, ℝ)} {R R' : ℝ} {g : ℕ → Γ}
    (h : IsRayAt ρ k R g) (hR : R ≤ R') : IsRayAt ρ k R' g :=
  fun n => (h n).trans hR

/-- With a cocompact image every ray is followed within one bound. -/
theorem exists_rayBound (hc₀ : IsCocompactRep ρ₀) : ∃ R, ∀ k, ∃ g, IsRayAt ρ₀ k R g := by
  obtain ⟨C, hC, hcov⟩ := hc₀
  obtain ⟨R, hR⟩ := exists_frameSq_le hC
  refine ⟨R, fun k => ?_⟩
  choose g M hM hMC using fun n : ℕ => hcov (k * stretch ^ n)
  exact ⟨g, fun n => by rw [frameSq_lift_inv_mul (hM n)]; exact hR _ (hMC n)⟩

/-- **Rays go to exponentially converging sequences.** -/
theorem exists_tail (h₀ : IsDiscreteFaithful ρ₀) (h₁ : IsDiscreteFaithful ρ₁)
    (hc₁ : IsCocompactRep ρ₁) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ R, ∃ E : ℝ, 0 ≤ E ∧ ∀ k g, frameSq k ≤ R → IsRayAt ρ₀ k R g →
      ∃ y, Tendsto (fun n => orbitPoint ρ₁ (g n)) atTop (𝓝 (lineDirection y)) ∧
        ∀ n, (orbitSq ρ₁ (g n))⁻¹ ≤ E * r ^ n ∧
          dist (orbitPoint ρ₁ (g n)) (lineDirection y) ≤ E * r ^ n := by
  obtain ⟨K, N, hK, hN, hgrow⟩ := exists_orbitSq_le_pow h₁ hc₁ ρ₀
  obtain ⟨r, hr, hr1, hgeom⟩ := exists_inv_le_geometric hN
  refine ⟨r, hr, hr1, fun R => ?_⟩
  obtain ⟨D, hD1, hD⟩ := exists_orbitSq_le h₀ ρ₁ (R * frameSq stretch * R)
  set E₁ := max (R * R * K) 1
  have hE₁ : 0 ≤ E₁ := zero_le_one.trans (le_max_right _ _)
  have hr' : 0 < 1 - r := sub_pos.2 hr1
  refine ⟨E₁ + D * E₁ / (1 - r), by positivity, fun k g hk hg => ?_⟩
  have hR : 0 ≤ R := (frameSq_pos k).le.trans hk
  have hinv : ∀ n, (orbitSq ρ₁ (g n))⁻¹ ≤ E₁ * r ^ n := fun n => by
    refine hgeom _ _ _ (orbitSq_pos _ _) ((sixteen_pow_le_frameSq_stretch n).trans ?_)
    have h1 := frameSq_mul_le k⁻¹ (k * stretch ^ n)
    rw [inv_mul_cancel_left, frameSq_inv] at h1
    have h2 := frameSq_mul_le (frameLift ρ₀ (g n))
      ((frameLift ρ₀ (g n))⁻¹ * (k * stretch ^ n))
    rw [mul_inv_cancel_left] at h2
    have hp : 0 < K * orbitSq ρ₁ (g n) ^ N := by
      have := orbitSq_pos ρ₁ (g n); positivity
    calc frameSq (stretch ^ n) ≤ frameSq k * frameSq (k * stretch ^ n) := h1
      _ ≤ R * (K * orbitSq ρ₁ (g n) ^ N * R) :=
        mul_le_mul hk (h2.trans (mul_le_mul (hgrow (g n)) (hg n) (frameSq_pos _).le hp.le))
          (frameSq_pos _).le hR
      _ = _ := by ring
  have hstep : ∀ n, dist (orbitPoint ρ₁ (g n)) (orbitPoint ρ₁ (g (n + 1))) ≤ D * E₁ * r ^ n :=
    fun n => by
    refine (dist_orbitPoint_le _ _ _).trans ?_
    have hs := hD _ (orbitSq_inv_mul_le (hg n) (le_of_eq (congrArg frameSq
      (show (k * stretch ^ n)⁻¹ * (k * stretch ^ (n + 1)) = stretch by
        simp [pow_succ, mul_assoc]))) (hg (n + 1)))
    rw [div_eq_mul_inv, mul_assoc]
    exact mul_le_mul hs (hinv n) (inv_nonneg.2 (orbitSq_pos _ _).le) (zero_le_one.trans hD1)
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r _ hr1 hstep)
  have hdiv : Tendsto (fun n => frameSq (frameLift ρ₁ (g n))) atTop atTop := by
    have hz : Tendsto (fun n => (orbitSq ρ₁ (g n))⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨squeeze_zero (fun n => inv_nonneg.2 (orbitSq_pos _ _).le) hinv
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul E₁),
        Eventually.of_forall fun n => inv_pos.2 (orbitSq_pos _ _)⟩
    exact hz.inv_tendsto_nhdsGT_zero.congr fun n => inv_inv _
  obtain ⟨y, rfl⟩ := exists_eq_lineDirection_of_tendsto hdiv hq
  refine ⟨y, hq, fun n => ⟨(hinv n).trans ?_, (dist_le_of_le_geometric_of_tendsto r _ hr1 hstep hq
    n).trans ?_⟩⟩
  · have : 0 ≤ D * E₁ / (1 - r) := by positivity
    gcongr
    linarith
  · rw [add_mul, div_mul_eq_mul_div]
    have : 0 ≤ E₁ * r ^ n := by positivity
    linarith

/-- A matrix that fixes the first coordinate line is upper triangular. -/
theorem apply_one_zero_eq_zero {P : SL(2, ℝ)} (h : frameInfty P = frameInfty 1) :
    (P : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
  rw [frameInfty, frameInfty, one_smul, slopeInfty, smul_mk_eq, mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hc 1).symm

/-- Frames with the same first line stay at bounded distance along their rays. -/
theorem frameSq_ray_le {P : SL(2, ℝ)} (h : (P : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0) (n : ℕ) :
    frameSq ((stretch ^ n)⁻¹ * P * stretch ^ n) ≤ frameSq P := by
  have h4 : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
  have hs : (1 / 4 : ℝ) ^ n * (1 / 4) ^ n ≤ 1 := mul_le_one₀ h4 hp h4
  have hu : (4 : ℝ) ^ n * (1 / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
  unfold frameSq
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, coe_stretch_pow, Matrix.adjugate_fin_two_of]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h]
  have hb : ((1 / 4 : ℝ) ^ n * (P : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (1 / 4) ^ n) ^ 2 ≤
      (P : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 := by
    rw [mul_right_comm, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (mul_nonneg hp hp) hs)
  have ha : ∀ a : ℝ, (1 / 4 : ℝ) ^ n * a * 4 ^ n = a := fun a => by linear_combination a * hu
  have hd : ∀ a : ℝ, (4 : ℝ) ^ n * a * (1 / 4) ^ n = a := fun a => by linear_combination a * hu
  simp only [mul_zero, zero_mul, add_zero, zero_add, neg_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [ha, hd]
  linarith

/-- The ray of `x` under `ρ₀` goes to the point `y` under `ρ₁`. -/
def IsBoundaryImage (ρ₀ ρ₁ : Γ →* PSL(2, ℝ)) (x y : ℙ ℝ (Fin 2 → ℝ)) : Prop :=
  ∀ k R g, frameInfty k = x → IsRayAt ρ₀ k R g →
    Tendsto (fun n => orbitPoint ρ₁ (g n)) atTop (𝓝 (lineDirection y))

/-- Every line has an image. -/
theorem exists_isBoundaryImage (h₀ : IsDiscreteFaithful ρ₀) (hc₀ : IsCocompactRep ρ₀)
    (h₁ : IsDiscreteFaithful ρ₁) (hc₁ : IsCocompactRep ρ₁) (x : ℙ ℝ (Fin 2 → ℝ)) :
    ∃ y, IsBoundaryImage ρ₀ ρ₁ x y := by
  obtain ⟨k, hk⟩ := exists_frameInfty_eq x
  obtain ⟨R, hR⟩ := exists_rayBound hc₀
  obtain ⟨g, hg⟩ := hR k
  obtain ⟨r, hr, hr1, htail⟩ := exists_tail h₀ h₁ hc₁
  obtain ⟨E, -, hE⟩ := htail (max R (frameSq k))
  obtain ⟨y, hy, hrate⟩ := hE k g (le_max_right _ _) (hg.mono (le_max_left _ _))
  refine ⟨y, fun k' R' g' hk' hg' => ?_⟩
  have hP : frameInfty (k⁻¹ * k') = frameInfty 1 := by
    rw [frameInfty_mul, hk', ← hk, ← frameInfty_mul, inv_mul_cancel]
  obtain ⟨D, -, hD⟩ := exists_orbitSq_le h₀ ρ₁ (R * frameSq (k⁻¹ * k') * R')
  have hdist : ∀ n, dist (orbitPoint ρ₁ (g n)) (orbitPoint ρ₁ (g' n)) ≤ D * (E * r ^ n) :=
    fun n => by
    refine (dist_orbitPoint_le _ _ _).trans ?_
    have he : frameSq ((k * stretch ^ n)⁻¹ * (k' * stretch ^ n)) ≤ frameSq (k⁻¹ * k') := by
      refine le_of_eq_of_le (congrArg frameSq ?_) (frameSq_ray_le (apply_one_zero_eq_zero hP) n)
      simp [mul_assoc]
    have hs := hD _ (orbitSq_inv_mul_le (hg n) he (hg' n))
    rw [div_eq_mul_inv]
    exact mul_le_mul hs (hrate n).1 (inv_nonneg.2 (orbitSq_pos _ _).le)
      ((orbitSq_pos _ _).le.trans hs)
  refine hy.congr_dist (squeeze_zero (fun n => dist_nonneg) hdist ?_)
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul E).const_mul D

/-- The **boundary map** from the circle of `ρ₀` to that of `ρ₁`. -/
def boundaryMap (ρ₀ ρ₁ : Γ →* PSL(2, ℝ)) (x : ℙ ℝ (Fin 2 → ℝ)) : ℙ ℝ (Fin 2 → ℝ) :=
  @Classical.epsilon _ ⟨frameInfty 1⟩ (IsBoundaryImage ρ₀ ρ₁ x)

section

variable (h₀ : IsDiscreteFaithful ρ₀) (hc₀ : IsCocompactRep ρ₀) (h₁ : IsDiscreteFaithful ρ₁)
  (hc₁ : IsCocompactRep ρ₁)

include h₀ hc₀ h₁ hc₁

/-- The boundary map gives the image of every line. -/
theorem isBoundaryImage_boundaryMap (x : ℙ ℝ (Fin 2 → ℝ)) :
    IsBoundaryImage ρ₀ ρ₁ x (boundaryMap ρ₀ ρ₁ x) :=
  Classical.epsilon_spec (exists_isBoundaryImage h₀ hc₀ h₁ hc₁ x)

/-- **The boundary map is equivariant.** -/
theorem boundaryMap_smul {γ : Γ} {M N : SL(2, ℝ)} (hM : (M : PSL(2, ℝ)) = ρ₀ γ)
    (hN : (N : PSL(2, ℝ)) = ρ₁ γ) (x : ℙ ℝ (Fin 2 → ℝ)) :
    boundaryMap ρ₀ ρ₁ (M • x) = N • boundaryMap ρ₀ ρ₁ x := by
  obtain ⟨k, hk⟩ := exists_frameInfty_eq x
  obtain ⟨R, hR⟩ := exists_rayBound hc₀
  obtain ⟨g, hg⟩ := hR k
  have hg' : IsRayAt ρ₀ (M * k) R fun n => γ * g n := fun n => by
    have e : ((M * frameLift ρ₀ (g n) : SL(2, ℝ)) : PSL(2, ℝ)) = ρ₀ (γ * g n) := by
      rw [map_mul, ← hM, ← coe_frameLift ρ₀ (g n)]
      rfl
    rw [frameSq_lift_inv_mul e]
    refine le_of_eq_of_le (congrArg frameSq ?_) (hg n)
    simp [mul_assoc]
  have hlim := isBoundaryImage_boundaryMap h₀ hc₀ h₁ hc₁ _ _ _ _
    (show frameInfty (M * k) = M • x by rw [frameInfty_mul, hk]) hg'
  have hy := (continuousAt_moveDisk N _).tendsto.comp
    (isBoundaryImage_boundaryMap h₀ hc₀ h₁ hc₁ x k R g hk hg)
  rw [moveDisk_lineDirection] at hy
  refine lineDirection_injective (tendsto_nhds_unique hlim (hy.congr fun n => ?_))
  have e : ((N * frameLift ρ₁ (g n) : SL(2, ℝ)) : PSL(2, ℝ)) = ρ₁ (γ * g n) := by
    rw [map_mul, ← hN, ← coe_frameLift ρ₁ (g n)]
    rfl
  rw [Function.comp_apply, orbitPoint_eq e, orbitPoint, moveDisk_diskPoint]

/-- **The boundary map is continuous.** -/
theorem continuousAt_boundaryMap (x : ℙ ℝ (Fin 2 → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 (lineDirection x), ∀ x', lineDirection x' = q →
      dist (lineDirection (boundaryMap ρ₀ ρ₁ x')) (lineDirection (boundaryMap ρ₀ ρ₁ x)) < ε := by
  obtain ⟨k, hk⟩ := exists_frameInfty_eq x
  obtain ⟨R₀, hR₀⟩ := exists_rayBound hc₀
  obtain ⟨g, hg⟩ := hR₀ k
  obtain ⟨r, hr, hr1, htail⟩ := exists_tail h₀ h₁ hc₁
  obtain ⟨E, hE0, hE⟩ := htail (max R₀ (3 * frameSq k))
  obtain ⟨D, hD1, hD⟩ := exists_orbitSq_le h₀ ρ₁ (R₀ * 3 * R₀)
  obtain ⟨n, hn⟩ := ((Metric.tendsto_atTop.1
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul ((D + 2) * E)))
    ε hε).imp fun N hN => hN N le_rfl
  rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) hE0)
    (pow_nonneg hr.le n))] at hn
  have hb : moveDisk k⁻¹ (lineDirection x) = (1, 0) := by
    rw [moveDisk_lineDirection, ← hk, ← frameInfty_mul, inv_mul_cancel,
      lineDirection_frameInfty_one]
  have hV : ∀ᶠ p in 𝓝 ((1, 0) : ℝ × ℝ), p.1 ≠ 0 ∧ |p.2 / p.1| < (1 / 16) ^ n := by
    refine (continuousAt_fst.eventually_ne one_ne_zero).and ?_
    have : ContinuousAt (fun p : ℝ × ℝ => |p.2 / p.1|) (1, 0) :=
      (continuousAt_snd.div continuousAt_fst one_ne_zero).abs
    exact this.eventually_lt continuousAt_const (by simp)
  filter_upwards [(continuousAt_moveDisk k⁻¹ x).tendsto.eventually (hb ▸ hV)] with q hq x' hx'
  obtain ⟨s, hs, hs1, hx''⟩ : ∃ s : ℝ, |s| * 16 ^ n ≤ 1 ∧ |s| ≤ 1 ∧ ∃ S : SL(2, ℝ),
      (S : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; s, 1] ∧ frameInfty (k * S) = x' := by
    subst hx'
    rw [moveDisk_lineDirection] at hq
    obtain ⟨w, hw, hwx⟩ : ∃ (w : Fin 2 → ℝ) (hw : w ≠ 0), mk ℝ w hw = k⁻¹ • x' :=
      ⟨_, rep_nonzero _, mk_rep _⟩
    rw [← hwx, lineDirection_mk] at hq
    dsimp only at hq
    have hw0 : w 0 ≠ 0 := fun h => hq.1 (by simp [h])
    have hlt : |w 1 / w 0| < (1 / 16) ^ n := by
      convert hq.2 using 2
      have := (sq_add_sq_pos hw).ne'
      field_simp
    have h16 : (1 / 16 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨S, hS⟩ : ∃ S : SL(2, ℝ),
        (S : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; w 1 / w 0, 1] :=
      ⟨⟨_, by simp [Matrix.det_fin_two_of]⟩, rfl⟩
    refine ⟨w 1 / w 0, ?_, (hlt.trans_le h16).le, S, hS, ?_⟩
    · calc |w 1 / w 0| * 16 ^ n ≤ (1 / 16) ^ n * 16 ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
    · rw [frameInfty_mul, smul_eq_iff_eq_inv_smul, ← hwx, frameInfty, slopeInfty, smul_mk_eq]
      refine mk_eq_of_eq_smul _ _ (w 0)⁻¹ (funext fun i => ?_)
      fin_cases i <;> simp [hS, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw0]
      field_simp
  obtain ⟨S, hS, hk'⟩ := hx''
  obtain ⟨g', hg'⟩ := hR₀ (k * S)
  have hS3 : frameSq S ≤ 3 := by
    unfold frameSq
    rw [hS]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    nlinarith [abs_le.1 hs1]
  have hk3 : frameSq (k * S) ≤ max R₀ (3 * frameSq k) :=
    le_max_of_le_right ((frameSq_mul_le _ _).trans (by nlinarith [frameSq_pos k]))
  obtain ⟨y, hy, hyr⟩ := hE k g (le_max_of_le_right (by linarith [frameSq_pos k]))
    (hg.mono (le_max_left _ _))
  obtain ⟨y', hy', hyr'⟩ := hE (k * S) g' hk3 (hg'.mono (le_max_left _ _))
  rw [← tendsto_nhds_unique hy (isBoundaryImage_boundaryMap h₀ hc₀ h₁ hc₁ x k R₀ g hk hg),
    ← tendsto_nhds_unique hy'
      (isBoundaryImage_boundaryMap h₀ hc₀ h₁ hc₁ x' (k * S) R₀ g' hk' hg')]
  have he : frameSq ((k * stretch ^ n)⁻¹ * (k * S * stretch ^ n)) ≤ 3 := by
    rw [show (k * stretch ^ n)⁻¹ * (k * S * stretch ^ n) = (stretch ^ n)⁻¹ * S * stretch ^ n by
      simp [mul_assoc]]
    unfold frameSq
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, coe_stretch_pow, Matrix.adjugate_fin_two_of, hS]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hu : (1 / 4 : ℝ) ^ n * 4 ^ n = 1 := by rw [← mul_pow]; norm_num
    have h16 : (4 : ℝ) ^ n * 4 ^ n = 16 ^ n := by rw [← mul_pow]; norm_num
    simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, neg_zero]
    rw [hu, show (4 : ℝ) ^ n * s * 4 ^ n = s * 16 ^ n by rw [← h16]; ring,
      show (4 : ℝ) ^ n * (1 / 4) ^ n = 1 by rw [mul_comm, hu]]
    have habs : |s * 16 ^ n| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 16 ^ n)]
      exact hs
    nlinarith [abs_le.1 habs]
  have hmid : dist (orbitPoint ρ₁ (g' n)) (orbitPoint ρ₁ (g n)) ≤ D * (E * r ^ n) := by
    rw [dist_comm]
    refine (dist_orbitPoint_le _ _ _).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul (hD _ (orbitSq_inv_mul_le (hg n) he (hg' n))) (hyr n).1
      (inv_nonneg.2 (orbitSq_pos _ _).le) (zero_le_one.trans hD1)
  refine lt_of_le_of_lt ?_ hn
  have := dist_triangle4 (lineDirection y') (orbitPoint ρ₁ (g' n)) (orbitPoint ρ₁ (g n))
    (lineDirection y)
  have := dist_comm (lineDirection y') (orbitPoint ρ₁ (g' n))
  linarith [(hyr' n).2, (hyr n).2]

end

/-- The powers of a diagonal matrix. -/
theorem coe_diagonal_pow {D : SL(2, ℝ)} {l : ℝ}
    (hD : (D : Matrix (Fin 2) (Fin 2) ℝ) = !![l, 0; 0, 1 / l]) (n : ℕ) :
    ((D ^ n : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![l ^ n, 0; 0, (l ^ n)⁻¹] := by
  induction n with
  | zero => simp [Matrix.one_fin_two]
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, hD]
    simp [pow_succ, mul_comm]

/-- A power may be computed in any frame. -/
theorem frame_mul_pow_mul_inv (P M : SL(2, ℝ)) (n : ℕ) :
    P * (P⁻¹ * M * P) ^ n * P⁻¹ = M ^ n := by
  rw [← conj_pow]
  simp [mul_assoc]

/-- The powers of a hyperbolic element tend to its attracting line. -/
theorem tendsto_diskPoint_pow {P M : SL(2, ℝ)} {lam : ℝ} (hlam : 1 < |lam|)
    (hD : ((P⁻¹ * M * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![lam, 0; 0, 1 / lam]) :
    Tendsto (fun n : ℕ => diskPoint (M ^ n)) atTop (𝓝 (lineDirection (frameInfty P))) := by
  have hl : lam ≠ 0 := fun h => by simp [h] at hlam; linarith
  have hbig : Tendsto (fun n : ℕ => (lam ^ n) ^ 2) atTop atTop := by
    simp_rw [← pow_mul, mul_comm _ 2, pow_mul]
    exact tendsto_pow_atTop_atTop_of_one_lt ((one_lt_sq_iff_one_lt_abs _).2 hlam)
  set D := P⁻¹ * M * P with hDdef
  have hval : ∀ n : ℕ, frameSq (D ^ n) = (lam ^ n) ^ 2 + ((lam ^ n)⁻¹) ^ 2 ∧
      diskPoint (D ^ n) = ((1 + ((lam ^ n) ^ 2)⁻¹ ^ 2)⁻¹, 0) := fun n => by
    have e : frameSq (D ^ n) = (lam ^ n) ^ 2 + ((lam ^ n)⁻¹) ^ 2 := by
      unfold frameSq
      rw [coe_diagonal_pow hD]
      simp
    refine ⟨e, Prod.ext ?_ ?_⟩
    · simp only [diskPoint, e]
      rw [coe_diagonal_pow hD]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have := pow_ne_zero n hl
      field_simp
      ring
    · simp only [diskPoint]
      rw [coe_diagonal_pow hD]
      simp
  have hlim : Tendsto (fun n => diskPoint (D ^ n)) atTop (𝓝 (lineDirection (frameInfty 1))) := by
    simp only [(hval _).2, lineDirection_frameInfty_one]
    refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
    simpa using ((hbig.inv_tendsto_atTop.pow 2).const_add 1).inv₀ (by norm_num)
  have hlim' : Tendsto (fun n => diskPoint (D ^ n * P⁻¹)) atTop
      (𝓝 (lineDirection (frameInfty 1))) := by
    refine hlim.congr_dist (squeeze_zero (fun n => dist_nonneg)
      (fun n => dist_diskPoint_mul_le _ _) ?_)
    refine tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => ?_) hbig)
    rw [(hval n).1]
    linarith [sq_nonneg (lam ^ n)⁻¹]
  have h := (continuousAt_moveDisk P (frameInfty 1)).tendsto.comp hlim'
  rw [moveDisk_lineDirection, ← frameInfty_mul, mul_one] at h
  refine h.congr fun n => ?_
  rw [Function.comp_apply, moveDisk_diskPoint, ← mul_assoc, hDdef, frame_mul_pow_mul_inv]

/-- A power of a lift lifts the power. -/
theorem coe_pow_eq {ρ : Γ →* PSL(2, ℝ)} {γ : Γ} {M : SL(2, ℝ)} (hM : (M : PSL(2, ℝ)) = ρ γ)
    (n : ℕ) : ((M ^ n : SL(2, ℝ)) : PSL(2, ℝ)) = ρ (γ ^ n) := by
  rw [map_pow, ← hM]
  rfl

/-- Squaring a matrix with trace in `[-2, 2]` multiplies its sum of squares by at most `12` and
keeps the trace there. -/
theorem frameSq_sq_le {N : SL(2, ℝ)} (h : |(N : Matrix (Fin 2) (Fin 2) ℝ).trace| ≤ 2) :
    frameSq (N * N) ≤ 12 * frameSq N ∧
      |((N * N : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace| ≤ 2 := by
  have hdet : (N : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (N : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (N : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (N : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact N.2
  set a := (N : Matrix (Fin 2) (Fin 2) ℝ) 0 0 with ha
  set b := (N : Matrix (Fin 2) (Fin 2) ℝ) 0 1 with hb
  set c := (N : Matrix (Fin 2) (Fin 2) ℝ) 1 0 with hc
  set d := (N : Matrix (Fin 2) (Fin 2) ℝ) 1 1 with hd
  rw [Matrix.trace_fin_two, ← ha, ← hd] at h
  have ht : (a + d) ^ 2 ≤ 4 := by nlinarith [abs_le.1 h]
  refine ⟨?_, ?_⟩
  · have h2 := two_le_frameSq N
    unfold frameSq at h2 ⊢
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ← ha, ← hb, ← hc, ← hd] at h2 ⊢
    rw [show a * a + b * c = (a + d) * a - 1 by linear_combination -hdet,
      show a * b + b * d = (a + d) * b by ring, show c * a + d * c = (a + d) * c by ring,
      show c * b + d * d = (a + d) * d - 1 by linear_combination -hdet]
    nlinarith [mul_le_mul_of_nonneg_right ht
      (by positivity : (0 : ℝ) ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2), sq_nonneg (a + d)]
  · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ← ha, ← hb, ← hc, ← hd]
    rw [show a * a + b * c + (c * b + d * d) = (a + d) ^ 2 - 2 by linear_combination -2 * hdet]
    exact abs_le.2 ⟨by nlinarith, by linarith⟩

section

variable (h₀ : IsDiscreteFaithful ρ₀) (hc₀ : IsCocompactRep ρ₀) (h₁ : IsDiscreteFaithful ρ₁)
  (hc₁ : IsCocompactRep ρ₁)

include h₁ hc₁

/-- An element hyperbolic for `ρ₀` is hyperbolic for `ρ₁`. -/
theorem two_lt_abs_trace_image {γ : Γ} {P M N : SL(2, ℝ)} {lam : ℝ}
    (hM : (M : PSL(2, ℝ)) = ρ₀ γ) (hlam : 1 < |lam|)
    (hD : ((P⁻¹ * M * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![lam, 0; 0, 1 / lam])
    (hN : (N : PSL(2, ℝ)) = ρ₁ γ) : 2 < |(N : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
  by_contra! ht
  set D := P⁻¹ * M * P with hDdef
  obtain ⟨K, n₀, hK, -, hgrow⟩ := exists_orbitSq_le_pow h₁ hc₁ ρ₀
  have hind : ∀ j : ℕ, |((N ^ 2 ^ j : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace| ≤ 2 ∧
      frameSq (N ^ 2 ^ j) ≤ 12 ^ j * frameSq N := fun j => by
    induction j with
    | zero => exact ⟨by simpa using ht, by simp⟩
    | succ j ih =>
      rw [pow_succ, mul_two, pow_add]
      obtain ⟨h1, h2⟩ := frameSq_sq_le ih.1
      exact ⟨h2, h1.trans (by rw [pow_succ]; linarith [ih.2])⟩
  set a := lam ^ 2
  have ha : 1 < a := (one_lt_sq_iff_one_lt_abs _).2 hlam
  set B := frameSq P * (K * frameSq N ^ n₀) * frameSq P
  have hB : 0 < B := by
    have := frameSq_pos P; have := frameSq_pos N; positivity
  have hle : ∀ j : ℕ, a ^ 2 ^ j ≤ B * ((12 : ℝ) ^ n₀) ^ j := fun j => by
    have h1 : a ^ 2 ^ j ≤ frameSq (D ^ 2 ^ j) := by
      unfold frameSq
      rw [coe_diagonal_pow hD]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, a]
      rw [← pow_mul, mul_comm, pow_mul]
      nlinarith [sq_nonneg (lam ^ 2 ^ j)⁻¹]
    have hDM : D ^ 2 ^ j = P⁻¹ * M ^ 2 ^ j * P := by
      rw [hDdef, ← frame_mul_pow_mul_inv P M]
      simp [mul_assoc]
    have h2 : frameSq (M ^ 2 ^ j) ≤ K * (12 ^ j * frameSq N) ^ n₀ := by
      rw [← orbitSq_eq (coe_pow_eq hM _)]
      refine (hgrow _).trans ?_
      rw [orbitSq_eq (coe_pow_eq hN _)]
      have := (hind j).2
      have := frameSq_pos (N ^ 2 ^ j)
      gcongr
    refine h1.trans ?_
    rw [hDM]
    refine (frameSq_mul_le _ _).trans ((mul_le_mul_of_nonneg_right ((frameSq_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left h2 (frameSq_pos _).le)) (frameSq_pos _).le).trans_eq ?_)
    rw [frameSq_inv, mul_pow, ← pow_mul, ← pow_mul, mul_comm j n₀]
    ring
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt ((12 : ℝ) ^ n₀ * max B 1) ha
  obtain ⟨j₀, hj₀⟩ := Metric.tendsto_atTop.1
    (tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < 2 by norm_num))
    (1 / (l + 1)) (by positivity)
  obtain ⟨j, hj, hj1⟩ : ∃ j : ℕ, dist ((j : ℝ) ^ 1 / 2 ^ j) 0 < 1 / (l + 1) ∧ 1 ≤ j :=
    ⟨max j₀ 1, hj₀ _ (le_max_left _ _), le_max_right _ _⟩
  have hlj : j * l ≤ 2 ^ j := by
    rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity), pow_one,
      div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hj
    have : ((j * l : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast this
  have hlt : ((12 : ℝ) ^ n₀ * max B 1) ^ j < a ^ 2 ^ j := by
    refine (pow_lt_pow_left₀ hl (by positivity) ((Nat.lt_of_succ_le hj1).ne')).trans_le ?_
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_right₀ ha.le hlj
  refine absurd (hle j) (not_le.2 (lt_of_le_of_lt ?_ hlt))
  rw [mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left
    ((le_max_left B 1).trans (le_self_pow₀ (le_max_right _ _) ((Nat.lt_of_succ_le hj1).ne')))
        (by positivity)

include h₀ hc₀

/-- **Attracting lines go to attracting lines.** -/
theorem isAttracting_boundaryMap {γ : Γ} {x : ℙ ℝ (Fin 2 → ℝ)} (hx : IsAttracting ρ₀ γ x) :
    IsAttracting ρ₁ γ (boundaryMap ρ₀ ρ₁ x) := by
  obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective (ρ₀ γ)
  obtain ⟨N, hN⟩ := QuotientGroup.mk_surjective (ρ₁ γ)
  obtain ⟨P, lam, hlam, rfl, hD⟩ := hx.exists_frame hM
  obtain ⟨Q, μ, hμ, hQ⟩ :=
    exists_frame_diagonal N (two_lt_abs_trace_image h₁ hc₁ hM hlam hD hN)
  suffices boundaryMap ρ₀ ρ₁ (frameInfty P) = frameInfty Q from
    this ▸ isAttracting_frameInfty hμ hN hQ
  choose e he he' using fun m : ℕ =>
    exists_nat_pow_near (one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) : (1 : ℝ) ≤ 4 ^ m) hlam
  have hray : IsRayAt ρ₀ P (frameSq P * (lam ^ 2 + 1)) fun m => γ ^ e m := fun m => by
    rw [frameSq_lift_inv_mul (coe_pow_eq hM _), ← frame_mul_pow_mul_inv P M,
      show (P * (P⁻¹ * M * P) ^ e m * P⁻¹)⁻¹ * (P * stretch ^ m) =
        P * (((P⁻¹ * M * P) ^ e m)⁻¹ * stretch ^ m) by simp [mul_assoc]]
    refine (frameSq_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (frameSq_pos _).le)
    unfold frameSq
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_diagonal_pow hD,
      coe_stretch_pow, Matrix.adjugate_fin_two_of]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_zero, mul_zero,
      zero_mul, add_zero, zero_add]
    have hle := he m
    have hlt := he' m
    rw [pow_succ, ← abs_pow] at hlt
    rw [← abs_pow] at hle
    set u := lam ^ e m
    have hu : 0 < |u| := abs_pos.2 (pow_ne_zero _ fun h => by simp [h] at hlam; linarith)
    have h4 : (0 : ℝ) < 4 ^ m := by positivity
    have hA : (u⁻¹ * 4 ^ m) ^ 2 ≤ lam ^ 2 := by
      rw [← sq_abs (u⁻¹ * _), ← sq_abs lam, abs_mul, abs_inv, abs_of_pos h4]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [inv_mul_le_iff₀ hu]
      exact hlt.le
    have hB : (u * (1 / 4) ^ m) ^ 2 ≤ 1 := by
      rw [← sq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 4) ^ m)]
      refine pow_le_one₀ (by positivity) ?_
      calc |u| * (1 / 4) ^ m ≤ 4 ^ m * (1 / 4) ^ m := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
    linarith
  have hinf : Tendsto e atTop atTop := tendsto_atTop.2 fun b => by
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
      (show (1 : ℝ) < 4 by norm_num)).eventually_ge_atTop (|lam| ^ b)] with m hm
    by_contra! hlt
    exact absurd ((he' m).trans_le (pow_le_pow_right₀ hlam.le hlt)) (not_lt.2 hm)
  refine lineDirection_injective (tendsto_nhds_unique
    (isBoundaryImage_boundaryMap h₀ hc₀ h₁ hc₁ _ P _ _ rfl hray) ?_)
  exact ((tendsto_diskPoint_pow hμ hQ).comp hinf).congr fun m =>
    (orbitPoint_eq (coe_pow_eq hN (e m))).symm

/-- Endpoints go to endpoints. -/
theorem boundaryMap_mem_geodesicEndpoints {x : ℙ ℝ (Fin 2 → ℝ)}
    (hx : x ∈ geodesicEndpoints ρ₀) : boundaryMap ρ₀ ρ₁ x ∈ geodesicEndpoints ρ₁ := by
  obtain ⟨γ, hγ, hx⟩ := mem_geodesicEndpoints_iff.1 hx
  exact mem_geodesicEndpoints_iff.2 ⟨γ, hγ, isAttracting_boundaryMap h₀ hc₀ h₁ hc₁ hx⟩

/-- The map back inverts the map on the endpoints. -/
theorem boundaryMap_leftInverse_of_mem {x : ℙ ℝ (Fin 2 → ℝ)} (hx : x ∈ geodesicEndpoints ρ₀) :
    boundaryMap ρ₁ ρ₀ (boundaryMap ρ₀ ρ₁ x) = x := by
  obtain ⟨γ, -, hx⟩ := mem_geodesicEndpoints_iff.1 hx
  exact (isAttracting_boundaryMap h₁ hc₁ h₀ hc₀
    (isAttracting_boundaryMap h₀ hc₀ h₁ hc₁ hx)).unique hx

/-- **The boundary map is a bijection**, with the map back as inverse. -/
theorem boundaryMap_leftInverse :
    Function.LeftInverse (boundaryMap ρ₁ ρ₀) (boundaryMap ρ₀ ρ₁) := fun x => by
  obtain ⟨C, hC, hcov⟩ := id hc₀
  obtain ⟨k, hk⟩ := exists_frameInfty_eq x
  choose v hv hmem hnear using fun n : ℕ => exists_endpoint_near hC hcov k ((n : ℝ) + 1)
  have hto : Tendsto (fun n => lineDirection (mk ℝ (v n) (hv n))) atTop (𝓝 (lineDirection x)) := by
    have hb : Tendsto (fun n => lineDirection (k⁻¹ • mk ℝ (v n) (hv n))) atTop
        (𝓝 (lineDirection (frameInfty 1))) := by
      set w := fun n => ((k⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v n
      have hz : Tendsto (fun n => w n 1 / w n 0) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
        have h := hnear n
        have h0 : 0 < |w n 0| := lt_of_le_of_lt (mul_nonneg (by positivity) (abs_nonneg _)) h
        rw [Real.norm_eq_abs, abs_div, div_le_div_iff₀ h0 (by positivity)]
        linarith
      have he : ∀ n, lineDirection (k⁻¹ • mk ℝ (v n) (hv n)) =
          (1 / (1 + (w n 1 / w n 0) ^ 2), w n 1 / w n 0 / (1 + (w n 1 / w n 0) ^ 2)) := fun n => by
        have h0 : w n 0 ≠ 0 := fun h0 => by
          have h := hnear n
          simp only [w] at h0
          rw [h0, abs_zero] at h
          exact absurd h (not_lt.2 (mul_nonneg (by positivity) (abs_nonneg _)))
        rw [smul_mk_eq, lineDirection_mk]
        refine Prod.ext ?_ ?_ <;> (simp only [w] at h0 ⊢; field_simp)
      simp only [he, lineDirection_frameInfty_one]
      have hden : Tendsto (fun n => 1 + (w n 1 / w n 0) ^ 2) atTop (𝓝 1) := by
        simpa using (hz.pow 2).const_add 1
      exact Tendsto.prodMk_nhds
        (by simpa [one_div] using hden.inv₀ one_ne_zero)
        (by simpa [Pi.div_def] using hz.div hden one_ne_zero)
    have h := (continuousAt_moveDisk k (frameInfty 1)).tendsto.comp hb
    rw [moveDisk_lineDirection, ← frameInfty_mul, mul_one, hk] at h
    exact h.congr fun n => by rw [Function.comp_apply, moveDisk_lineDirection, smul_inv_smul]
  have step : ∀ {ρ ρ' : Γ →* PSL(2, ℝ)} (_ : IsDiscreteFaithful ρ) (_ : IsCocompactRep ρ)
      (_ : IsDiscreteFaithful ρ') (_ : IsCocompactRep ρ') {z : ℕ → ℙ ℝ (Fin 2 → ℝ)}
      {z₀ : ℙ ℝ (Fin 2 → ℝ)},
      Tendsto (fun n => lineDirection (z n)) atTop (𝓝 (lineDirection z₀)) →
        Tendsto (fun n => lineDirection (boundaryMap ρ ρ' (z n))) atTop
          (𝓝 (lineDirection (boundaryMap ρ ρ' z₀))) := by
    intro ρ ρ' a b c d z z₀ hz
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hz.eventually (continuousAt_boundaryMap a b c d z₀ hε)] with n hn
    exact hn (z n) rfl
  refine lineDirection_injective (tendsto_nhds_unique
    (step h₁ hc₁ h₀ hc₀ (step h₀ hc₀ h₁ hc₁ hto)) (hto.congr fun n => ?_))
  rw [boundaryMap_leftInverse_of_mem h₀ hc₀ h₁ hc₁ (hmem n)]

end

end GarsideBaxter.HigherTeichmuller

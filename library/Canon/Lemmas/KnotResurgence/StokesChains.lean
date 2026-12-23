/-
Stokes matrices: their constant terms, and the examples with one branch point.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.MirrorBranch
import Canon.Lemmas.FurtherProofs.StokesIntegrality.HalfPlanes

/-!
# Chains of singular points, and examples of Stokes matrices

* a Stokes matrix reads the constants at the points of its half-plane alone;
* if no constants can be composed, it is the identity with the constants of its half-plane;
* if the exponents have the same real part, its constant term consists of the identity and the
  constants at real points;
* the series with a branch point at `1` or `-1` and the series `X`: their points, lateral sums and
  Stokes matrices, and the jump of their continued sums;
* two copies of the series `1`: no constants, and many matrices that connect the sums.
-/

noncomputable section

open Complex Filter Set

open scoped Real Topology

namespace Resurgence.StokesChains

open PowerSeries PowerSeries.LogLaplace ExponentialFamily HalfPlaneSums StatementNotions.MirrorBranch

variable {J : Type*} (F : ExponentialFamily J)

/-- A Stokes matrix reads the constants at the points of its half-plane alone. -/
theorem stokesMatrix_congr {H : Set ℂ} {S S' : J → J → ℤ → ℂ}
    (h : ∀ σ σ' k, F.singularPoint σ σ' k ∈ H → S σ σ' k = S' σ σ' k) :
    F.stokesMatrix S H = F.stokesMatrix S' H := by
  have key : ∀ (c : List (J × ℤ)) (a : J),
      (∀ z ∈ List.zipWith (fun a p => F.singularPoint a p.1 p.2) (a :: c.map Prod.fst) c, z ∈ H) →
        chainProduct S a c = chainProduct S' a c := by
    intro c
    induction c with
    | nil => exact fun _ _ => rfl
    | cons p c ih =>
      intro a hz
      simp only [List.map_cons, List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp] at hz
      rw [chainProduct, chainProduct, h _ _ _ hz.1, ih _ hz.2]
  funext a b n
  exact finsum_mem_congr rfl fun c hc => key c a hc.2.2.1

/-- The empty chain joins a member to itself, with degree `0`. -/
theorem isChain_nil {H : Set ℂ} {a b : J} {n : ℤ} : F.IsChain H a b n [] ↔ a = b ∧ n = 0 := by
  simp [ExponentialFamily.IsChain, eq_comm]

/-- A chain with one point. -/
theorem isChain_singleton {H : Set ℂ} {a b : J} {n : ℤ} {p : J × ℤ} :
    F.IsChain H a b n [p] ↔ p = (b, n) ∧ F.singularPoint a b n ∈ H := by
  simp only [ExponentialFamily.IsChain, List.map_cons, List.map_nil, List.zipWith_cons_cons,
    List.zipWith_nil_right, List.sum_singleton, List.mem_singleton, forall_eq,
    List.pairwise_singleton, and_true, Prod.ext_iff]
  constructor
  · rintro ⟨rfl, rfl, h⟩
    exact ⟨⟨rfl, rfl⟩, h⟩
  · rintro ⟨⟨h1, h2⟩, h⟩
    exact ⟨h1, h2, h1 ▸ h2 ▸ h⟩

open Classical in
/-- If no two constants can be composed, a Stokes matrix is the identity together with the constants
at the points of its half-plane. -/
theorem stokesMatrix_of_terminal {S : J → J → ℤ → ℂ}
    (hS : ∀ a b k x l, S a b k ≠ 0 → S b x l = 0) (H : Set ℂ) (a b : J) (n : ℤ) :
    F.stokesMatrix S H a b n =
      (if a = b ∧ n = 0 then 1 else 0) + if F.singularPoint a b n ∈ H then S a b n else 0 := by
  rw [ExponentialFamily.stokesMatrix, finsum_mem_def, finsum_eq_sum_of_support_subset
    (s := {[], [(b, n)]}) _ fun c hc => ?_, Finset.sum_pair (by simp)]
  · simp only [indicator_apply, mem_ofPred_eq, isChain_nil, isChain_singleton, true_and,
      chainProduct, mul_one]
  · obtain ⟨h1, h2⟩ := indicator_apply_ne_zero.1 hc
    rcases c with - | ⟨p, - | ⟨q, c⟩⟩
    · simp
    · simp [((isChain_singleton F).1 h1).1]
    · simp only [Function.mem_support, chainProduct, mul_ne_zero_iff] at h2
      exact absurd (hS _ _ _ _ _ h2.1) h2.2.1

/-- If the exponents of its ends have the same real part, a chain of degree `0` in a half-plane has
at most one point. -/
theorem chain_zero {H : Set ℂ} {e : ℝ} (he : e ≠ 0) (hH : ∀ z ∈ H, 0 ≤ e * z.im) {a b : J}
    (hF : (F.singularPoint a b 0).im = 0) {c : List (J × ℤ)} (hc : F.IsChain H a b 0 c) :
    c = [] ∨ c = [(b, 0)] := by
  set l := List.zipWith (fun a p => F.singularPoint a p.1 p.2) (a :: c.map Prod.fst) c with hl
  have h0 : ∀ z ∈ l, z.im = 0 := by
    have hs : (l.map fun z => e * z.im).sum = 0 := by
      have h1 := FurtherProofs.StokesIntegrality.sum_points F c a
      rw [hc.1, hc.2.1, ← hl] at h1
      have h2 := map_list_sum Complex.imLm l
      rw [h1] at h2
      rw [List.sum_map_mul_left, ← show _ = (l.map Complex.im).sum from h2]
      exact (congrArg (e * ·) hF).trans (mul_zero e)
    intro z hz
    have := List.all_zero_of_le_zero_le_of_sum_eq_zero (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact hH z (hc.2.2.1 z hz)) hs (List.mem_map_of_mem hz)
    exact (mul_eq_zero.mp this).resolve_left he
  rcases c with - | ⟨p, - | ⟨q, c⟩⟩
  · exact .inl rfl
  · exact .inr (by rw [((isChain_singleton F).1 hc).1])
  · have h2 := List.rel_of_pairwise_cons hc.2.2.2 List.mem_cons_self
    simp only [hl, List.map_cons, List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp] at h0
    simp [mul_im, h0.1, h0.2.1] at h2

/-- If the exponents have the same real part, the constant term of a Stokes matrix is read off the
real axis: off the diagonal it consists of the constants at real points. -/
theorem stokesMatrix_zero (S : J → J → ℤ → ℂ) {a b : J} (hab : a ≠ b)
    (hF : (F.singularPoint a b 0).im = 0) :
    F.upperStokesMatrix S a b 0 = (if 0 < (F.singularPoint a b 0).re then S a b 0 else 0) ∧
      F.lowerStokesMatrix S a b 0 = if (F.singularPoint a b 0).re < 0 then S a b 0 else 0 := by
  classical
  have key : ∀ (H : Set ℂ) (e : ℝ), e ≠ 0 → (∀ z ∈ H, 0 ≤ e * z.im) →
      F.stokesMatrix S H a b 0 = if F.singularPoint a b 0 ∈ H then S a b 0 else 0 := by
    intro H e he hH
    have hset : {c | F.IsChain H a b 0 c} = {c | F.singularPoint a b 0 ∈ H ∧ c = [(b, 0)]} := by
      ext c
      refine ⟨fun hc => ?_, fun ⟨h, h'⟩ => h' ▸ (isChain_singleton F).2 ⟨rfl, h⟩⟩
      rcases chain_zero F he hH hF hc with rfl | rfl
      · exact absurd ((isChain_nil F).1 hc).1 hab
      · exact ⟨((isChain_singleton F).1 hc).2, rfl⟩
    rw [ExponentialFamily.stokesMatrix, hset]
    by_cases h : F.singularPoint a b 0 ∈ H <;> simp [h, chainProduct]
  constructor
  · rw [upperStokesMatrix, key _ 1 one_ne_zero fun z hz => ?_]
    · simp [upperHalf, hF]
    · rcases hz with h | h
      exacts [by linarith, by linarith [h.1]]
  · rw [lowerStokesMatrix, key _ (-1) (by simp) fun z hz => ?_]
    · simp [lowerHalf, hF]
    · rcases hz with h | h
      exacts [by linarith, by linarith [h.1]]

/-! ### Two copies of the series `1` -/

/-- A matrix of numbers whose rows have the sum `1` connects the sums of two copies of `1`. -/
theorem hasHalfPlaneJump_rows {A : Fin 2 → Fin 2 → ℂ} (hA : ∀ a, A a 0 + A a 1 = 1) (θ : ℝ)
    {U : Set ℂ} (h0 : (0 : ℂ) ∉ U) :
    twin.HasHalfPlaneJump (fun a b n => if n = 0 then A a b else 0) θ U := by
  refine ⟨fun _ _ => 1, fun _ _ => 1, fun σ => ⟨HalfPlaneSums.continuesSumsBelow_one h0 _,
    HalfPlaneSums.continuesSumsBelow_one h0 _⟩, fun τ _ σ => ?_⟩
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _)
    (f := fun p : Fin 2 × ℤ => (if p.2 = 0 then A σ p.1 else 0) *
      cexp (-twin.singularPoint σ p.1 p.2 / τ) * 1)
    (s := {((0 : Fin 2), (0 : ℤ)), (1, 0)}) fun p hp => by
      obtain ⟨b, n⟩ := p
      fin_cases b <;> simp_all
  rw [Finset.sum_pair (by simp)] at h
  simpa [twin, ExponentialFamily.singularPoint, hA] using h

/-- The series `1` has no singularities, so `0` gives the Stokes constants of two copies. -/
theorem isStokesData_twin : twin.IsStokesData 0 := by
  refine ⟨fun _ => (continuesOutside_one_X _).1, fun _ _ _ _ => rfl,
    fun θ => ⟨1, one_pos, fun t _ => ⟨fun _ => 1, fun _ => 1, fun _ => ⟨?_, ?_⟩, fun σ => ?_⟩⟩⟩
  · exact lateralLimit_one _ nhdsWithin_le_nhds
  · exact lateralLimit_one _ nhdsWithin_le_nhds
  · rw [sub_self]
    exact hasSum_zero.congr_fun fun p => by simp

/-! ### One branch point -/

/-- The polar form of the points of a ray. -/
theorem exp_log_add {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    cexp (Real.log t + θ * I) = (t : ℂ) * Circle.exp θ := by
  rw [exp_add, ← ofReal_exp, Real.exp_log ht, Circle.coe_exp]

/-- The sum over a ray with the one constant `-2πi`, at the point of `(1, 0)`. -/
theorem hasSum_mirrorConstants (F : ExponentialFamily (Fin 2)) (σ : Fin 2) (θ : ℝ)
    (g : Fin 2 × ℤ → ℂ) (s : ℂ) (h1 : σ = 0 → (1, 0) ∈ F.onRay 0 θ → s = -(2 * π * I) * g (1, 0))
    (h0 : ¬ (σ = 0 ∧ (1, 0) ∈ F.onRay 0 θ) → s = 0) :
    HasSum (fun p : F.onRay σ θ => mirrorConstants σ p.1.1 p.1.2 * g p.1) s := by
  have hone : ∀ p : F.onRay σ θ, mirrorConstants σ p.1.1 p.1.2 ≠ 0 →
      σ = 0 ∧ p.1 = (1, 0) := fun p hp => by
    simp only [mirrorConstants, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp
    exact ⟨hp.1.1, Prod.ext hp.1.2.1 hp.1.2.2⟩
  by_cases h : σ = 0 ∧ (1, 0) ∈ F.onRay 0 θ
  · obtain ⟨rfl, h⟩ := h
    rw [h1 rfl h]
    convert hasSum_single (⟨_, h⟩ : F.onRay 0 θ) fun p hp => ?_ using 1
    · simp [mirrorConstants]
    · by_contra h'
      exact hp (Subtype.ext (hone p (left_ne_zero_of_mul h')).2)
  · rw [h0 h]
    refine hasSum_zero.congr_fun fun p => ?_
    by_contra h'
    obtain ⟨rfl, hp⟩ := hone p (left_ne_zero_of_mul h')
    exact h ⟨rfl, hp ▸ p.2⟩

/-- The sine is negative in the lower half-plane. -/
theorem sin_neg_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo π (2 * π)) : Real.sin θ < 0 := by
  rw [← Real.sin_sub_two_pi]
  exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hθ.2]) (by linarith [hθ.1])

/-- The branch point `1` of `mirrorX` lies on the positive axis, that of `branchX`, `-1`, on the
negative one. -/
theorem mem_onRay_branch {θ : ℝ} :
    (θ ∈ Ico 0 π → ((1, 0) ∈ mirrorX.onRay 0 θ ↔ θ = 0)) ∧
      (θ ∈ Ico π (2 * π) → ((1, 0) ∈ branchX.onRay 0 θ ↔ θ = π)) := by
  constructor <;> intro hθ
  · refine ⟨fun ⟨s, hs, h⟩ => ?_, fun h => ⟨1, one_pos, by simp [singularPoint_branchX.2, h]⟩⟩
    rw [singularPoint_branchX.2] at h
    have hi := congrArg Complex.im h
    rw [one_im, im_ofReal_mul, im_circle] at hi
    by_contra h0
    exact mul_ne_zero hs.ne' (Real.sin_pos_of_mem_Ioo ⟨lt_of_le_of_ne hθ.1 (Ne.symm h0), hθ.2⟩).ne'
      hi.symm
  · refine ⟨fun ⟨s, hs, h⟩ => ?_, fun h => ⟨1, one_pos, by simp [singularPoint_branchX.1, h]⟩⟩
    rw [singularPoint_branchX.1] at h
    have hi := congrArg Complex.im h
    rw [neg_im, one_im, neg_zero, im_ofReal_mul, im_circle] at hi
    by_contra h0
    exact mul_ne_zero hs.ne' (sin_neg_of_mem_Ioo ⟨lt_of_le_of_ne hθ.1 (Ne.symm h0), hθ.2⟩).ne
      hi.symm

/-- Only the pair `(1, 0)` has its point on the axis of the branch point. -/
theorem onRay_branch :
    (∀ p ∈ mirrorX.onRay 0 0, p = (1, 0)) ∧ ∀ p ∈ branchX.onRay 0 π, p = (1, 0) := by
  refine ⟨fun p hp => onRay_zero ⟨p, hp⟩, ?_⟩
  rintro ⟨x, k⟩ ⟨s, hs, he⟩
  have hpt : branchX.singularPoint 0 x k = (if x = 1 then -1 else 0) + 2 * π * I * k := by
    fin_cases x <;> simp [ExponentialFamily.singularPoint, branchX]
  rw [hpt] at he
  have hk : k = 0 := by
    have := congrArg Complex.im he
    split_ifs at this <;> simpa [Real.pi_ne_zero] using this
  subst hk
  fin_cases x
  · have := congrArg Complex.re he
    simp at this
    exact absurd this hs.ne'
  · rfl

/-- On the rays with arguments in `[π, 2π)` the lateral sums of the logarithm differ on the negative
axis alone. -/
theorem exists_lateralLimits_lower {t θ : ℝ} (ht : 0 < t) (hθ : θ ∈ Ico π (2 * π)) :
    ∃ a b, HasLateralLimit logSeries ((t : ℂ) * Circle.exp θ) (𝓝[>] 0) a ∧
      HasLateralLimit logSeries ((t : ℂ) * Circle.exp θ) (𝓝[<] 0) b ∧
      a - b = if θ = π then -(2 * π * I) * cexp (1 / ((t : ℂ) * Circle.exp θ)) else 0 := by
  set τ := (t : ℂ) * Circle.exp θ with hτ
  split_ifs with h
  · obtain ⟨a, b, ha, hb, hab⟩ := exists_lateralBorelSums ht
    have e : τ = (-t : ℂ) := by simp [hτ, h]
    rw [e]
    exact ⟨a, b, hasLateralLimit_of_sums ha, hasLateralLimit_of_sums hb, by rw [hab]; ring⟩
  · have hs : τ ∈ slitPlane := mem_slitPlane_iff.mpr <| .inr <| by
      rw [hτ, im_ofReal_mul, im_circle]
      exact mul_ne_zero ht.ne' (sin_neg_of_mem_Ioo ⟨lt_of_le_of_ne hθ.1 (Ne.symm h), hθ.2⟩).ne
    exact ⟨laplace 1 τ, laplace 1 τ,
      hasLateralLimit_of_sums ((eventually_hasBorelSumAlong hs).filter_mono nhdsWithin_le_nhds),
      hasLateralLimit_of_sums ((eventually_hasBorelSumAlong hs).filter_mono nhdsWithin_le_nhds),
      sub_self _⟩

/-- The law of the negative axis for `branchX`: the lateral sums of the first series differ by
`-2πi exp (1/τ)`, the second series has the sum `τ`, and only the pair `(1, 0)` has its point on the
axis. -/
theorem law_branchX {t : ℝ} (ht : 0 < t) {u l : Fin 2 → ℂ}
    (h : ∀ σ, HasLateralLimit (branchX.series σ) ((t : ℂ) * Circle.exp π) (𝓝[>] 0) (u σ) ∧
      HasLateralLimit (branchX.series σ) ((t : ℂ) * Circle.exp π) (𝓝[<] 0) (l σ))
    {f : branchX.onRay 0 π → ℂ} {s : ℂ} (hs : HasSum f s) :
    u 0 - l 0 = -(2 * π * I) * cexp (1 / -(t : ℂ)) ∧ l 1 = -t ∧ ∃ h1, s = f ⟨(1, 0), h1⟩ := by
  have h0 : π ∈ Ico π (2 * π) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hτ : (t : ℂ) * Circle.exp π = -t := by simp
  obtain ⟨a, b, ha, hb, hab⟩ := exists_lateralLimits_lower ht h0
  rw [if_pos rfl, hτ] at hab
  refine ⟨?_, ?_, (mem_onRay_branch.2 h0).2 rfl, hs.unique (hasSum_single ⟨(1, 0), _⟩
    fun p hp => absurd (Subtype.ext (onRay_branch.2 p.1 p.2)) hp)⟩
  · rw [lateralLimit_unique (h 0).1 ha, lateralLimit_unique (h 0).2 hb, hab]
  · rw [lateralLimit_unique (h 1).2 (lateralLimit_X _ nhdsWithin_le_nhds), hτ]

/-- The matrix `S⁺` of `mirrorX` and the matrix `S⁻` of `branchX` have the entry `-2πi`. -/
theorem stokesMatrix_branch :
    mirrorX.upperStokesMatrix mirrorConstants = branchMatrix ∧
      branchX.lowerStokesMatrix mirrorConstants = branchMatrix := by
  have h : ∀ a b k x l, mirrorConstants a b k ≠ 0 → mirrorConstants b x l = 0 := by
    intro a b k x l h
    simp only [mirrorConstants, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
    simp [mirrorConstants, h.1.2.1]
  constructor <;> funext a b n
  · rw [upperStokesMatrix, stokesMatrix_of_terminal _ h, branchMatrix]
    congr 1
    · congr
    by_cases h1 : a = 0 ∧ b = 1 ∧ n = 0
    · obtain ⟨rfl, rfl, rfl⟩ := h1
      simp [singularPoint_branchX.2, upperHalf, mirrorConstants]
    · simp [mirrorConstants, h1]
  · rw [lowerStokesMatrix, stokesMatrix_of_terminal _ h, branchMatrix]
    congr 1
    · congr
    by_cases h1 : a = 0 ∧ b = 1 ∧ n = 0
    · obtain ⟨rfl, rfl, rfl⟩ := h1
      simp [singularPoint_branchX.1, lowerHalf, mirrorConstants]
    · simp [mirrorConstants, h1]

/-- The sums over the rows of `branchMatrix`. -/
theorem hasSum_branchMatrix (g : Fin 2 × ℤ → ℂ) (σ : Fin 2) :
    HasSum (fun p : Fin 2 × ℤ => branchMatrix σ p.1 p.2 * g p)
      (g (σ, 0) - if σ = 0 then 2 * π * I * g (1, 0) else 0) := by
  have h1 : HasSum (fun p => (if σ = p.1 ∧ p.2 = 0 then 1 else 0) * g p) (g (σ, 0)) := by
    convert hasSum_single (σ, (0 : ℤ)) fun p hp => ?_ using 1
    · simp
    · rw [if_neg fun h => hp (Prod.ext h.1.symm h.2), zero_mul]
  have h2 := hasSum_single (f := fun p : Fin 2 × ℤ =>
    (if σ = 0 ∧ p.1 = 1 ∧ p.2 = 0 then -(2 * π * I) else 0) * g p) (1, 0) fun p hp => by
      rw [if_neg fun h => hp (Prod.ext h.2.1 h.2.2), zero_mul]
  have h3 : HasSum (fun p : Fin 2 × ℤ => branchMatrix σ p.1 p.2 * g p) _ :=
    (h1.add h2).congr_fun fun p => add_mul _ _ _
  convert h3 using 1
  by_cases hσ : σ = 0 <;> simp [hσ, sub_eq_add_neg]

/-! ### Continued sums at a point -/

/-- Every ray of the open upper (lower) half-plane enters the upper (lower) horodisc. -/
private theorem eventually_mem_horodisc {φ R : ℝ} :
    (0 < Real.sin φ → ∀ᶠ s : ℝ in 𝓝[>] 0, R < (-1 / ((s : ℂ) * Circle.exp φ)).im) ∧
      (Real.sin φ < 0 → ∀ᶠ s : ℝ in 𝓝[>] 0, (-1 / ((s : ℂ) * Circle.exp φ)).im < -R) := by
  have e : ∀ s : ℝ, 0 < s → (-1 / ((s : ℂ) * Circle.exp φ)).im = Real.sin φ * s⁻¹ := by
    intro s hs
    rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg, im_ofReal_mul,
      im_circle, Complex.normSq_mul, normSq_ofReal, normSq_eq_norm_sq, Circle.norm_coe, one_pow,
      mul_one, mul_div_mul_left _ _ hs.ne', div_eq_mul_inv]
  constructor <;> intro h
  · filter_upwards [self_mem_nhdsWithin,
      (tendsto_inv_nhdsGT_zero.const_mul_atTop h).eventually_gt_atTop R] with s hs hR
    rwa [e s hs]
  · filter_upwards [self_mem_nhdsWithin,
      (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg h).eventually_lt_atBot (-R)] with s hs hR
    rwa [e s hs]

/-- At small points of the ray of direction `φ` a continued sum is the sum in each admissible
direction less than a right angle away from `φ`. -/
private theorem eventually_sum {f : PowerSeries ℂ} {θ : ℝ} {U : Set ℂ} {G : ℂ → ℂ}
    (h : f.ContinuesSumsBelow θ U G) :
    ∃ δ > (0 : ℝ), ∀ α ∈ Set.Ioo (θ - δ) θ, ∀ φ : ℝ, 0 < Real.cos (φ - α) →
      ∀ᶠ s : ℝ in 𝓝[>] 0, (s : ℂ) * Circle.exp φ ∈ U →
        0 < Real.cos (α - ((s : ℂ) * Circle.exp φ).arg) ∧
          HasBorelSumAlong f ((s : ℂ) * Circle.exp φ) (α - ((s : ℂ) * Circle.exp φ).arg)
            (G ((s : ℂ) * Circle.exp φ)) := by
  obtain ⟨-, δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun α hα φ hc => ?_⟩
  obtain ⟨r, hr, h⟩ := h α hα _ hc
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)]
    with s hs hsr hU
  have hs' : (0 : ℝ) < s := hs
  have hn : ‖(s : ℂ) * Circle.exp φ‖ = s := by simp [abs_of_pos hs']
  have h0 : (s : ℂ) * Circle.exp φ ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact hs'.ne')
  have hre : ((s : ℂ) * Circle.exp φ * Circle.exp (-α)).re = s * Real.cos (φ - α) := by
    rw [mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, re_ofReal_mul, re_circle, sub_eq_add_neg]
  have harg : Real.cos (α - ((s : ℂ) * Circle.exp φ).arg) = Real.cos (φ - α) := by
    rw [Real.cos_sub, Real.cos_sub, Complex.cos_arg h0, Complex.sin_arg, hn, re_ofReal_mul,
      im_ofReal_mul, re_circle, im_circle, mul_div_cancel_left₀ _ hs'.ne',
      mul_div_cancel_left₀ _ hs'.ne']
    ring
  refine ⟨harg ▸ hc, h _ hU (by rwa [hn]) ?_⟩
  rw [hn, hre, mul_comm]

/-- Finitely many series with sums continued to a lower horodisc from the directions just below `π`
and just below `ω`, where `exp (i ω) = 1`: at some small point of the third quadrant the values are
sums in a direction of the second quadrant and in one of the lower half-plane. -/
theorem exists_sums_lower {J : Type*} [Finite J] {f : J → PowerSeries ℂ} {R ω : ℝ}
    (hω : Circle.exp ω = 1) {G H : J → ℂ → ℂ}
    (h : ∀ i, (f i).ContinuesSumsBelow π {τ | (-1 / τ).im < -R} (G i) ∧
      (f i).ContinuesSumsBelow ω {τ | (-1 / τ).im < -R} (H i)) :
    ∃ (τ : ℂ) (α β : ℝ), (-1 / τ).im < -R ∧ ‖τ‖ < 1 ∧ τ.re < 0 ∧ τ.im < 0 ∧
      ((Circle.exp α : ℂ) * τ).re < 0 ∧ 0 < ((Circle.exp α : ℂ) * τ).im ∧
      ((Circle.exp β : ℂ) * τ).im < 0 ∧ ∀ i,
        (0 < Real.cos α ∧ HasBorelSumAlong (f i) τ α (G i τ)) ∧
          0 < Real.cos β ∧ HasBorelSumAlong (f i) τ β (H i τ) := by
  choose δ hδ hG using fun i => eventually_sum (h i).1
  choose ε hε hH using fun i => eventually_sum (h i).2
  have h1 : Real.cos ω = 1 := by rw [← re_circle, hω]; simp
  have h2 : Real.sin ω = 0 := by rw [← im_circle, hω]; simp
  obtain ⟨a, ha, ha0, ha1⟩ := ((eventually_all.2 fun i => nhdsWithin_le_nhds
    ((gt_mem_nhds (hδ i)).and (gt_mem_nhds (hε i)))).and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists (f := 𝓝[>] (0 : ℝ))
  have hπ := Real.pi_gt_three
  set φ : ℝ := -(π / 2 + 3 * a / 4) with hφ
  have hcα : 0 < Real.cos (φ - (π - a / 2)) := by
    rw [← Real.cos_add_two_pi]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcβ : 0 < Real.cos (φ - (ω - a)) := by
    rw [show φ - (ω - a) = φ + a - ω by ring, Real.cos_sub, h1, h2, mul_one, mul_zero, add_zero]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin : Real.sin φ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have hcos : Real.cos φ < 0 := by
    rw [hφ, Real.cos_neg]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  obtain ⟨s, hU, hsum, hs⟩ := (((eventually_mem_horodisc (R := R)).2 hsin).and
    ((eventually_all.2 fun i => (hG i (π - a / 2) ⟨by linarith [(ha i).1], by linarith⟩ φ hcα).and
      (hH i (ω - a) ⟨by linarith [(ha i).2], by linarith⟩ φ hcβ)).and
        (Ioo_mem_nhdsGT (zero_lt_one' ℝ)))).exists
  set τ : ℂ := (s : ℂ) * Circle.exp φ with hτ
  have hn : ‖τ‖ = s := by simp [hτ, abs_of_pos hs.1]
  refine ⟨τ, π - a / 2 - τ.arg, ω - a - τ.arg, hU, hn ▸ hs.2, ?_, ?_, ?_, ?_, ?_,
    fun i => ⟨(hsum i).1 hU, (hsum i).2 hU⟩⟩
  · rw [hτ, re_ofReal_mul, re_circle]
    exact mul_neg_of_pos_of_neg hs.1 hcos
  · rw [hτ, im_ofReal_mul, im_circle]
    exact mul_neg_of_pos_of_neg hs.1 hsin
  · rw [re_dir, hn, Real.cos_pi_sub, mul_neg, neg_lt_zero]
    exact mul_pos hs.1 (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · rw [im_dir, hn, Real.sin_pi_sub]
    exact mul_pos hs.1 (Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · rw [im_dir, hn, Real.sin_sub, h1, h2, zero_mul, one_mul, zero_sub, mul_neg, neg_lt_zero]
    exact mul_pos hs.1 (Real.sin_pos_of_mem_Ioo ⟨ha0, by linarith⟩)

/-- The same for `branchX`: the sums continued from below `π` and below `ω` differ by
`2πi exp (1/τ)`. -/
theorem exists_sums_branchX {R ω : ℝ} (hω : Circle.exp ω = 1) {G H : Fin 2 → ℂ → ℂ}
    (h : ∀ i, (branchX.series i).ContinuesSumsBelow π {τ | (-1 / τ).im < -R} (G i) ∧
      (branchX.series i).ContinuesSumsBelow ω {τ | (-1 / τ).im < -R} (H i)) :
    ∃ τ ≠ 0, (-1 / τ).im < -R ∧ ‖τ‖ < 1 ∧ G 0 τ = H 0 τ + 2 * π * I * cexp (1 / τ) ∧
      G 1 τ = τ ∧ H 1 τ = τ := by
  obtain ⟨τ, α, β, hU, hn, hre, him, -, hα, hβ, hs⟩ := exists_sums_lower hω h
  refine ⟨τ, fun h0 => by simp [h0] at him, hU, hn, ?_, sum_unique (hs 1).1.2 (sum_X _ (hs 1).1.1),
    sum_unique (hs 1).2.2 (sum_X _ (hs 1).2.1)⟩
  rw [sum_unique (hs 0).1.2 (hasBorelSumAlong_crossed hre him (hs 0).1.1 hα),
    sum_unique (hs 0).2.2 (hasBorelSumAlong_same_side (d := I)
      (fun z => mem_slitPlane_of_re_mul_I_pos) (by simpa using him) (hs 0).2.1
        (by rwa [mul_I_re, neg_pos]))]

end Resurgence.StokesChains

end

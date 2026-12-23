import Canon.Lemmas.KnotResurgence.HalfPlaneJump.Connection
import Canon.Lemmas.KnotResurgence.StokesUnique.Powers

/-!
# The lateral Borel sums have the series as their expansions

Let the Borel transforms of a finite family have one exponential type in all sectors without
singular points, and let constants of at most exponential growth give the jumps of the transseries
`τ^(v σ) φ_σ` on all rays of a half-plane.  Then the lower lateral sums on each of these rays have
the series of the family as their asymptotic expansions.  This also holds on the imaginary axis,
where the rays of singular points accumulate: there the lateral sums are sums over paths of singular
points, and all paths but the empty one contribute exponentially small terms.

## Main definitions

* `Resurgence.ExponentialFamily.powerWeight`: the weights of the singular points for series with
  powers of `τ`.

## Main results

* `Resurgence.ExponentialFamily.exists_hasExpansion`: the expansions.
-/

open Complex Filter Set PowerSeries
open scoped Real Topology

noncomputable section

namespace Resurgence.ExponentialFamily

variable {J : Type*} {F : ExponentialFamily J}

/-- If the weights are small, the sum over the paths is close to the term of the empty path. -/
theorem norm_pathSum_sub_le [Finite J] {w m : J → J → ℤ → ℂ} {H : Set ℂ}
    (hm : Summable fun q : J × J × ℤ => m q.1 q.2.1 q.2.2) {ε V : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : ∀ a b k, F.singularPoint a b k ∈ H → ‖w a b k‖ ≤ ε * ‖m a b k‖) {v : J → ℂ}
    (hv : ∀ a, ‖v a‖ ≤ V) (σ : J) :
    ‖F.pathSum w H v σ - v σ‖ ≤ ε * ((∑' c : F.paths univ σ, ‖chainProduct m σ c‖) * V) := by
  classical
  have hw' (a b : J) (k : ℤ) (h : F.singularPoint a b k ∈ H) : ‖w a b k‖ ≤ ‖m a b k‖ :=
    (hw a b k h).trans (mul_le_of_le_one_left (norm_nonneg _) hε1)
  have hV : 0 ≤ V := (norm_nonneg _).trans (hv σ)
  have h1 := summable_norm_chainProduct (F := F) hm σ
  have h2 := h1.comp_injective (inclusion_injective (paths_subset_univ (H := H)))
  rw [pathSum, (summable_pathSum hm hw' v σ).tsum_eq_add_tsum_ite ⟨[], nil_mem_paths⟩]
  have h3 : chainProduct w σ [] * v (pathEnd σ []) = v σ := one_mul _
  rw [h3, add_sub_cancel_left]
  refine (tsum_of_norm_bounded ((h2.mul_right V).mul_left ε).hasSum fun c => ?_).trans ?_
  · split_ifs with hc
    · rw [norm_zero]
      exact mul_nonneg hε (mul_nonneg (norm_nonneg _) hV)
    · rw [norm_mul, ← mul_assoc]
      refine mul_le_mul ?_ (hv _) (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))
      obtain ⟨c, hc'⟩ := c
      cases c with
      | nil => exact absurd rfl hc
      | cons p c =>
        obtain ⟨h4, -, h5⟩ := cons_mem_paths.1 hc'
        simp only [Function.comp_apply, chainProduct, norm_mul]
        rw [← mul_assoc]
        exact mul_le_mul (hw _ _ _ h4) (norm_chainProduct_le hw' h5) (norm_nonneg _) (by positivity)
  · rw [tsum_mul_left, tsum_mul_right]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hV) hε
    exact tsum_comp_le_tsum_of_inj h1 (fun c => norm_nonneg _)
      (inclusion_injective (paths_subset_univ (H := H)))

open StokesUnique
open ComplementaryLemmas.StirlingStokes (hasLateralLimit_of_eventually)

/-- The real part that decides on the convergence on a ray. -/
theorem re_exp_mul_ray (y θ u : ℝ) :
    (Circle.exp y * (u * Circle.exp (-θ)) : ℂ).re = u * Real.cos (y - θ) := by
  rw [mul_left_comm, ← Circle.coe_mul, ← Circle.exp_add, re_ofReal_mul, LogLaplace.re_circle,
    sub_eq_add_neg]

/-- The sums of a sector have the series as their expansion on every ray near it. -/
theorem _root_.PowerSeries.IsSectorSum.hasExpansion {f : PowerSeries ℂ} {A a b θ x : ℝ} {s : ℂ → ℂ}
    (h : f.IsSectorSum A a b s) (hx : x ∈ Ioo a b) (hcos : 0 < Real.cos (x - θ)) :
    HasExpansion (Circle.exp θ) (fun u => s (u * Circle.exp (-θ))) f := by
  refine hasExpansion_of_hasBorelSumAlong hcos ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (A / Real.cos (x - θ))] with u hu hu'
  refine (hasBorelSumAlong_ray_iff hu).1 (h x hx _ ?_).2
  rw [re_exp_mul_ray]
  exact (div_lt_iff₀ hcos).1 hu'

variable {S : J → J → ℤ → ℂ} {A B C : ℝ} {v : J → ℂ} {α θ u : ℝ}

variable (F) in
/-- The **weight of a singular point for the series `τ^(v σ) φ_σ`** at `z = 1/τ`.  The power has the
argument of `τ` that belongs to the half-plane of the directions from `α` to `α + π`. -/
def powerWeight (α : ℝ) (v : J → ℂ) (S : J → J → ℤ → ℂ) (z : ℂ) (a b : J) (k : ℤ) : ℂ :=
  cexp ((v b - v a) * ((α + π / 2 : ℝ) * I - log (Circle.exp (α + π / 2) * z))) *
    F.jumpWeight S z a b k

/-- On a ray of the half-plane the weight has the power of its points. -/
theorem powerWeight_ray (hθ : θ ∈ Icc α (α + π)) (hu : 0 < u) (v : J → ℂ) (S : J → J → ℤ → ℂ)
    (a b : J) (k : ℤ) : F.powerWeight α v S (u * Circle.exp (-θ)) a b k =
      rayPow θ (v b - v a) u * F.jumpWeight S (u * Circle.exp (-θ)) a b k := by
  have h : log (Circle.exp (α + π / 2) * (u * Circle.exp (-θ)) : ℂ) =
      Real.log u + (α + π / 2 + -θ : ℝ) * I := by
    rw [mul_left_comm, ← Circle.coe_mul, ← Circle.exp_add, log_ofReal_mul hu (Circle.coe_ne_zero _),
      Circle.coe_exp, log_exp] <;>
    simp only [mul_I_im, ofReal_re] <;> linarith [hθ.1, hθ.2, Real.pi_pos]
  rw [powerWeight, rayPow, h]
  congr 3
  push_cast
  ring

/-- A half-plane turned by at most a right angle does not meet the cut of the logarithm. -/
theorem exp_mul_mem_slitPlane {x : ℝ} (hx : 0 ≤ Real.cos x) {z : ℂ} (hz : 0 < z.re) :
    Circle.exp x * z ∈ slitPlane := by
  rw [mem_slitPlane_iff, mul_re, mul_im, LogLaplace.re_circle, LogLaplace.im_circle]
  by_contra! h
  have h1 := mul_nonpos_of_nonneg_of_nonpos hx h.1
  nlinarith [mul_eq_zero_of_right (Real.sin x) h.2, Real.sin_sq_add_cos_sq x]

/-- The weights are holomorphic where the sums are. -/
theorem differentiableOn_powerWeight (hA0 : 0 ≤ A) (hθ : θ ∈ Icc α (α + π)) (v : J → ℂ)
    (S : J → J → ℤ → ℂ) (a b : J) (k : ℤ) :
    DifferentiableOn ℂ (fun z => F.powerWeight α v S z a b k) {z | A < (Circle.exp θ * z).re} := by
  intro z hz
  have hc : 0 ≤ Real.cos (α + π / 2 - θ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have h1 : Circle.exp (α + π / 2) * z = Circle.exp (α + π / 2 - θ) * (Circle.exp θ * z) := by
    rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, sub_add_cancel]
  have h2 : Circle.exp (α + π / 2) * z ∈ slitPlane :=
    h1 ▸ exp_mul_mem_slitPlane hc (hA0.trans_lt hz)
  refine DifferentiableAt.differentiableWithinAt ?_
  exact ((((differentiableAt_id.const_mul _).clog h2).const_sub _).const_mul _).cexp.mul
    (differentiable_jumpWeight S a b k z)

variable [Finite J] (hA0 : 0 ≤ A)
  (hF : ∀ (σ : J) (a b : ℝ), a < b → (∀ φ ∈ Ioo a b, ∀ t : ℝ, 0 < t →
      ∀ σ' k, F.singularPoint σ σ' k ≠ t * Circle.exp φ) →
    ∃ g : ℂ → ℂ, HasFPowerSeriesAt g (borelSeries (F.series σ)) 0 ∧
      ∀ a' b', a < a' → b' < b → ∃ C : ℝ, ∀ φ ∈ Icc a' b', ∀ t : ℝ, 0 ≤ t →
        AnalyticAt ℂ g (t * Circle.exp φ) ∧ ‖g (t * Circle.exp φ)‖ ≤ C * Real.exp (A * t))

/-- In a half turn from the real axis only the middle direction is on the imaginary axis. -/
theorem eq_add_of_cos_eq_zero (hα : Real.sin α = 0) (hθ : θ ∈ Ico α (α + π))
    (h : Real.cos θ = 0) : α + π / 2 = θ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · have h1 := cos_mul_cos_pos (θ := α + π) (x := θ) (by rw [Real.sin_add_pi, hα, neg_zero])
      ⟨by linarith, by linarith [hθ.2, Real.pi_pos]⟩
    rw [h, mul_zero] at h1
    exact h1.false
  · have h1 := cos_mul_cos_pos hα (x := θ) ⟨by linarith [hθ.1, Real.pi_pos], h'⟩
    rw [h, mul_zero] at h1
    exact h1.false

include hA0 hF in
/-- **The lower lateral sums have the series as their expansions** on the rays of a half-plane, also
on the imaginary axis. -/
theorem exists_hasExpansion (hα : Real.sin α = 0)
    (hSb : ∀ a b k, ‖S a b k‖ ≤ C * Real.exp (B * |(k : ℝ)|))
    (hS : ∀ θ ∈ Ico α (α + π), F.HasRayJump (F.powerWeight α v S) θ) (hθ : θ ∈ Ico α (α + π)) :
    ∃ s : J → ℝ → ℂ, (∀ᶠ u : ℝ in atTop, ∀ σ,
        (F.series σ).HasLateralLimit (u * Circle.exp (-θ))⁻¹ (𝓝[<] 0) (s σ u)) ∧
      ∀ σ, HasExpansion (Circle.exp θ) (s σ) (F.series σ) := by
  have hπ := Real.pi_pos
  by_cases hcθ : Real.cos θ ≠ 0
  · obtain ⟨δ, hδ, -, h⟩ := exists_isSectorSum_beside hA0 hF (univ_mem (f := 𝓝 θ)) hcθ
    choose s hs using fun σ => (h σ).1
    refine ⟨fun σ u => s σ (u * Circle.exp (-θ)), ?_, fun σ => ?_⟩
    · filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop A] with u hu huA σ
      refine hasLateralLimit_of_eventually ((hs σ).eventually_ray hu huA nhdsWithin_le_nhds ?_)
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hδ)] with x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · have hm : 0 < min δ 1 := lt_min hδ one_pos
      refine (hs σ).hasExpansion (x := θ - min δ 1 / 2) ⟨?_, by linarith⟩ ?_
      · linarith [min_le_left δ 1]
      · refine Real.cos_pos_of_mem_Ioo ⟨?_, by linarith⟩
        linarith [min_le_right δ 1, Real.pi_gt_three]
  rw [not_not] at hcθ
  have hαθ := eq_add_of_cos_eq_zero hα hθ hcθ
  -- below the imaginary axis the sums are those over the paths from the direction `φ`
  obtain ⟨φ, hφ⟩ : ∃ φ, φ + π / 3 = θ := ⟨θ - π / 3, sub_add_cancel _ _⟩
  have hcos {x : ℝ} (hx : x ∈ Ioo α θ) : Real.cos x ≠ 0 := fun h => by
    have h1 := cos_mul_cos_pos hα (x := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [h, mul_zero] at h1
    exact h1.false
  obtain ⟨L, hL⟩ := exists_isDirectionSums hA0 hF isOpen_Ioo (fun x hx => hcos hx)
    (fun x hx a b k => differentiableOn_powerWeight hA0 ⟨hx.1.le, by linarith [hx.2]⟩ v S a b k)
    fun x hx => hS x ⟨hx.1.le, by linarith [hx.2]⟩
  have hhalf {x : ℝ} (hx : x ∈ Icc φ θ) : 1 / 2 ≤ Real.cos (x - θ) := by
    rw [← Real.cos_pi_div_three, ← neg_sub, Real.cos_neg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hx.2]) (by linarith) (by linarith [hx.1])
  -- the singular points between these directions have a distance from the real axis
  have hpos {a b : J} {k : ℤ} (h : F.singularPoint a b k ∈ rays (Ico φ θ)) :
      0 < Real.cos α * (F.singularPoint a b k).im := by
    obtain ⟨x, hx, t, ht, h⟩ := h
    have h1 := Real.sin_pos_of_pos_of_lt_pi (x := x - α) (by linarith [hx.1]) (by linarith [hx.2])
    rw [Real.sin_sub, hα, mul_zero, sub_zero] at h1
    rw [h, im_ofReal_mul, LogLaplace.im_circle, mul_left_comm, mul_comm (Real.cos α)]
    exact mul_pos ht h1
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, ∀ a b k, F.singularPoint a b k ∈ rays (Ico φ θ) →
      δ ≤ Real.cos α * (F.singularPoint a b k).im := by
    have hc : |Real.cos α| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]
      simpa [hα] using Real.sin_sq_add_cos_sq α
    obtain ⟨δ, hδ, h⟩ := exists_pos_le_of_finite (P := {q : J × J × ℤ //
        F.singularPoint q.1 q.2.1 q.2.2 ∈ rays (Ico φ θ)})
      (f := fun q => Real.cos α * (F.singularPoint q.1.1 q.1.2.1 q.1.2.2).im)
      (((F.finite_setOf_abs_im_le 1).preimage Subtype.val_injective.injOn).subset fun q hq => by
        have h1 := abs_of_pos (hpos q.2)
        rw [abs_mul, hc, one_mul] at h1
        exact h1.trans_le hq)
    exact ⟨δ, hδ, fun a b k hq => h ⟨(a, b, k), hq⟩ (hpos hq)⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, max (max A (B + 1)) 1 < u₀ := exists_gt _
  obtain ⟨m, hm, hb⟩ := exists_bound_halfPlane (F := F) (R := max (max A (B + 1)) 1) hα hSb
    (zero_le_one.trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    (x := u₀ * Circle.exp (-θ)) (by rwa [hαθ, re_exp_mul_ray, sub_self, Real.cos_zero, mul_one])
  replace hb := hb.self_of_nhds
  -- their weights are exponentially small
  have hw : ∀ᶠ u : ℝ in atTop, ∀ a b k, F.singularPoint a b k ∈ rays (Ico φ θ) →
      ‖F.powerWeight α v S (u * Circle.exp (-θ)) a b k‖ ≤
        Real.exp (-(δ / 2 * (u - 2 * u₀))) * ‖m a b k‖ := by
    have h1 : ∀ᶠ u : ℝ in atTop, ∀ a b, ‖rayPow θ (v b - v a) u‖ ≤ Real.exp (δ / 2 * u) := by
      refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
      filter_upwards [((isBigO_rayPow θ (v b - v a)).trans_isLittleO
        (isLittleO_rpow_exp_pos_mul_atTop _ (half_pos hδ))).bound one_pos] with u hu
      rwa [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le] at hu
    filter_upwards [h1, eventually_ge_atTop u₀, eventually_gt_atTop 0] with u h1 hu hu0 a b k hq
    have hre (u : ℝ) : ‖F.jumpWeight S (u * Circle.exp (-θ)) a b k‖ =
        ‖S a b k‖ * Real.exp (-(u * (Real.cos α * (F.singularPoint a b k).im))) := by
      have h1 : (F.singularPoint a b k * (u * Circle.exp (-θ)) : ℂ).re =
          u * (Real.cos α * (F.singularPoint a b k).im) := by
        rw [mul_left_comm, re_ofReal_mul, mul_re, LogLaplace.re_circle, LogLaplace.im_circle,
          Real.cos_neg, Real.sin_neg, hcθ, ← hαθ, Real.sin_add_pi_div_two]
        ring
      rw [jumpWeight, norm_mul, norm_exp, neg_re, h1]
    have h2 : ‖F.jumpWeight S (u * Circle.exp (-θ)) a b k‖ ≤
        Real.exp (-(δ * (u - u₀))) * ‖m a b k‖ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb a b k (hpos hq).le) (Real.exp_pos _).le)
      rw [hre, hre, mul_left_comm (Real.exp _), ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      nlinarith [mul_nonneg (sub_nonneg.2 (hgap a b k hq)) (sub_nonneg.2 hu)]
    rw [powerWeight_ray (Ico_subset_Icc_self hθ) hu0, norm_mul]
    refine (mul_le_mul (h1 a b) h2 (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  have hsmall {u : ℝ} (hu : 2 * u₀ ≤ u) : Real.exp (-(δ / 2 * (u - 2 * u₀))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (half_pos hδ).le (sub_nonneg.2 hu)))
  obtain ⟨d, hd, -, hsec, -⟩ := hL φ ⟨by linarith, by linarith⟩
  have hL' (σ : J) : HasExpansion (Circle.exp θ) (fun u => L φ σ (u * Circle.exp (-θ)))
      (F.series σ) := by
    refine (hsec σ).hasExpansion (x := φ - min d 1 / 4) ⟨?_, ?_⟩ (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · linarith [min_le_left d 1]
    · linarith [lt_min hd one_pos]
    · linarith [min_le_right d 1, Real.pi_gt_three]
    · linarith [lt_min hd one_pos]
  refine ⟨fun σ u => F.pathSum (F.powerWeight α v S (u * Circle.exp (-θ))) (rays (Ico φ θ))
    (fun a => L φ a (u * Circle.exp (-θ))) σ, ?_, fun σ => ?_⟩
  · filter_upwards [hS θ hθ, hw, eventually_ge_atTop (2 * u₀), eventually_gt_atTop (2 * A),
      eventually_gt_atTop 0] with u ⟨upper, lower, h1, _⟩ hw hu huA hu0 σ
    have hw' {a b : J} {k : ℤ} (h : F.singularPoint a b k ∈ rays (Ico φ θ)) :
        ‖F.powerWeight α v S (u * Circle.exp (-θ)) a b k‖ ≤ ‖m a b k‖ :=
      (hw a b k h).trans (mul_le_of_le_one_left (norm_nonneg _) (hsmall hu))
    have e := hL.eq_of_lateralLimit hu0 (by linarith) hm (α := φ) ⟨by linarith, by linarith⟩
      (Ioo_subset_Ioo_left (by linarith)) (fun a b k hq => hw' hq) (fun a => (h1 a).2)
      (v := F.pathSum (F.powerWeight α v S (u * Circle.exp (-θ))) (rays (Ico φ θ))
        fun a => L φ a (u * Circle.exp (-θ))) (by
        filter_upwards [Ioo_mem_nhdsLT (by linarith : φ < θ)] with y hy
        have hy' := Ico_union_Ico_eq_Ico hy.1.le hy.2.le
        rw [hL.eq_pathSum hy.1.le (by linarith [hy.2])
          (fun x hx => ⟨by linarith [hx.1], hx.2.trans_lt hy.2⟩)
          (fun x hx => by
            rw [re_exp_mul_ray]
            nlinarith [hhalf ⟨hx.1, hx.2.trans hy.2.le⟩]) hm fun a b k hq =>
            hw' (rays_mono (Ico_subset_Ico_right hy.2.le) hq), ← hy',
          pathSum_rays_union (α := φ) _ (fun x hx v hv => hv.2.trans_le hx.1) hm
            (by rw [hy']; exact fun a b k hq => hw' hq)]
        rw [hy']
        exact Ico_subset_Ico_right (by linarith))
    rw [congrFun e σ]
    exact (h1 σ).2
  · obtain ⟨V, hV⟩ : ∃ V : ℝ, ∀ᶠ u : ℝ in atTop, ∀ a, ‖L φ a (u * Circle.exp (-θ))‖ ≤ V :=
      exists_bound_of_hasExpansion hL'
    refine (hL' σ).of_norm_sub_le (half_pos hδ)
      (M := Real.exp (δ * u₀) * ((∑' c : F.paths univ σ, ‖chainProduct m σ c‖) * V)) ?_
    filter_upwards [hV, hw, eventually_ge_atTop (2 * u₀)] with u hu hw hle
    refine (norm_pathSum_sub_le hm (Real.exp_pos _).le (hsmall hle) hw hu σ).trans_eq ?_
    rw [show -(δ / 2 * (u - 2 * u₀)) = δ * u₀ + -(δ / 2 * u) by ring, Real.exp_add]
    ring

end Resurgence.ExponentialFamily

/-
Vertical strands with one flat disk.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Respacing
import Canon.Lemmas.RibbonGraph.EvalLaws.Secant

/-!
# Vertical strands with a flat disk

A flat disk that is round up to a change of the first coordinate is an oval.  Up to isotopy,
vertical strands with an oval depend only on the numbers of strands on the left of the oval, through
it and on its right.

## Main definitions

* `Kirby.CubeTangle.IsOval`: ovals over an interval.

## Main results

* `Kirby.CubeTangle.isIsotopic_of_isOval`: ovals over one interval.
* `Kirby.CubeTangle.isIsotopic_of_strands_isOval`: any ovals.
-/

open CategoryTheory Function Metric Set TangleB FurtherNotions.KirbyHandles
open FurtherNotions.KirbyHandles.Undotted RibbonGraphB
open scoped ContDiff Topology

noncomputable section

/-- The secants of an increasing diffeomorphism are positive. -/
theorem TangleB.IsIncrDiffeo.secant_pos {g : ℝ → ℝ} (hg : IsIncrDiffeo g) (a b : ℝ) :
    0 < secant g a b :=
  intervalIntegral.intervalIntegral_pos_of_pos (Continuous.intervalIntegrable
    ((hg.contDiff.continuous_deriv (by simp)).comp (by fun_prop)) _ _) (fun _ => hg.deriv_pos _)
      one_pos

/-- A smooth map with a smooth left inverse has bijective derivatives. -/
theorem Function.LeftInverse.bijective_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f g : E → E} (h : LeftInverse g f) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : E) : Bijective (fderiv ℝ f x) := by
  have e : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = .id ℝ E := by
    rw [← fderiv_comp x (hg _) (hf _), h.comp_eq_id, fderiv_id]
  have hi : Injective (fderiv ℝ f x) :=
    LeftInverse.injective (g := fderiv ℝ g (f x)) fun v => DFunLike.congr_fun e v
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

namespace Kirby.CubeTangle

variable {X X' : Finset ℝ} {Δ Δ' : Set (ℝ × ℝ × ℝ)} {α β α' β' z z' : ℝ}

/-- A flat disk in the level `z` over the interval `[α, β]`, which is round up to a change of the
first coordinate. -/
def IsOval (Δ : Set (ℝ × ℝ × ℝ)) (α β z : ℝ) : Prop :=
  ∃ ρ : ℝ → ℝ, IsIncrDiffeo ρ ∧ ∃ x r, 0 < r ∧ ρ (x - r) = α ∧ ρ (x + r) = β ∧
    Δ = (fun p => (ρ p.1, p.2)) '' flatDisk x r z

/-- Changes of the first coordinate carry ovals to ovals. -/
theorem IsOval.image (h : IsOval Δ α β z) {f : ℝ → ℝ} (hf : IsIncrDiffeo f) :
    IsOval ((fun q => (f q.1, q.2)) '' Δ) (f α) (f β) z := by
  obtain ⟨ρ, hρ, x, r, hr, rfl, rfl, rfl⟩ := h
  exact ⟨_, hf.comp hρ, x, r, hr, rfl, rfl, image_image _ _ _⟩

/-- The equation of an oval. -/
theorem IsOval.exists_eq (h : IsOval Δ α β z) : α < β ∧ ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧
    (∀ t, 0 < c t) ∧ Δ = {p | p.2.1 ^ 2 ≤ (p.1 - α) * (β - p.1) * c p.1 ∧ p.2.2 = z} := by
  obtain ⟨ρ, hρ, x, r, hr, rfl, rfl, rfl⟩ := h
  have hg := hρ.invFun
  have hs := contDiff_secant hg.contDiff
  refine ⟨hρ.strictMono (by linarith), fun t => secant (invFun ρ) (ρ (x - r)) t *
    secant (invFun ρ) t (ρ (x + r)), (hs.comp (contDiff_const.prodMk contDiff_id)).mul
      (hs.comp (contDiff_id.prodMk contDiff_const)),
        fun t => mul_pos (hg.secant_pos _ _) (hg.secant_pos _ _), ?_⟩
  ext ⟨t, y, w⟩
  obtain ⟨u, rfl⟩ := hρ.surjective t
  have e₁ := sub_smul_secant hg.contDiff (ρ (x - r)) (ρ u)
  have e₂ := sub_smul_secant hg.contDiff (ρ u) (ρ (x + r))
  rw [hρ.invFun_apply, hρ.invFun_apply, smul_eq_mul] at e₁ e₂
  have e : (ρ u - ρ (x - r)) * (ρ (x + r) - ρ u) * (secant (invFun ρ) (ρ (x - r)) (ρ u) *
      secant (invFun ρ) (ρ u) (ρ (x + r))) = r ^ 2 - (u - x) ^ 2 := by
    rw [mul_mul_mul_comm, e₁, e₂]
    ring
  simp only [mem_ofPred_eq, e]
  constructor
  · rintro ⟨⟨u', y', w'⟩, ⟨h1, rfl⟩, e⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨e, rfl, rfl⟩ := e
    obtain rfl := hρ.strictMono.injective e
    exact ⟨by linarith [h1], rfl⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨(u, y, w), ⟨by simp only; linarith, rfl⟩, rfl⟩

/-- **Ovals over one interval**, with the same vertical strands. -/
theorem isIsotopic_of_isOval {K K' : CubeTangle X X}
    (hu : K.undotted = {p | p.1 ∈ X ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1}) (hu' : K'.undotted = K.undotted)
    (hd : K.disks = {Δ}) (hd' : K'.disks = {Δ'}) (hΔ : IsOval Δ α β z) (hΔ' : IsOval Δ' α β z') :
    K.IsIsotopic K' := by
  have hO : Δ ⊆ openBox 1 1 := subset_openBox_of_mem_disks (hd ▸ mem_singleton Δ)
  have hO' : Δ' ⊆ openBox 1 1 := subset_openBox_of_mem_disks (hd' ▸ mem_singleton Δ')
  obtain ⟨hαβ, a, ha, ha0, rfl⟩ := hΔ.exists_eq
  obtain ⟨-, b, hb, hb0, rfl⟩ := hΔ'.exists_eq
  -- the ratio of the widths
  obtain ⟨q, hq, hq0, hqa⟩ : ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ (∀ t, 0 < q t) ∧
      ∀ t, q t ^ 2 * a t = b t := by
    have h := fun t => div_pos (hb0 t) (ha0 t)
    refine ⟨fun t => √(b t / a t), (hb.div ha fun t => (ha0 t).ne').sqrt fun t => (h t).ne',
      fun t => Real.sqrt_pos.2 (h t), fun t => ?_⟩
    rw [Real.sq_sqrt (h t).le, div_mul_cancel₀ _ (ha0 t).ne']
  -- the heights
  have hmid : ∀ c : ℝ → ℝ, (∀ t, 0 < c t) → (0 : ℝ) ^ 2 ≤
      ((α + β) / 2 - α) * (β - (α + β) / 2) * c ((α + β) / 2) := fun c hc => by
    have h1 : 0 < (α + β) / 2 - α := by linarith
    have h2 : 0 < β - (α + β) / 2 := by linarith
    have := hc ((α + β) / 2)
    rw [zero_pow two_ne_zero]
    positivity
  obtain ⟨hz0, hz1⟩ : z ∈ Ioo (0 : ℝ) 1 := (hO (a := ((α + β) / 2, 0, z)) ⟨hmid a ha0, rfl⟩).2.2.2.2
  obtain ⟨hz0', hz1'⟩ : z' ∈ Ioo (0 : ℝ) 1 :=
    (hO' (a := ((α + β) / 2, 0, z')) ⟨hmid b hb0, rfl⟩).2.2.2.2
  obtain ⟨l, hl0, hl⟩ := exists_between (lt_min hz0 hz0')
  obtain ⟨m, hm, hm1⟩ := exists_between (max_lt hz1 hz1')
  obtain ⟨hl1, hl2⟩ := lt_min_iff.1 hl
  obtain ⟨hm2, hm3⟩ := max_lt_iff.1 hm
  obtain ⟨ψ₁, hψ₁, hψl, hψr⟩ := isIncrDiffeo_id.exists_glue (isIncrDiffeo_add_const (z' - z)) hl1
    (by linarith)
  obtain ⟨ψ, hψ, hψl', hψr'⟩ := hψ₁.exists_glue isIncrDiffeo_id hm2 (by
    rw [hψr z le_rfl]
    linarith)
  have hψz : ψ z = z' := by
    rw [hψl' z le_rfl, hψr z le_rfl]
    ring
  have hψ0 : ∀ w ≤ l, ψ w = w := fun w hw => (hψl' w (by linarith)).trans (hψl w hw)
  obtain ⟨μ, hμ, hμ0, hμ1, hμz, hμe⟩ : ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ (∀ w, 0 ≤ μ w) ∧
      (∀ w, μ w ≤ 1) ∧ μ z = 1 ∧ ∀ w, w ≤ l ∨ m ≤ w → μ w = 0 := by
    have h : 0 < min (z - l) (m - z) := lt_min (by linarith) (by linarith)
    let μ : ContDiffBump z := ⟨_, _, half_pos h, half_lt_self h⟩
    refine ⟨μ, μ.contDiff, fun _ => μ.nonneg, fun _ => μ.le_one,
      μ.one_of_mem_closedBall (mem_closedBall_self (half_pos h).le),
      fun w hw => μ.zero_of_le_dist ?_⟩
    rw [Real.dist_eq]
    rcases hw with hw | hw
    · exact (min_le_left _ _).trans (le_abs.2 (Or.inr (by linarith)))
    · exact (min_le_right _ _).trans (le_abs.2 (Or.inl (by linarith)))
  -- the motion
  let k : ℝ → ℝ → ℝ → ℝ := fun s x w => 1 + s * (μ w * (q x - 1))
  let g : ℝ → ℝ → ℝ := fun s w => w + s * (ψ w - w)
  let f : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun s p => (p.1, p.2.1 * k s p.1 p.2.2, g s p.2.2)
  have hg := fun s (hs : s ∈ Icc (0 : ℝ) 1) => hψ.lerp_id hs.1 hs.2
  have hk : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x w, 0 < k s x w := fun s hs x w => by
    have h1 : s * μ w ≤ 1 := mul_le_one₀ hs.2 (hμ0 w) (hμ1 w)
    have h2 : 0 ≤ s * μ w := mul_nonneg hs.1 (hμ0 w)
    have h3 := mul_nonneg h2 (hq0 x).le
    have e : k s x w = (1 - s * μ w) + s * μ w * q x := by ring
    rw [e]
    rcases h1.lt_or_eq with h1 | h1
    · linarith
    · rw [h1]
      linarith [hq0 x]
  have hf : ContDiff ℝ ∞ (uncurry f) := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2 := contDiff_snd.snd.snd
    exact contDiff_snd.fst.prodMk ((contDiff_snd.snd.fst.mul (contDiff_const.add (contDiff_fst.mul
      ((hμ.comp h1).mul ((hq.comp contDiff_snd.fst).sub contDiff_const))))).prodMk
        (h1.add (contDiff_fst.mul ((hψ.contDiff.comp h1).sub h1))))
  have hinv : ∀ s ∈ Icc (0 : ℝ) 1, ∃ Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ Φ ∧
      LeftInverse Φ (f s) := fun s hs => by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => invFun (g s) p.2.2 :=
      (hg s hs).invFun.contDiff.comp contDiff_snd.snd
    refine ⟨fun p => (p.1, p.2.1 / k s p.1 (invFun (g s) p.2.2), invFun (g s) p.2.2),
      contDiff_fst.prodMk ((contDiff_snd.fst.div (contDiff_const.add (contDiff_const.mul
        ((hμ.comp h1).mul ((hq.comp contDiff_fst).sub contDiff_const))))
          fun p => (hk s hs _ _).ne').prodMk h1), fun p => ?_⟩
    have e : invFun (g s) (g s p.2.2) = p.2.2 := (hg s hs).invFun_apply _
    simp only [f, e, mul_div_cancel_right₀ _ (hk s hs _ _).ne']
  have hfix : ∀ s w, w ∉ Icc (min l (1 - m)) (1 - min l (1 - m)) →
      (∀ x, k s x w = 1) ∧ g s w = w := by
    intro s w hw
    have h1 : w ≤ l ∨ m ≤ w := by
      by_contra h
      obtain ⟨h1, h2⟩ := not_or.1 h
      exact hw ⟨(min_le_left _ _).trans (not_le.1 h1).le,
        by linarith [min_le_right l (1 - m), not_le.1 h2]⟩
    have h2 : ψ w = w := h1.elim (hψ0 w) (hψr' w)
    simp [k, g, hμe w h1, h2]
  refine isIsotopic_of_motion (f := f) hf (fun p => by simp [f, k, g])
    (lt_min hl0 (sub_pos.2 hm1)) (fun s p hp => ?_) (fun s hs => ?_) (fun s hs p _ => ?_)
    (fun s hs => ?_) ?_ ?_ fun p hp => ?_
  · simp [f, hfix s _ hp]
  · obtain ⟨Φ, -, h⟩ := hinv s hs
    exact h.injective.injOn
  · obtain ⟨Φ, hΦ, h⟩ := hinv s hs
    exact h.bijective_fderiv ((hf.comp (contDiff_const.prodMk
      contDiff_id)).differentiable (by simp)) (hΦ.differentiable (by simp)) p
  · rintro p ⟨hp, h1, h2, h3, h4, h5, h6⟩
    have h7 := (hg s hs).strictMono h5
    have h8 := (hg s hs).strictMono h6
    simp only [hψ0 0 hl0.le, hψr' 1 hm1.le, sub_self, mul_zero, add_zero] at h7 h8
    have h9 : p.2.1 * k s p.1 p.2.2 ∈ Ioo (-1 : ℝ) 1 := by
      rcases hp with hp | hp
      · rw [hu] at hp
        rw [hp.2.1, zero_mul]
        exact ⟨by norm_num, by norm_num⟩
      · rw [hd, sUnion_singleton] at hp
        obtain ⟨hp, e⟩ := hp
        have h10 := hO' (a := (p.1, q p.1 * p.2.1, z')) ⟨by
          rw [mul_pow, ← hqa, mul_left_comm]
          exact mul_le_mul_of_nonneg_left hp (sq_nonneg _), rfl⟩
        have h11 := (convex_Ioo (-1 : ℝ) 1) ⟨h3, h4⟩ ⟨h10.2.2.1, h10.2.2.2.1⟩
          (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
        convert h11 using 1
        simp only [k, e, hμz, smul_eq_mul]
        ring
    exact ⟨h1, h2, h9.1, h9.2, h7, h8⟩
  · have e0 := hψ0 0 hl0.le
    have e1 := hψr' 1 hm1.le
    refine hu'.trans ((undotted_eq_image_of_forall hψ.strictMono hψ.surjective e0 e1
      fun w hw x y => ?_).trans (image_congr fun p hp => ?_))
    · have h := hψ.mem_Icc e0 e1 hw
      rw [hu]
      exact ⟨fun h' => ⟨h'.1, h'.2.1, hw⟩, fun h' => ⟨h'.1, h'.2.1, h⟩⟩
    · rw [hu] at hp
      simp [f, g, hp.2.1]
  · rw [hd', hd, image_singleton]
    congr 1
    ext ⟨x, y, w⟩
    have e : ∀ y, (q x * y) ^ 2 ≤ (x - α) * (β - x) * b x ↔ y ^ 2 ≤ (x - α) * (β - x) * a x := by
      intro y
      rw [mul_pow, ← hqa, mul_left_comm, mul_le_mul_iff_right₀ (pow_pos (hq0 x) 2)]
    constructor
    · rintro ⟨h, rfl⟩
      refine ⟨(x, y / q x, z), ⟨(e _).1 (by rwa [mul_div_cancel₀ _ (hq0 x).ne']), rfl⟩, ?_⟩
      simp [f, g, k, hμz, hψz, (hq0 x).ne']
    · rintro ⟨⟨x, y, w⟩, ⟨h, rfl⟩, e'⟩
      obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa [f, g, k, hμz, hψz] using e'
      exact ⟨by rw [mul_comm]; exact (e _).2 h, rfl⟩
  · refine ⟨k 1 p.1 p.2.2, hk 1 (right_mem_Icc.2 zero_le_one) _ _, ?_⟩
    have h1 : HasDerivAt (fun t : ℝ => (p.1, p.2.1 + t, p.2.2)) (0, 1, 0) 0 :=
      (hasDerivAt_const _ _).prodMk (((hasDerivAt_id _).const_add _).prodMk (hasDerivAt_const _ _))
    have h2 := (((hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      p).hasFDerivAt : HasFDerivAt (f 1) _ p).comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    have h3 : HasDerivAt (fun t : ℝ => (p.1, (p.2.1 + t) * k 1 p.1 p.2.2, g 1 p.2.2))
        (0, 1 * k 1 p.1 p.2.2, 0) 0 :=
      (hasDerivAt_const _ _).prodMk ((((hasDerivAt_id _).const_add _).mul_const _).prodMk
        (hasDerivAt_const _ _))
    have h4 := h2.unique h3
    rw [show ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) = -(0, 1, 0) by simp, map_neg, smul_neg]
    exact congrArg Neg.neg (h4.trans (by simp))

/-- The strands of a Kirby tangle do not meet the ends of an oval. -/
theorem notMem_undotted_of_isOval {Y : Finset ℝ} {K : CubeTangle X Y} (h : IsOval Δ α β z)
    (hΔ : Δ ∈ K.disks) : (α, 0, z) ∉ K.undotted ∧ (β, 0, z) ∉ K.undotted := by
  obtain ⟨hαβ, c, -, hc, e⟩ := h.exists_eq
  have hI : ∀ p ∈ Δ, p.1 ∈ Icc α β ∧ p.2.2 = z := fun p hp => by
    rw [e] at hp
    have h1 := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hp.1) (hc p.1)
    exact ⟨⟨by nlinarith, by nlinarith⟩, hp.2⟩
  have hmem : ∀ x, x = α ∨ x = β → (x, 0, z) ∈ Δ := by
    rintro x (rfl | rfl) <;> rw [e] <;> exact ⟨by simp, rfl⟩
  have key : ∀ (ε x : ℝ), ε ≠ 0 → (x, 0, z) ∈ Δ → (∀ p ∈ Δ, ε * x ≤ ε * p.1) →
      (x, 0, z) ∉ K.undotted := by
    intro ε x hε hx hmin hxu
    obtain ⟨i, hi⟩ := hΔ
    obtain ⟨w, hw, hwx⟩ := hi.superset hx
    obtain ⟨h1, -, h2, h3⟩ := K.toKirbyTangle.areSpanningDisks
    rw [undotted, ← image_fst_orientedCarrier] at hxu
    obtain ⟨⟨_, v⟩, hv, rfl⟩ := hxu
    have hw1 := (h3 i w hw v (by rwa [hwx])).1
    have hD := ((h1 i).differentiable (by simp) w).hasFDerivAt
    set D := fderiv ℝ (K.toKirbyTangle.disk i) w
    have hev : ∀ᶠ u in 𝓝 w, K.toKirbyTangle.disk i u ∈ Δ := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw1)] with u hu
      exact hi.subset (mem_image_of_mem _ (ball_subset_closedBall hu))
    -- the derivative has only one component
    have h4 : ∀ u, (D u).1 = 0 := fun u => by
      have h5 : IsLocalMin (fun u => ε * (K.toKirbyTangle.disk i u).1) w := by
        filter_upwards [hev] with u hu
        rw [hwx]
        exact hmin _ hu
      have h6 := DFunLike.congr_fun (h5.hasFDerivAt_eq_zero (hD.fst.const_mul ε)) u
      exact (mul_eq_zero.1 h6).resolve_left hε
    have h5 : ∀ u, (D u).2.2 = 0 := fun u => by
      have h6 : (fun u => (K.toKirbyTangle.disk i u).2.2) =ᶠ[𝓝 w] fun _ => z :=
        hev.mono fun u hu => (hI _ hu).2
      exact DFunLike.congr_fun (hD.snd.snd.unique
        ((hasFDerivAt_const z w).congr_of_eventuallyEq h6)) u
    have h6 : ∀ u, (D u).2.1 = 0 → u = 0 := fun u hu =>
      (injective_iff_map_eq_zero D).1 (h2 i w hw).1 u (Prod.ext (h4 u) (Prod.ext hu (h5 u)))
    have h7 := h6 ((D Complex.I).2.1 • 1 - (D 1).2.1 • Complex.I) (by
      rw [map_sub, map_smul, map_smul]
      simp [mul_comm])
    have h8 : (D 1).2.1 = 0 := by simpa using congrArg Complex.im h7
    exact one_ne_zero (h6 1 h8)
  exact ⟨key 1 α one_ne_zero (hmem α (Or.inl rfl)) fun p hp => by linarith [(hI p hp).1.1],
    key (-1) β (by norm_num) (hmem β (Or.inr rfl)) fun p hp => by linarith [(hI p hp).1.2]⟩

/-- An increasing function that carries one finite set to another one keeps the number of smaller
points. -/
theorem apply_eq_of_card_filter {f : ℝ → ℝ} (hf : StrictMono f) {A B : Finset ℝ}
    (h : A.image f = B) {u v : ℝ} (hu : u ∈ A) (hv : v ∈ B)
    (hc : {x ∈ A | x < u}.card = {x ∈ B | x < v}.card) : f u = v := by
  have key : ∀ {v w : ℝ}, v ∈ B → v < w → {x ∈ B | x < v}.card < {x ∈ B | x < w}.card :=
    fun {v w} hv hvw => Finset.card_lt_card ⟨Finset.monotone_filter_right _ fun x _ hx =>
      hx.trans hvw, fun h => (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨hv, hvw⟩))).2.false⟩
  have h1 : {x ∈ B | x < f u}.card = {x ∈ A | x < u}.card := by
    rw [← h, Finset.filter_image, Finset.card_image_of_injective _ hf.injective]
    simp only [hf.lt_iff_lt]
  have hfu : f u ∈ B := h ▸ Finset.mem_image_of_mem f hu
  exact le_antisymm (not_lt.1 fun h2 => (key hv h2).ne (hc.symm.trans h1.symm))
    (not_lt.1 fun h2 => (key hfu h2).ne (h1.trans hc))

/-- An increasing diffeomorphism of the interval carries some points and an interval between them to
other ones, if the numbers of points on both sides agree. -/
theorem exists_isIncrDiffeo_image_interval {X X' : Finset ℝ} {α β α' β' : ℝ}
    (hX : ∀ x ∈ X, x ∈ Ioo (0 : ℝ) 1) (hX' : ∀ x ∈ X', x ∈ Ioo (0 : ℝ) 1) (h : X.card = X'.card)
    (hα : α ∉ X ∧ β ∉ X) (hα' : α' ∉ X' ∧ β' ∉ X') (h0 : 0 < α ∧ α < β ∧ β < 1)
    (h0' : 0 < α' ∧ α' < β' ∧ β' < 1) (ha : {x ∈ X | x < α}.card = {x ∈ X' | x < α'}.card)
    (hb : {x ∈ X | β < x}.card = {x ∈ X' | β' < x}.card) : ∃ f : ℝ → ℝ, IsIncrDiffeo f ∧
      f 0 = 0 ∧ f 1 = 1 ∧ X.image f = X' ∧ f α = α' ∧ f β = β' := by
  have key : ∀ {X : Finset ℝ} {α β : ℝ}, (∀ x ∈ X, x ∈ Ioo (0 : ℝ) 1) → α ∉ X ∧ β ∉ X →
      0 < α ∧ α < β ∧ β < 1 → (∀ x ∈ insert α (insert β X), x ∈ Ioo (0 : ℝ) 1) ∧
        α ∉ insert β X ∧ (insert α (insert β X)).card = X.card + 2 ∧
        {x ∈ insert α (insert β X) | x < α}.card = {x ∈ X | x < α}.card ∧
        {x ∈ insert α (insert β X) | x < β}.card + {x ∈ X | β < x}.card = X.card + 1 := by
    intro X α β hX hα h0
    have h1 : α ∉ insert β X := by simp [hα.1, h0.2.1.ne]
    have h2 : (insert α (insert β X)).card = X.card + 2 := by
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hα.2]
    refine ⟨?_, h1, h2, ?_, ?_⟩
    · simp only [Finset.mem_insert, forall_eq_or_imp]
      exact ⟨⟨h0.1, h0.2.1.trans h0.2.2⟩, ⟨h0.1.trans h0.2.1, h0.2.2⟩, hX⟩
    · rw [Finset.filter_insert, Finset.filter_insert, if_neg (lt_irrefl _), if_neg h0.2.1.not_gt]
    · rw [Finset.filter_insert, Finset.filter_insert, if_pos h0.2.1, if_neg (lt_irrefl _),
        Finset.card_insert_of_notMem fun h => hα.1 (Finset.mem_filter.1 h).1, add_right_comm,
        ← Finset.card_filter_add_card_filter_not (s := X) (· < β)]
      congr 3
      refine Finset.filter_congr fun x hx => ?_
      exact ⟨fun h => h.not_gt, fun h => lt_of_le_of_ne (not_lt.1 h) fun e => hα.2 (e ▸ hx)⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := key hX hα h0
  obtain ⟨h1', h2', h3', h4', h5'⟩ := key hX' hα' h0'
  obtain ⟨f, hf, hf0, hf1, hfX⟩ := exists_isIncrDiffeo_image h1 h1' (by rw [h3, h3', h])
  have eα : f α = α' := apply_eq_of_card_filter hf.strictMono hfX (by simp) (by simp)
    (by rw [h4, h4', ha])
  have eβ : f β = β' := apply_eq_of_card_filter hf.strictMono hfX (by simp) (by simp)
    (by omega)
  refine ⟨f, hf, hf0, hf1, ?_, eα, eβ⟩
  rw [Finset.image_insert, Finset.image_insert, eα, eβ] at hfX
  have hi := hf.strictMono.injective
  have e := congrArg (fun s => (s.erase α').erase β') hfX
  rwa [Finset.erase_insert h2', Finset.erase_insert hα'.2, Finset.erase_insert, Finset.erase_insert]
    at e
  · rw [← eβ, hi.mem_finset_image]
    exact hα.2
  · rw [← eβ, ← Finset.image_insert, ← eα, hi.mem_finset_image]
    exact h2

/-- The interval of an oval through which vertical strands pass. -/
theorem IsOval.interval {K : CubeTangle X X} (h : IsOval Δ α β z)
    (hu : K.undotted = {p | p.1 ∈ X ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1}) (hΔ : Δ ∈ K.disks) :
    (0 < α ∧ α < β ∧ β < 1) ∧ α ∉ X ∧ β ∉ X := by
  obtain ⟨hα, hβ⟩ := notMem_undotted_of_isOval h hΔ
  obtain ⟨hαβ, c, -, -, e⟩ := h.exists_eq
  have h1 := subset_openBox_of_mem_disks hΔ (e ▸ ⟨by simp, rfl⟩ : (α, 0, z) ∈ Δ)
  have h2 := subset_openBox_of_mem_disks hΔ (e ▸ ⟨by simp, rfl⟩ : (β, 0, z) ∈ Δ)
  have hz := Ioo_subset_Icc_self h1.2.2.2.2
  rw [hu] at hα hβ
  exact ⟨⟨h1.1, hαβ, h2.2.1⟩, fun h => hα ⟨h, rfl, hz⟩, fun h => hβ ⟨h, rfl, hz⟩⟩

/-- **Vertical strands with an oval** depend, up to isotopy, only on the numbers of strands on the
left of the oval, through it and on its right. -/
theorem isIsotopic_of_strands_isOval {m n : ℕ} {K : CubeTangle X X} {K' : CubeTangle X' X'}
    (hu : K.undotted = {p | p.1 ∈ X ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1})
    (hu' : K'.undotted = {p | p.1 ∈ X' ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1})
    (hd : K.disks = {Δ}) (hd' : K'.disks = {Δ'}) (hΔ : IsOval Δ α β z) (hΔ' : IsOval Δ' α' β' z')
    (ha : {x ∈ X | x < α}.card = {x ∈ X' | x < α'}.card)
    (hb : {x ∈ X | β < x}.card = {x ∈ X' | β' < x}.card) {S S' : CubeTangle X X'}
    (hS : S.IsPlain (𝟙 (bundle m))) (hS' : S'.IsPlain (𝟙 (bundle n))) {L L' : CubeTangle X X'}
    (hL : S.IsStack K' L) (hL' : K.IsStack S' L') : L.IsIsotopic L' := by
  obtain ⟨h1, h2⟩ := hΔ.interval hu (hd ▸ mem_singleton Δ)
  obtain ⟨h1', h2'⟩ := hΔ'.interval hu' (hd' ▸ mem_singleton Δ')
  obtain ⟨f, hf, hf0, hf1, hX, rfl, rfl⟩ := exists_isIncrDiffeo_image_interval
    (fun x hx => K.fst_mem_Ioo ((K.mem_source_iff x).1 hx))
    (fun x hx => K'.fst_mem_Ioo ((K'.mem_source_iff x).1 hx))
    (hS.card_eq.1.trans hS.card_eq.2.symm) h2 h2' h1 h1' ha hb
  obtain ⟨K₁, hu₁, hd₁⟩ := K.exists_xShear (χ := fun p => f p.1)
    ⟨hf.contDiff.comp contDiff_fst, fun _ => hf, fun _ => hf0, fun _ => hf1⟩ one_pos
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hX hX
  have hΔ₁ : IsOval (xShearMap (fun p => f p.1) '' Δ) (f α) (f β) z := hΔ.image hf
  have hu₁' : K₁.undotted = K'.undotted := by
    rw [hu₁, hu, hu', ← hX]
    ext ⟨x, y, w⟩
    simp only [mem_ofPred_eq, Finset.mem_image]
    constructor
    · rintro ⟨⟨u, v, t⟩, ⟨hp, hp', hp''⟩, e⟩
      obtain ⟨rfl, rfl, rfl⟩ : f u = x ∧ v = y ∧ t = w := by simpa [xShearMap] using e
      exact ⟨⟨_, hp, rfl⟩, hp', hp''⟩
    · rintro ⟨⟨x, hx, rfl⟩, rfl, hw⟩
      exact ⟨(x, 0, w), ⟨hx, rfl, hw⟩, rfl⟩
  obtain ⟨N, hN⟩ := exists_isStack S K₁
  exact (hL.isIsotopic_of_upper hN (isIsotopic_of_isOval hu' hu₁' hd' (by rw [hd₁, hd,
    image_singleton]) hΔ' hΔ₁)).trans (isIsotopic_of_respacing hf.isPiecewiseDiffeo hf0 hf1
      (by simp) hu₁ hd₁ hS hS' hN hL')

end Kirby.CubeTangle

end

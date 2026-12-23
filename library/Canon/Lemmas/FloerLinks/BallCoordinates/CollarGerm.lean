/-
Straightening a collar of a round sphere.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereGerm
import Canon.Lemmas.FloerLinks.BallCoordinates.Straighten
import Canon.Lemmas.Manifold.SphereCone

/-!
# Straightening a collar of the unit sphere

A collar of the unit sphere of `ℝ⁴` on either side, read as a map of `S³ × [0, ε)`, extends to a
germ along the sphere, so a diffeomorphism of `ℝ⁴` that keeps the norm turns its curves into radii
near the sphere.

## Main results

* `FloerLinks.Ball.inner_fderiv_self_pos_of_side`: a map that keeps the sphere and one of its
  sides has positive radial derivative.
* `FloerLinks.Ball.exists_straightening_of_collar`: the diffeomorphism.
-/

open Set Function Metric Module Filter Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A map with bijective derivative that keeps the sphere and one of its sides has positive radial
derivative there. -/
theorem inner_fderiv_self_pos_of_side {g : E₄ → E₄} {x : E₄} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hx : ‖x‖ = 1) (hg : DifferentiableAt ℝ g x) (hd : Bijective (fderiv ℝ g x))
    (hs : ∀ y ∈ sphere (0 : E₄) 1, ‖g y‖ = 1)
    (hside : ∀ᶠ y in 𝓝 x, 0 ≤ σ * (‖y‖ - 1) → 0 ≤ σ * (‖g y‖ - 1)) :
    0 < ⟪g x, fderiv ℝ g x x⟫ := by
  have hgx : ‖g x‖ = 1 := hs x (mem_sphere_zero_iff_norm.2 hx)
  set h : ℝ → ℝ := fun s => σ * (‖g (s • x)‖ ^ 2 - 1) with hh
  have hder : HasDerivAt h (σ * (2 * ⟪g x, fderiv ℝ g x x⟫)) 1 := by
    have := hasDerivAt_norm_sq_radius (K := g) (u := x) (r := 1) (by rwa [one_smul])
    rw [one_smul] at this
    exact (this.sub_const 1).const_mul σ
  have hmin : IsLocalMinOn h {s | 0 ≤ σ * (s - 1)} 1 := by
    have ht : Tendsto (fun s : ℝ => s • x) (𝓝 1) (𝓝 x) := by
      have hc : Continuous fun s : ℝ => s • x := continuous_id'.smul continuous_const
      simpa using hc.tendsto 1
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ht.eventually hside), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))] with s hs1 hs2 hs3
    simp only [hh, one_smul, hgx, one_pow, sub_self, mul_zero]
    have h4 : 0 ≤ σ * (‖g (s • x)‖ - 1) := hs1 (by
      rwa [norm_smul, hx, mul_one, Real.norm_of_nonneg (le_of_lt hs3)])
    nlinarith [norm_nonneg (g (s • x))]
  have hge := hmin.hasFDerivWithinAt_nonneg hder.hasFDerivAt.hasFDerivWithinAt (y := σ)
    (mem_posTangentConeAt_of_segment_subset ((convex_halfSpace_ge (f := fun s : ℝ => σ * s)
      ⟨mul_add σ, fun c x => by simp only [smul_eq_mul]; ring⟩ σ).segment_subset
        (show σ ≤ σ * 1 by simp) (show σ ≤ σ * (1 + σ) by rcases hσ with rfl | rfl <;> norm_num)
        |>.trans fun s (hs : σ ≤ σ * s) => show 0 ≤ σ * (s - 1) by linarith))
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hge
  refine lt_of_le_of_ne (by rcases hσ with rfl | rfl <;> linarith) fun h0 => ?_
  obtain ⟨v, hv⟩ := hd.2 (g x)
  have ht : ⟪x, v - ⟪x, v⟫ • x⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx]
    ring
  have hz : ⟪g x, fderiv ℝ g x v⟫ = 0 := by
    rw [show v = (v - ⟪x, v⟫ • x) + ⟪x, v⟫ • x by simp, map_add, map_smul, inner_add_right,
      LinkedBall.inner_fderiv_tangent hx hg hs ht, inner_smul_right, ← h0, mul_zero, add_zero]
  rw [hv, real_inner_self_eq_norm_sq, hgx] at hz
  norm_num at hz

/-- A map smooth up to the unit sphere on one side agrees near it on that side with a smooth map of
the space. -/
theorem exists_contDiff_eventually_eq_side {σ ε : ℝ} (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε)
    {f : E₄ → E₄} (hf : ContDiffOn ℝ ∞ f {y | 0 ≤ σ * (‖y‖ - 1) ∧ |‖y‖ - 1| < ε}) :
    ∃ K : E₄ → E₄, ContDiff ℝ ∞ K ∧
      ∀ᶠ y in 𝓝ˢ (sphere (0 : E₄) 1), 0 ≤ σ * (‖y‖ - 1) → K y = f y := by
  rcases hσ with rfl | rfl
  · obtain ⟨g, hg, hgf⟩ := LinkedBall.exists_contDiff_eventually_eq_outer
      (lt_add_of_pos_right 1 hε) (hf.mono fun y hy =>
        ⟨by linarith [hy.1], abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩)
    set χ : E₄ → ℝ := fun y => Real.smoothTransition (2 * ‖y‖ ^ 2 - 1 / 2)
    have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
      (((contDiff_norm_sq ℝ).const_smul (2 : ℝ)).sub contDiff_const)
    refine ⟨fun y => χ y • g y, contDiff_iff_contDiffAt.2 fun x => ?_, ?_⟩
    · by_cases hx : x = 0
      · refine (contDiffAt_const (c := (0 : E₄))).congr_of_eventuallyEq ?_
        filter_upwards [ball_mem_nhds x (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
        rw [hx, mem_ball_zero_iff] at hy
        have : χ y = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg y])
        rw [this, zero_smul]
      · exact hχ.contDiffAt.smul (hg.contDiffAt (isOpen_compl_singleton.mem_nhds hx))
    · filter_upwards [hgf] with y hy hy1
      have : χ y = 1 := Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg y])
      show χ y • g y = f y
      rw [this, one_smul, hy (by linarith)]
  · obtain ⟨g, hg, hgf⟩ := LinkedBall.exists_contDiff_eventually_eq_inner
      (sub_lt_self (1 : ℝ) hε) (hf.mono fun y hy =>
        ⟨by linarith [hy.2], abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩)
    exact ⟨g, hg, hgf.mono fun y hy hy1 => hy (by linarith)⟩

/-- **Straightening a collar of the unit sphere.**  A collar `F` on the side `σ` becomes, near the
sphere, the radial one under a diffeomorphism of the space that keeps the norm, fixes the sphere
and is the identity away from it. -/
theorem exists_straightening_of_collar {σ ε : ℝ} (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε)
    {F : S₃ × ℝ → E₄}
    (hF : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ F (univ ×ˢ Ico 0 ε))
    (hd : ∀ p, Surjective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) F (univ ×ˢ Ico 0 ε) (p, 0)))
    (hinj : Injective fun p => F (p, 0)) (h0 : ∀ p, ‖F (p, 0)‖ = 1)
    (hside : ∀ q ∈ (univ ×ˢ Ico 0 ε : Set (S₃ × ℝ)), 0 ≤ σ * (‖F q‖ - 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : E₄ ≃ₘ⟮𝓡 4, 𝓡 4⟯ E₄) (η : ℝ), 0 < η ∧ (∀ x, ‖L x‖ = ‖x‖) ∧
      (∀ x, δ ≤ |‖x‖ - 1| → L x = x) ∧ (∀ x, ‖x‖ = 1 → L x = x) ∧
      ∀ x, 0 ≤ σ * (‖x‖ - 1) → |‖x‖ - 1| < η →
        ∃ p, ∃ s ∈ Ico 0 ε, F (p, s) = x ∧ L x = ‖x‖ • F (p, 0) := by
  have : Fact (finrank ℝ E₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  let v : S₃ := ⟨EuclideanSpace.single 0 1, by simp⟩
  set f : E₄ → E₄ := fun y => F (SphereCone.radial v y, σ * (‖y‖ - 1)) with hfdef
  set ε' := min ε (1 / 2)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hsrc : ∀ y : E₄, 0 ≤ σ * (‖y‖ - 1) → |‖y‖ - 1| < ε' →
      y ≠ 0 ∧ σ * (‖y‖ - 1) ∈ Ico 0 ε := fun y h1 h2 => by
    refine ⟨fun h => ?_, h1, ?_⟩
    · rw [h, norm_zero, zero_sub, abs_neg, abs_one] at h2
      linarith [min_le_right ε (1 / 2)]
    · exact (le_abs_self _).trans_lt (by
        rw [abs_mul, hσa, one_mul]; exact h2.trans_le (min_le_left _ _))
  have hf : ContDiffOn ℝ ∞ f {y | 0 ≤ σ * (‖y‖ - 1) ∧ |‖y‖ - 1| < ε'} :=
    contMDiffOn_iff_contDiffOn.1 (hF.comp
      (((SphereCone.contMDiffOn_radial v).mono fun y hy => (hsrc y hy.1 hy.2).1).prodMk
        (contMDiffOn_iff_contDiffOn.2 fun y hy => ((((contDiffAt_norm ℝ (hsrc y hy.1 hy.2).1).sub
          contDiffAt_const).const_smul σ).contDiffWithinAt)))
      fun y hy => ⟨mem_univ _, (hsrc y hy.1 hy.2).2⟩)
  obtain ⟨K, hK, hev⟩ := exists_contDiff_eventually_eq_side hσ hε' hf
  obtain ⟨U, hU, hSU, hUK⟩ := eventually_nhdsSet_iff_exists.1 hev
  obtain ⟨η₁, hη₁, -, hη₁U⟩ := exists_shell_subset one_pos hU hSU
  set τ := min η₁ ε'
  have hτ : 0 < τ := lt_min hη₁ hε'
  have hKF : ∀ y : E₄, 0 ≤ σ * (‖y‖ - 1) → |‖y‖ - 1| < τ →
      K y = F (SphereCone.radial v y, σ * (‖y‖ - 1)) := fun y h1 h2 =>
    hUK y (hη₁U y (h2.le.trans (min_le_left _ _))) h1
  have hKS : ∀ p : S₃, K p = F (p, 0) := fun p => by
    have hn := norm_eq_of_mem_sphere p
    rw [hKF p (by simp [hn]) (by simpa [hn] using hτ), SphereCone.radial_coe, hn, sub_self,
      mul_zero]
  have hKn : ∀ y ∈ sphere (0 : E₄) 1, ‖K y‖ = 1 := fun y hy => by
    rw [show K y = F (⟨y, hy⟩, 0) from hKS ⟨y, hy⟩]
    exact h0 _
  -- the derivative on the sphere
  have hbij : ∀ x ∈ sphere (0 : E₄) 1, Bijective (fderiv ℝ K x) := fun x hx => by
    set D : Set (S₃ × ℝ) := univ ×ˢ Ico 0 ε
    set D' : Set (S₃ × ℝ) := univ ×ˢ Ico 0 τ
    set p : S₃ := ⟨x, hx⟩
    let pol : S₃ × ℝ → E₄ := fun q => (1 + σ * q.2) • (q.1 : E₄)
    have hD : D' ⊆ D := prod_mono le_rfl
      (Ico_subset_Ico_right ((min_le_right _ _).trans (min_le_left _ _)))
    have hq : (p, (0 : ℝ)) ∈ D' := ⟨mem_univ _, le_rfl, hτ⟩
    have hu : UniqueMDiffWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) D' (p, (0 : ℝ)) :=
      (uniqueMDiffOn_univ.prod (uniqueDiffOn_Ico (0 : ℝ) τ).uniqueMDiffOn) _ hq
    have hpol : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ pol :=
      (contMDiff_const.add (contMDiff_const.mul contMDiff_snd)).smul
        (contMDiff_coe_sphere.comp contMDiff_fst)
    have heq : EqOn (K ∘ pol) F D' := by
      rintro ⟨q, s⟩ ⟨-, hs⟩
      have hr : 0 < 1 + σ * s := by
        have h2 : s < 1 / 2 := hs.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        rcases hσ with rfl | rfl <;> linarith [hs.1]
      have hn : ‖pol (q, s)‖ = 1 + σ * s := by
        rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le]
      have hσs : σ * (‖pol (q, s)‖ - 1) = s := by rw [hn, add_sub_cancel_left, ← mul_assoc, hσσ,
        one_mul]
      show K (pol (q, s)) = F (q, s)
      rw [hKF _ (hσs.ge.trans' hs.1) (by
        rw [hn, add_sub_cancel_left, abs_mul, hσa, one_mul, abs_of_nonneg hs.1]
        exact hs.2), hσs, show SphereCone.radial v (pol (q, s)) = q from
          SphereCone.radial_smul v hr q]
    have hx' : pol (p, 0) = x := by simp [pol, p]
    have h := mfderiv_comp_mfderivWithin (I' := 𝓡 4) (I'' := 𝓡 4) (g := K) (p, (0 : ℝ))
      ((hK.contMDiff _).mdifferentiableAt (by simp))
      ((hpol _).mdifferentiableAt (by simp)).mdifferentiableWithinAt hu
    rw [mfderivWithin_congr heq (heq hq), mfderivWithin_subset hD hu
      ((hF _ (hD hq)).mdifferentiableWithinAt (by simp)), mfderiv_eq_fderiv] at h
    have hsurj : Surjective (fderiv ℝ K x) := fun w => by
      obtain ⟨u, hu'⟩ := hd p w
      refine ⟨mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) pol D' (p, 0) u, ?_⟩
      rw [← hx']
      exact (DFunLike.congr_fun h u).symm.trans hu'
    exact ⟨(LinearMap.injective_iff_surjective (f := (fderiv ℝ K x).toLinearMap)).2 hsurj, hsurj⟩
  have hrad : ∀ x ∈ sphere (0 : E₄) 1, 0 < ⟪K x, fderiv ℝ K x x⟫ := fun x hx => by
    have hxn := mem_sphere_zero_iff_norm.1 hx
    refine inner_fderiv_self_pos_of_side hσ hxn (hK.differentiable (by simp) x) (hbij x hx) hKn ?_
    have hnear : ∀ᶠ y in 𝓝 x, |‖y‖ - 1| < τ :=
      (continuous_norm.sub continuous_const).abs.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by simpa [hxn] using hτ))
    filter_upwards [hnear] with y hy hy1
    rw [hKF y hy1 hy]
    exact hside _ ⟨mem_univ _, (hsrc y hy1 (hy.trans_le (min_le_right _ _))).2⟩
  obtain ⟨L, η, hη, hLn, hL0, hL1, hL⟩ := exists_straightening one_pos hK
    (fun y hy => mem_sphere_zero_iff_norm.2 (hKn y hy))
    (fun y hy z hz e => congrArg Subtype.val
      (hinj (show F (⟨y, hy⟩, 0) = F (⟨z, hz⟩, 0) by rw [← hKS, ← hKS]; exact e)))
    hbij hrad (lt_min hδ hτ)
  refine ⟨L, η, hη, hLn, fun x hx => hL0 x ((min_le_left _ _).trans hx), hL1, fun x hx1 hx2 => ?_⟩
  obtain ⟨y, hy, hy0, hyδ, hiff, heq, hLx⟩ := hL x hx2
  have hyτ : |‖y‖ - 1| < τ := hyδ.trans_le (min_le_right _ _)
  have hy1 : 0 ≤ σ * (‖y‖ - 1) := by
    rcases hσ with rfl | rfl
    · linarith [hiff.1 (by linarith)]
    · rcases (show ‖x‖ ≤ 1 by linarith).lt_or_eq with h | h
      · have : ¬ 1 ≤ ‖y‖ := fun h' => h.not_ge (hiff.2 h')
        linarith
      · rw [heq.1 h]; simp
  refine ⟨SphereCone.radial v y, _, (hsrc y hy1 (hyτ.trans_le (min_le_right _ _))).2,
    (hKF y hy1 hyτ).symm.trans hy, ?_⟩
  rw [hLx, div_one, ← hKS, SphereCone.coe_radial v hy0, one_div]

end FloerLinks.Ball

end

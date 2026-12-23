/-
Labels of the generators of a frame with an angle.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Labels

/-!
# Frames with an angle

The surface of a tube with tunnels in a page of an open book has an angle, which is `1` on one lower
circle, runs once along the meridian and avoids `-1` on the other cores.  After a deformation that
fixes this circle it gives the map to the circle of the frame.  So the label of a generator counts
its points in the lower half of the circle, and the generator with all of its points off the
meridian there is the only one with its label.

## Main definitions

* `FurtherProofs.ContactClass.IsFrameAngle F i₀ A`: the angle `A` of a frame `F`.
* `FurtherProofs.ContactClass.IsLeastTuple F A c`: the least generator.

## Main results

* `FurtherProofs.ContactClass.IsFrameAngle.exists_forall_label_eq`: the labels.
* `FurtherProofs.ContactClass.IsFrameAngle.eq_of_label_eq`: the least generator.
-/

open scoped Manifold ContDiff Real
open Set Function HeegaardFloer FloerAnalysis
open FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.ContactClass

/-- A point of the circle other than `-1` is off the slit. -/
theorem mem_slitPlane_of_ne {u : Circle} (hu : u ≠ -1) : (u : ℂ) ∈ Complex.slitPlane := by
  by_contra hn
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hn
  refine hu (Circle.ext (Complex.ext ?_ ?_))
  · have h := Circle.normSq_coe u
    rw [Complex.normSq_apply, hn.2] at h
    simp only [Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re]
    nlinarith [hn.1]
  · simp [hn.2]

/-- The angle in `[0, 2 π)` is continuous off the point `1`. -/
theorem continuousOn_coreLevel : ContinuousOn (coreLevel (2 * π)) ({1}ᶜ : Set Circle) := by
  have hslit : ∀ u : Circle, u ≠ 1 → ((-u : Circle) : ℂ) ∈ Complex.slitPlane := fun u hu =>
    mem_slitPlane_of_ne fun h => hu (neg_injective h)
  have h : ContinuousOn (fun u : Circle => Complex.arg ((-u : Circle) : ℂ) + π) {1}ᶜ := fun u hu =>
    (((Complex.continuousAt_arg (hslit u hu)).comp (f := fun u : Circle => ((-u : Circle) : ℂ))
      (by fun_prop)).add continuousAt_const).continuousWithinAt
  refine h.congr fun u hu => ?_
  have h1 : Circle.exp (Complex.arg ((-u : Circle) : ℂ) + π) = u := by
    rw [Circle.exp_add, Circle.exp_arg, show Circle.exp π = -1 from Circle.ext (by simp), mul_neg,
      mul_one, neg_neg]
  have h2 := Complex.neg_pi_lt_arg ((-u : Circle) : ℂ)
  have h3 : Complex.arg ((-u : Circle) : ℂ) < π := lt_of_le_of_ne (Complex.arg_le_pi _)
    (Complex.slitPlane_arg_ne_pi (hslit u hu))
  conv_lhs => rw [← h1]
  exact coreLevel_exp ⟨by linarith, by linarith⟩

/-- **Lifts after a deformation.**  Let a map to the circle have the argument `g` off a set `C` that
the deformation fixes.  Then a lift along a curve after the deformation differs from the argument as
a lift before it does. -/
theorem exists_lift_sub_eq {S : Type*} [TopologicalSpace S] {f : S → Circle} (hf : Continuous f)
    {C : Set S} {g : S → ℝ} (hg : ContinuousOn g Cᶜ) (hfg : ∀ p, Circle.exp (g p) = f p)
    {Ψ : ℝ × S → S} (hΨ : Continuous Ψ) (hΨ0 : ∀ p, Ψ (0, p) = p)
    (hΨC : ∀ t, ∀ p ∈ C, Ψ (t, p) = p) (hΨC' : ∀ t, ∀ p ∉ C, Ψ (t, p) ∉ C) {γ : ℝ → S}
    (hγ : Continuous γ) {L : ℝ → ℝ} (hL : Continuous L)
    (hLf : ∀ s, Circle.exp (L s) = f (Ψ (1, γ s))) :
    ∃ L₀ : ℝ → ℝ, Continuous L₀ ∧ (∀ s, Circle.exp (L₀ s) = f (γ s)) ∧
      ∀ s, L s - g (Ψ (1, γ s)) = L₀ s - g (γ s) := by
  have hG : Continuous fun p : ℝ × ℝ => f (Ψ (p.2, γ p.1)) :=
    hf.comp (hΨ.comp (continuous_snd.prodMk (hγ.comp continuous_fst)))
  obtain ⟨M, ⟨hM0, hM⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨_, hG⟩ ((0, 1) : ℝ × ℝ) (L 0) (hLf 0)
  have hMG : ∀ p : ℝ × ℝ, Circle.exp (M p) = f (Ψ (p.2, γ p.1)) := congrFun hM
  have h1 : ∀ s, M (s, 1) = L s := fun s => by
    have := sub_eq_sub_of_exp_eq isPreconnected_univ (P := fun u => M (u, 1)) (Q := L)
      (M.continuous.comp (by fun_prop)).continuousOn hL.continuousOn
      (fun u _ => (hMG (u, 1)).trans (hLf u).symm) (mem_univ 0) (mem_univ s)
    linarith
  refine ⟨fun s => M (s, 0), M.continuous.comp (by fun_prop), fun s => by rw [hMG, hΨ0],
    fun s => ?_⟩
  have hc : Continuous fun t : ℝ => M (s, t) := M.continuous.comp (by fun_prop)
  by_cases hs : γ s ∈ C
  · have := sub_eq_sub_of_exp_eq isPreconnected_univ (P := fun t => M (s, t))
      (Q := fun _ => M (s, 0)) hc.continuousOn continuousOn_const
      (fun t _ => by rw [hMG, hMG, hΨC _ _ hs, hΨC _ _ hs]) (mem_univ 0) (mem_univ 1)
    rw [hΨC _ _ hs, ← h1]
    linarith
  · have := sub_eq_sub_of_exp_eq isPreconnected_univ (P := fun t => M (s, t))
      (Q := fun t => g (Ψ (t, γ s))) hc.continuousOn
      (hg.comp (hΨ.comp (by fun_prop)).continuousOn fun t _ => hΨC' t _ hs)
      (fun t _ => by rw [hMG, hfg]) (mem_univ 0) (mem_univ 1)
    simp only [hΨ0] at this
    rw [← h1]
    linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The map `A` to the circle is an *angle* of the frame `F`: it is `1` on the lower circle `i₀`,
the angle of the meridian on its core, and not `-1` on the other cores.  The meridian meets no lower
circle from the longitude up to `i₀`, and the longitude does not meet `i₀`.  After a deformation
that fixes the points of angle `1` the angle is the map of the frame up to a map `r` of the circle
of degree one. -/
structure IsFrameAngle (F : WindingFrame S d) (i₀ : Fin d) (A : C(S, Circle)) : Prop where
  /-- The lower circle at the angle `1`. -/
  eq_one_iff : ∀ p, A p = 1 ↔ p ∈ range (F.lower i₀)
  /-- The angle on the other cores. -/
  core_ne : ∀ j, j ≠ F.μ → ∀ u, A (F.core j u) ≠ -1
  /-- The angle on the meridian. -/
  core_self : ∀ u, A (F.core F.μ u) = u
  /-- The angle of the longitude. -/
  s₀_mem : F.s₀ ∈ Ioo 0 (2 * π)
  /-- The free part of the meridian. -/
  notMem_level : ∀ i, ∀ s ∈ Ioo (F.s₀ - 2 * π) 0, s ∉ F.level F.μ i
  /-- The longitude misses the lower circle. -/
  long_notMem : ∀ u, F.long u ∉ range (F.lower i₀)
  /-- The deformation to the map of the frame. -/
  exists_deformation : ∃ (Ψ : ℝ × S → S) (r : ℝ → ℝ), Continuous Ψ ∧ (∀ p, Ψ (0, p) = p) ∧
    (∀ t p, A p = 1 → Ψ (t, p) = p) ∧ (∀ t p, A p ≠ 1 → A (Ψ (t, p)) ≠ 1) ∧ Continuous r ∧
    (∀ s, r (s + 2 * π) = r s + 2 * π) ∧
    ∀ p s, A (Ψ (1, p)) = Circle.exp s → F.map p = Circle.exp (r s)

/-- The generator `c` of the cores is the *least* one for the angle `A`: its points off the meridian
are in the lower half of the circle, and no other points of the lower circles and these cores
are. -/
structure IsLeastTuple (F : WindingFrame S d) (A : C(S, Circle)) (c : Fin d → Circle) : Prop where
  /-- It is a generator. -/
  isCrossingTuple : IsCrossingTuple (range ∘ F.lower) F.core c
  /-- Its points are in the lower half of the circle. -/
  im_neg : ∀ j, j ≠ F.μ → (A (F.core j (c j)) : ℂ).im < 0
  /-- No others are. -/
  eq_of_im_neg : ∀ j, j ≠ F.μ → ∀ i u, F.core j u ∈ range (F.lower i) →
    (A (F.core j u) : ℂ).im < 0 → u = c j

variable {F : WindingFrame S d} {i₀ : Fin d} {A : C(S, Circle)} {Hb : Fin d → ℝ → ℝ}
  {M : Fin d → ℝ × ℝ → ℝ} {n : ℕ} {Hw : Fin d → ℝ → ℝ}

/-- **The sheets of the lifts along the cores.**  Off the lower circle of angle `1` the map of the
frame has an argument, constant on the lower circles.  A lift along a core differs from it by one
number of turns, less one where the angle of a core other than the meridian's is in the lower half
of the circle. -/
theorem IsFrameAngle.exists_sheets (h : IsFrameAngle F i₀ A) (hM : F.IsBandLifts Hb M) :
    ∃ (g : S → ℝ) (b k : Fin d → ℤ), ContinuousOn g (range (F.lower i₀))ᶜ ∧
      (∀ p, Circle.exp (g p) = F.map p) ∧ (∀ i u, g (F.lower i u) = b i * (2 * π)) ∧
      (∀ j, j ≠ F.μ → ∀ s, M j (s, 0) = g (F.band j (s, 0)) +
        (k j - if (A (F.band j (s, 0)) : ℂ).im < 0 then 1 else 0 : ℤ) * (2 * π)) ∧
      ∀ s ∈ Ico 0 (2 * π), M F.μ (s, 0) = g (F.band F.μ (s, 0)) + k F.μ * (2 * π) := by
  have hπ := Real.pi_pos
  obtain ⟨Ψ, r, hΨ, hΨ0, hΨC, hΨC', hr, hr2, hmap⟩ := h.exists_deformation
  set C := range (F.lower i₀) with hC
  have hΨC₁ : ∀ t, ∀ p ∈ C, Ψ (t, p) = p := fun t p hp => hΨC t p ((h.eq_one_iff p).2 hp)
  have hΨC₂ : ∀ t, ∀ p ∉ C, Ψ (t, p) ∉ C := fun t p hp hp' =>
    hΨC' t p (mt (h.eq_one_iff p).1 hp) ((h.eq_one_iff _).2 hp')
  -- the map before the deformation
  let R : Circle → Circle := fun z => Circle.exp (r (coreLevel (2 * π) z))
  have hRe : ∀ s, R (Circle.exp s) = Circle.exp (r s) := fun s => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (exp_coreLevel (2 * π) (Circle.exp s))
    have h1 := IsCircleLift.add_int_mul (H := r) (n := 1) (fun s => by rw [hr2]; simp) s m
    exact Circle.exp_eq_exp.2 ⟨m, by rw [hm, h1, mul_one]⟩
  have hR : Continuous R :=
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.2
      ((Circle.exp.continuous.comp hr).congr fun s => (hRe s).symm)
  let g₀ : S → ℝ := fun p => r (coreLevel (2 * π) (A p))
  have hg₀ : ContinuousOn g₀ Cᶜ := hr.comp_continuousOn
    (continuousOn_coreLevel.comp A.continuous.continuousOn fun p hp h' =>
      hp ((h.eq_one_iff p).1 h'))
  set g : S → ℝ := fun p => g₀ (Ψ (1, p)) with hgd
  have hg : ContinuousOn g Cᶜ :=
    hg₀.comp (hΨ.comp (by fun_prop)).continuousOn fun p hp => hΨC₂ 1 p hp
  have hfg : ∀ p, Circle.exp (g p) = F.map p := fun p => (hmap p _ (exp_coreLevel _ _).symm).symm
  -- the argument on a lower circle
  have hb : ∀ i, ∃ b : ℤ, ∀ u, g (F.lower i u) = b * (2 * π) := fun i => by
    obtain ⟨b, hb⟩ := Circle.exp_eq_one.1 ((hfg (F.lower i 1)).trans (F.map_lower i 1))
    refine ⟨b, fun u => hb ▸ ?_⟩
    rcases eq_or_ne i i₀ with rfl | hi
    · simp only [hgd, g₀, hΨC₁ 1 _ (mem_range_self _), (h.eq_one_iff _).2 (mem_range_self _)]
    · obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      have hd : ∀ v, F.lower i v ∈ Cᶜ := fun v =>
        disjoint_left.1 (F.lower_disjoint hi) (mem_range_self v)
      have := sub_eq_sub_of_exp_eq isPreconnected_univ (P := fun t => g (F.lower i (Circle.exp t)))
        (Q := fun _ => 0) (hg.comp_continuous
          ((F.lower_isSmoothEmbedding i).contMDiff.continuous.comp Circle.exp.continuous)
            fun t => hd _).continuousOn continuousOn_const
        (fun t _ => by rw [hfg, F.map_lower, Circle.exp_zero]) (mem_univ 0) (mem_univ θ)
      rw [Circle.exp_zero] at this
      linarith
  choose b hb using hb
  -- the sheets along one core
  have key : ∀ j (a : ℝ → ℝ), Continuous a → (∀ s, A (F.band j (s, 0)) = Circle.exp (a s)) →
      ∃ k : ℤ, ∀ s, M j (s, 0) = g (F.band j (s, 0)) + k * (2 * π) +
        (r (a s) - r (coreLevel (2 * π) (Circle.exp (a s)))) := fun j a ha hAa => by
    obtain ⟨L, hL, hLf, hLM⟩ := exists_lift_sub_eq (hR.comp A.continuous) hg₀ (fun _ => rfl) hΨ hΨ0
      hΨC₁ hΨC₂ ((F.isBand j).contMDiff.continuous.comp (Continuous.prodMk_left 0))
      ((hM.continuous j).comp (Continuous.prodMk_left 0))
      fun s => (hM.exp_eq j (s, 0)).trans (hfg _).symm
    have hLa : ∀ s, Circle.exp (L s) = Circle.exp (r (a s)) := fun s =>
      (hLf s).trans ((congrArg R (hAa s)).trans (hRe _))
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hLa 0)
    refine ⟨k, fun s => ?_⟩
    have h1 := sub_eq_sub_of_exp_eq isPreconnected_univ (P := L) (Q := fun s => r (a s))
      hL.continuousOn (hr.comp ha).continuousOn (fun t _ => hLa t) (mem_univ 0) (mem_univ s)
    have h2 := hLM s
    simp only [comp_apply, g₀, hAa s] at h2
    simp only [hgd, g₀]
    linarith
  have hside : ∀ j, ∃ k : ℤ, (j ≠ F.μ → ∀ s, M j (s, 0) = g (F.band j (s, 0)) +
      (k - if (A (F.band j (s, 0)) : ℂ).im < 0 then 1 else 0 : ℤ) * (2 * π)) ∧
      (j = F.μ → ∀ s ∈ Ico 0 (2 * π), M j (s, 0) = g (F.band j (s, 0)) + k * (2 * π)) := fun j => by
    rcases eq_or_ne j F.μ with rfl | hj
    · obtain ⟨k, hk⟩ := key F.μ id continuous_id fun s => by rw [← F.core_exp, h.core_self]; rfl
      refine ⟨k, fun h => absurd rfl h, fun _ s hs => ?_⟩
      have := hk s
      rwa [id, coreLevel_exp (by simpa using hs), sub_self, add_zero] at this
    · have hb1 : ∀ s, A (F.band j (s, 0)) ≠ -1 := fun s => F.core_exp j s ▸ h.core_ne j hj _
      obtain ⟨k, hk⟩ := key j (fun s => Complex.arg (A (F.band j (s, 0))))
        (continuous_iff_continuousAt.2 fun s =>
          (Complex.continuousAt_arg (mem_slitPlane_of_ne (hb1 s))).comp
            (f := fun s : ℝ => (A (F.band j (s, 0)) : ℂ)) (continuous_subtype_val.comp
              (A.continuous.comp ((F.isBand j).contMDiff.continuous.comp
                (Continuous.prodMk_left 0)))).continuousAt) fun s => (Circle.exp_arg _).symm
      refine ⟨k, fun _ s => ?_, fun h => absurd h hj⟩
      rw [hk s]
      have h1 := Complex.neg_pi_lt_arg (A (F.band j (s, 0)) : ℂ)
      have h2 := Complex.arg_le_pi (A (F.band j (s, 0)) : ℂ)
      split_ifs with him
      · have h3 := Complex.arg_neg_iff.2 him
        rw [← Circle.exp_add_two_pi, coreLevel_exp ⟨by linarith, by linarith⟩, hr2]
        push_cast
        ring
      · have h3 := Complex.arg_nonneg_iff.2 (not_lt.1 him)
        rw [coreLevel_exp ⟨by linarith, by linarith⟩]
        push_cast
        ring
  choose k hk hkμ using hside
  exact ⟨g, b, k, hg, hfg, hb, hk, hkμ F.μ rfl⟩

/-- With the points of the other cores in the lower half of the circle, the lower circle of angle
`1` is left for the meridian. -/
theorem IsFrameAngle.perm_apply_eq (h : IsFrameAngle F i₀ A) {τ : Fin d → Circle}
    {e : Equiv.Perm (Fin d)} (he : ∀ j, j ≠ F.μ → F.core j (τ j) ∈ range (F.lower (e j)))
    (hτ : ∀ j, j ≠ F.μ → (A (F.core j (τ j)) : ℂ).im < 0) : e F.μ = i₀ := by
  by_contra hne
  have hj : e.symm i₀ ≠ F.μ := fun h' => hne (by rw [← h', e.apply_symm_apply])
  have h1 := he _ hj
  rw [e.apply_symm_apply] at h1
  have h2 := hτ _ hj
  rw [(h.eq_one_iff _).2 h1] at h2
  simp at h2

/-- So the point on the meridian is the one of angle `1`. -/
theorem IsFrameAngle.apply_eq_one (h : IsFrameAngle F i₀ A) {σ : Fin d → Circle}
    (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ)
    (hσA : ∀ j, j ≠ F.μ → (A (F.core j (σ j)) : ℂ).im < 0) : σ F.μ = 1 := by
  obtain ⟨e, he⟩ := hσ
  rw [← h.core_self (σ F.μ),
    (h.eq_one_iff _).2 (h.perm_apply_eq (fun j _ => he j) hσA ▸ he F.μ)]

variable [RiemannSurface S]

/-- **Labels of the generators.**  The label of a generator of the cores, and that of a generator of
the longitude, is a constant less the number of points of the cores in the lower half of the
circle. -/
theorem IsFrameAngle.exists_forall_label_eq (h : IsFrameAngle F i₀ A) (hM : F.IsBandLifts Hb M)
    (hHw : F.IsWoundLifts n M Hw) : ∃ m : ℤ,
    (∀ σ, IsCrossingTuple (range ∘ F.lower) F.core σ → baseTurns F.s₀ F.μ Hb σ =
      m - (Finset.univ.filter fun j => j ≠ F.μ ∧ (A (F.core j (σ j)) : ℂ).im < 0).card) ∧
    ∀ τ, IsCrossingTuple (range ∘ F.lower) F.longFamily τ →
      pointSum (F.wound (bumpShift n)) Hw
        (SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (τ j)) =
      (m - (Finset.univ.filter fun j => j ≠ F.μ ∧ (A (F.core j (τ j)) : ℂ).im < 0).card : ℤ) *
        (2 * π) := by
  have hπ := Real.two_pi_pos
  obtain ⟨g, b, k, hg, hfg, hb, hk, hkμ⟩ := h.exists_sheets hM
  -- the label of a crossing of a core
  have hcross : ∀ i j u, F.core j u ∈ range (F.lower i) → turns (Hb j) (F.coreAngle j u) =
      b i + k j - if j ≠ F.μ ∧ (A (F.core j u) : ℂ).im < 0 then 1 else 0 := fun i j u hu => by
    have h1 := hM.apply_crossing j i u hu 0 (by simp)
    have hu' : F.band j (F.coreAngle j u, 0) = F.core j u := by
      rw [← F.core_exp, F.exp_coreAngle]
    obtain ⟨v, hv⟩ := hu
    have h2 : M j (F.coreAngle j u, 0) = (b i + k j -
        if j ≠ F.μ ∧ (A (F.core j u) : ℂ).im < 0 then 1 else 0 : ℤ) * (2 * π) := by
      rcases eq_or_ne j F.μ with rfl | hj
      · obtain ⟨h3, h4⟩ := coreLevel_mem F.s₀ u
        rw [hkμ _ ?_, hu', ← hv, hb, if_neg fun h' => h'.1 rfl]
        · push_cast
          ring
        · rw [WindingFrame.coreAngle, if_pos rfl]
          refine ⟨?_, h4.trans h.s₀_mem.2⟩
          by_contra! hlt
          refine h.notMem_level i _ ⟨lt_of_le_of_ne h3 fun e => ?_, hlt⟩
            (F.core_self_mem_iff.1 ⟨v, hv⟩)
          exact F.level_ne i (F.core_self_mem_iff.1 ⟨v, hv⟩) (-2) (by rw [← e]; push_cast; ring)
      · rw [hk j hj, hu', ← hv, hb]
        simp only [hj, ne_eq, not_false_eq_true, true_and]
        push_cast
        ring
    exact_mod_cast mul_right_cancel₀ hπ.ne' (h1.symm.trans h2)
  have hsum : ∀ (e : Equiv.Perm (Fin d)) (σ : Fin d → Circle),
      ∑ j, (b (e j) + k j - if j ≠ F.μ ∧ (A (F.core j (σ j)) : ℂ).im < 0 then 1 else 0) =
        (∑ i, b i + ∑ j, k j) -
          (Finset.univ.filter fun j => j ≠ F.μ ∧ (A (F.core j (σ j)) : ℂ).im < 0).card :=
    fun e σ => by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp e b, Finset.sum_boole]
  refine ⟨∑ i, b i + ∑ j, k j, fun σ ⟨e, he⟩ => ?_, fun τ ⟨e, he⟩ => ?_⟩
  · rw [F.baseTurns_eq_sum, Finset.sum_congr rfl fun j _ => hcross (e j) j (σ j) (he j), hsum]
  -- the crossing with the longitude
  have hμe := he F.μ
  rw [WindingFrame.longFamily, update_self] at hμe
  obtain ⟨θ, hθ, hθτ⟩ : ∃ θ ∈ Icc (1 : ℝ) (2 * π - 1), Circle.exp θ = τ F.μ := by
    have hoff : ∀ t : ℝ, |t| < 1 → τ F.μ ≠ Circle.exp t := fun t ht h => by
      rw [h, F.isRadius.apply_exp t ht] at hμe
      exact F.notMem_lower ht (mem_iUnion.2 ⟨_, hμe⟩)
    obtain ⟨h1, h2⟩ := coreLevel_mem (2 * π) (τ F.μ)
    rw [sub_self] at h1
    refine ⟨coreLevel (2 * π) (τ F.μ), ⟨?_, ?_⟩, exp_coreLevel _ _⟩
    · by_contra! h
      exact hoff _ (abs_lt.2 ⟨by linarith, h⟩) (exp_coreLevel _ _).symm
    · by_contra! h
      refine hoff (coreLevel (2 * π) (τ F.μ) - 2 * π) (abs_lt.2 ⟨by linarith, by linarith⟩) ?_
      rw [Circle.exp_sub_two_pi, exp_coreLevel]
  have hgl : Continuous fun t => g (F.long (Circle.exp t)) :=
    hg.comp_continuous (F.isRadius.isSmoothEmbedding.contMDiff.continuous.comp
      Circle.exp.continuous) fun t => h.long_notMem _
  have hθ1 : Hw F.μ θ = g (F.long (τ F.μ)) + k F.μ * (2 * π) := by
    have h1 := sub_eq_sub_of_exp_eq (s := Icc (7 / 8) (2 * π - 7 / 8)) isPreconnected_Icc
      (P := Hw F.μ) (Q := fun t => g (F.long (Circle.exp t))) (hHw.isLift F.μ).1.continuousOn
      hgl.continuousOn (fun t ht => ?_) (a := 7 / 8) (b := θ)
      ⟨le_rfl, by linarith [Real.pi_gt_three]⟩
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    · have h2 := sub_eq_sub_of_exp_eq (s := Ioo (-1) 1) isPreconnected_Ioo
        (P := fun t => M F.μ (F.s₀, t)) (Q := fun t => g (F.long (Circle.exp t)))
        ((hM.continuous F.μ).comp (by fun_prop)).continuousOn hgl.continuousOn
        (fun t ht => by rw [hM.exp_eq, hfg, F.isRadius.apply_exp t (abs_lt.2 ht)]) (a := 0)
        (b := 7 / 8)
        (by norm_num) (by norm_num)
      have h3 := hHw.apply_band (7 / 8) (by norm_num [abs_of_pos])
      rw [bumpShift, bumpTurns_of_seven_eighths_le n le_rfl, mul_zero, neg_zero, add_zero] at h3
      have h4 := hkμ F.s₀ ⟨h.s₀_mem.1.le, h.s₀_mem.2⟩
      have h5 := F.isRadius.apply_exp 0 (by simp)
      simp only [hθτ] at h1
      simp only [h5] at h2
      linarith
    · rw [(hHw.isLift F.μ).2, hfg, F.wound_self_eq_long (isShift_bumpShift n) fun φ hφ h' => ?_]
      obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 h'
      rw [abs_lt] at hφ
      have h1 : (0 : ℝ) < l := by nlinarith [ht.1]
      have h2 : (l : ℝ) < 1 := by nlinarith [ht.2]
      have h1' : (0 : ℤ) < l := by exact_mod_cast h1
      have h2' : l < 1 := by exact_mod_cast h2
      omega
  have hw := F.isCurveFamily_wound (isShift_bumpShift n)
  rw [pointSum_eq hw.injective hw.disjoint hHw.periodic
    (s := fun j => if j = F.μ then θ else Complex.arg (τ j)) (congrArg _ (funext fun j => by
      split_ifs with hj
      · rw [hθτ, hj]
      · rw [Circle.exp_arg])), ← hsum e τ, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases eq_or_ne j F.μ with rfl | hj
  · obtain ⟨v, hv⟩ := hμe
    rw [if_pos rfl, if_neg fun h' => h'.1 rfl, hθ1, ← hv, hb]
    push_cast
    ring
  · have h1 : F.core j (τ j) ∈ range (F.lower (e j)) := by
      have := he j
      rw [WindingFrame.longFamily, update_of_ne hj] at this
      rw [← F.wound_mem_iff (bumpShift n) hj, WindingFrame.wound, update_of_ne hj]
      exact this
    have h2 := hM.apply_crossing j (e j) (τ j) h1 (translateHeight (Complex.arg (τ j)))
      ((translateHeight_spec.2.2 _).trans_lt (by norm_num))
    rw [hcross (e j) j (τ j) h1, WindingFrame.coreAngle, if_neg hj] at h2
    rw [if_neg hj, hHw.apply_translate j hj, h2]

/-- **The least generator** is the only one with its label. -/
theorem IsFrameAngle.eq_of_label_eq (h : IsFrameAngle F i₀ A) (hM : F.IsBandLifts Hb M)
    (hHw : F.IsWoundLifts n M Hw) {c : Fin d → Circle} (hc : IsLeastTuple F A c) :
    (∀ σ, IsCrossingTuple (range ∘ F.lower) F.core σ →
      baseTurns F.s₀ F.μ Hb σ = baseTurns F.s₀ F.μ Hb c → σ = c) ∧
    ∀ τ, IsCrossingTuple (range ∘ F.lower) F.longFamily τ →
      pointSum (F.wound (bumpShift n)) Hw
        (SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (τ j)) ≠
          baseTurns F.s₀ F.μ Hb c * (2 * π) := by
  obtain ⟨m, h1, h2⟩ := h.exists_forall_label_eq hM hHw
  -- a tuple with the label of `c`
  have key : ∀ (τ : Fin d → Circle) (e : Equiv.Perm (Fin d)),
      (∀ j, j ≠ F.μ → F.core j (τ j) ∈ range (F.lower (e j))) →
      (Finset.univ.filter fun j => j ≠ F.μ ∧ (A (F.core j (τ j)) : ℂ).im < 0).card =
        (Finset.univ.filter fun j => j ≠ F.μ ∧ (A (F.core j (c j)) : ℂ).im < 0).card →
      ∀ j, j ≠ F.μ → τ j = c j := fun τ e he hcard j hj => by
    have h3 := Finset.eq_of_subset_of_card_le (s := Finset.univ.filter fun j =>
      j ≠ F.μ ∧ (A (F.core j (τ j)) : ℂ).im < 0) (t := Finset.univ.filter fun j =>
      j ≠ F.μ ∧ (A (F.core j (c j)) : ℂ).im < 0) (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨hj.1, hc.im_neg j hj.1⟩) hcard.ge
    have h4 : j ∈ Finset.univ.filter fun j => j ≠ F.μ ∧ (A (F.core j (τ j)) : ℂ).im < 0 := by
      rw [h3]
      simpa using ⟨hj, hc.im_neg j hj⟩
    exact hc.eq_of_im_neg j hj _ _ (he j hj) (Finset.mem_filter.1 h4).2.2
  refine ⟨fun σ hσ hl => ?_, fun τ hτ hl => ?_⟩
  · rw [h1 σ hσ, h1 c hc.isCrossingTuple] at hl
    have h3 : ∀ j, j ≠ F.μ → σ j = c j := hσ.elim fun e he => key σ e (fun j _ => he j) (by omega)
    refine funext fun j => (eq_or_ne j F.μ).elim (fun hj => ?_) (h3 j)
    rw [hj, h.apply_eq_one hσ fun j hj => h3 j hj ▸ hc.im_neg j hj,
      h.apply_eq_one hc.isCrossingTuple hc.im_neg]
  · rw [h2 τ hτ, h1 c hc.isCrossingTuple] at hl
    have hl' := Int.cast_injective (mul_right_cancel₀ Real.two_pi_pos.ne' hl)
    obtain ⟨e, he⟩ := hτ
    have he' : ∀ j, j ≠ F.μ → F.core j (τ j) ∈ range (F.lower (e j)) := fun j hj => by
      have := he j
      rw [WindingFrame.longFamily, update_of_ne hj] at this
      rw [← F.wound_mem_iff (bumpShift n) hj, WindingFrame.wound, update_of_ne hj]
      exact this
    have h3 := he F.μ
    rw [WindingFrame.longFamily, update_self,
      h.perm_apply_eq he' fun j hj => key τ e he' (by omega) j hj ▸ hc.im_neg j hj] at h3
    exact h.long_notMem _ h3

end FurtherProofs.ContactClass

end

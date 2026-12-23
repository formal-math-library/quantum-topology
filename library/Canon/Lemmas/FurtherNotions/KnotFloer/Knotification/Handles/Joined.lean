/-
A link with two components joined through one neck.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.RealMaps
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.LinkNecks
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.JoinedLink
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.LinkNeck
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.NeckExists

/-!
# One neck

A three-manifold is completed by one neck between two balls in which two components of a link are
the first axis.  Then the two components are joined to one.

## Main results

* `FurtherNotions.KnotFloer.IsNecks.exists_joined`: the link with two components joined.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

open FurtherProofs.RibbonDiagrams

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V3 M] [TopologicalSpace N]
  [ChartedSpace V3 N] {i : N → M}

omit [TopologicalSpace N] [ChartedSpace V3 N] in
theorem middles_unit (G : Unit → ℝ × S2 → N) : middles G = G () '' ({0} ×ˢ univ) :=
  iSup_unique _

omit [TopologicalSpace M] [ChartedSpace V3 M] in
theorem centres_unit (b : Unit → Bool → V3 → M) : centres b = range fun k => b () k 0 :=
  Subset.antisymm (range_subset_iff.2 fun p => ⟨p.2, rfl⟩)
    (range_subset_iff.2 fun k => ⟨((), k), rfl⟩)

/-- One neck as a family of necks. -/
theorem isNecks_of_isNeck [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] {G : ℝ × S2 → N}
    {b : Bool → V3 → M} (h : IsNeck i G b) : IsNecks i (fun _ : Unit => G) fun _ => b := by
  have hm := middles_unit fun _ : Unit => G
  refine
    { isLocalDiffeomorphAt_neck := fun _ q hq => h.isLocalDiffeomorphAt hq q.2
      eq_of_neck_eq := fun _ _ q q' hq hq' e =>
        ⟨rfl, h.injOn_neck ⟨hq, mem_univ _⟩ ⟨hq', mem_univ _⟩ e⟩
      isLocalDiffeomorphAt_ball := fun _ k y hy => h.isLocalDiffeomorphAt_ball k hy
      eq_of_ball_eq := fun _ _ k k' y hy y' hy' e => ⟨rfl, ?_⟩
      isLocalDiffeomorphAt := fun x hx => h.isLocalDiffeomorphOn ⟨x, hm ▸ hx⟩
      injOn := hm ▸ h.injOn_compl
      image := ?_
      apply_neck := fun _ s hs hs0 v => ?_ }
  · exact eq_of_ball_eq h.injOn_ball h.disjoint_ball hy hy' e
  · rw [hm, h.image_compl, centres_unit]
  · rcases lt_or_gt_of_ne hs0 with h0 | h0
    · rw [decide_eq_false h0.not_gt, abs_of_neg h0, ← (h.apply_neck (-s) ⟨by linarith, by
        linarith [hs.1]⟩ v).2, neg_neg]
    · rw [decide_eq_true h0, abs_of_pos h0, (h.apply_neck s ⟨h0, hs.2⟩ v).1]

/-- A family of one neck. -/
theorem IsNecks.isNeck {G : Unit → ℝ × S2 → N} {b : Unit → Bool → V3 → M} (h : IsNecks i G b) :
    IsNeck i (G ()) (b ()) := by
  have hm := middles_unit G
  refine
    { contMDiffOn_neck := fun q hq =>
        (h.isLocalDiffeomorphAt_neck () q hq.1).contMDiffAt.contMDiffWithinAt
      bijective_mfderiv_neck := fun q hq =>
        ((h.isLocalDiffeomorphAt_neck () q hq.1).mfderivToContinuousLinearEquiv (by simp)).bijective
      injOn_neck := fun q hq q' hq' e => (h.eq_of_neck_eq () () q q' hq.1 hq'.1 e).2
      contMDiffOn_ball := fun k y hy =>
        (h.isLocalDiffeomorphAt_ball () k y hy).contMDiffAt.contMDiffWithinAt
      bijective_mfderiv_ball := fun k y hy =>
        ((h.isLocalDiffeomorphAt_ball () k y hy).mfderivToContinuousLinearEquiv (by simp)).bijective
      injOn_ball := fun k y hy y' hy' e => (h.eq_of_ball_eq () () k k y hy y' hy' e).2.2
      disjoint_ball := ?_
      isLocalDiffeomorphOn := fun x => h.isLocalDiffeomorphAt x fun hx => x.2 (hm.le hx)
      injOn_compl := hm ▸ h.injOn
      image_compl := ?_
      apply_neck := fun s hs v => ⟨?_, ?_⟩ }
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', e⟩
    exact Bool.false_ne_true (h.eq_of_ball_eq () () _ _ y' hy' y hy e).2.1
  · rw [← hm, h.image, centres_unit]
  · rw [h.apply_neck () s ⟨by linarith [hs.1], hs.2⟩ hs.1.ne', decide_eq_true hs.1, abs_of_pos hs.1]
  · rw [h.apply_neck () (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (neg_ne_zero.2 hs.1.ne'),
      decide_eq_false (by linarith [hs.1]), abs_neg, abs_of_pos hs.1]

/-- A curve along a link is the beginning of a parametrisation of a component. -/
theorem exists_circleParam {n : ℕ} {L : Knot.Link (𝓡 3) M n} {γ : ℝ → M}
    (hγ : ∀ᶠ t in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ t) (h : L.RunsAlong γ 0) :
    ∃ (a : Fin n) (r : ℝ), 0 < r ∧ ∀ ε ∈ Ioc 0 r, ∃ U : ℝ → ℝ, ContDiff ℝ ∞ U ∧
      (∀ t, 0 < deriv U t) ∧ (∀ t, U (t + 2 * Real.pi) = U t + 2 * Real.pi) ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, γ (ε * t) = L a (U t) := by
  obtain ⟨a, φ₀, hφ₀, hγφ₀⟩ := id h
  have hL : ∀ᶠ t in 𝓝 0, γ t ∈ L.carrier := hγφ₀.mono fun t ht => mem_iUnion.2 ⟨a, _, ht.symm⟩
  obtain ⟨φ, hφ, -, hγφ⟩ := L.exists_reparam_at hγ.self_of_nhds hL hγφ₀.self_of_nhds
  have hpos : 0 < deriv φ 0 := (L.runsAlong_iff (hφ.differentiableAt (by simp)) hγφ).1 h
  have hev : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ φ t := by
    filter_upwards [hγ, hL.eventually_nhds, hγφ.eventually_nhds,
      (hφ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with t h₁ h₂ h₃ h₄
    obtain ⟨ψ, hψ, -, hγψ⟩ := L.exists_reparam_at h₁ h₂ h₃.self_of_nhds
    obtain ⟨m, hm⟩ := L.exists_eventually_eq_add h₄.continuousAt hψ.continuousAt
      (by filter_upwards [h₃, hγψ] with u h h' using h.symm.trans h')
    exact (hψ.add contDiffAt_const).congr_of_eventuallyEq hm
  have hdc : ContinuousAt (deriv φ) 0 :=
    (hφ.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
  obtain ⟨R, hR, hball⟩ := eventually_nhds_iff_ball.1 (hev.and ((hdc.eventually_const_lt hpos).and
    ((hφ.continuousAt.eventually (ball_mem_nhds _ one_pos)).and hγφ)))
  refine ⟨a, R / 2, half_pos hR, fun ε hε => ?_⟩
  have hmem : ∀ t ∈ Ioo (-(3 / 2) : ℝ) (3 / 2), ε * t ∈ ball (0 : ℝ) R := fun t ht => by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos hε.1]
    nlinarith [abs_lt.2 ht, hε.1, hε.2, abs_nonneg t]
  have h1 := (hball _ (hmem 1 (by norm_num))).2.2.1
  have h2 := (hball _ (hmem (-1) (by norm_num))).2.2.1
  rw [Real.dist_eq, abs_lt] at h1 h2
  have hd : ∀ t : ℝ, HasDerivAt (fun t => ε * t) ε t := fun t => by
    simpa using (hasDerivAt_id t).const_mul ε
  have hv : ∀ t ∈ Ioo (-(3 / 2) : ℝ) (3 / 2), 0 < deriv (fun t => φ (ε * t)) t := fun t ht => by
    have hb := hball _ (hmem t ht)
    have h := (hb.1.differentiableAt (by simp)).hasDerivAt.comp t (hd t)
    exact h.deriv ▸ mul_pos hb.2.1 hε.1
  obtain ⟨U, hU, hU', hU₂, hUe⟩ :=
    FloerTheory.TorsionNonvanishing.exists_circleLift (v := fun t => φ (ε * t)) (p := -(3 / 2))
    (q := 3 / 2) (a := -1) (b := 1)
    (fun t ht => ((hball _ (hmem t ht)).1.comp t (by fun_prop)).contDiffWithinAt)
    hv (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.two_le_pi])
    (by linarith [Real.two_le_pi])
  refine ⟨U, hU, hU', hU₂, fun t ht => ?_⟩
  rw [hUe ht]
  exact (hball _ (hmem t ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.2.2

/-- The first axis of a ball is a smooth curve. -/
theorem IsNecks.contMDiffAt_axis {ι : Type*} {G : ι → ℝ × S2 → N} {b : ι → Bool → V3 → M}
    (h : IsNecks i G b) (j : ι) (k : Bool) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun s => b j k (axis k s)) t := by
  filter_upwards [eventually_axis_mem_ball k] with t ht
  exact (h.isLocalDiffeomorphAt_ball j k _ ht).contMDiffAt.comp t (contMDiff_axis k).contMDiffAt

/-- **A link with two components joined** through one neck. -/
theorem IsNecks.exists_joined [T2Space N] [IsManifold (𝓡 3) ∞ N] {l : ℕ}
    {L : Knot.Link (𝓡 3) M (l + 2)} {G : Unit → ℝ × S2 → N} {b : Unit → Bool → V3 → M}
    (h : IsNecks i G b) (hrun : ∀ k, L.RunsAlong (fun s => b () k (axis k s)) 0)
    (hne : ∀ a, b () true 0 ∈ range (L a) → b () false 0 ∉ range (L a)) :
    ∃ L₁ : Knot.Link (𝓡 3) N (l + 1), L₁.carrier = closure (i ⁻¹' L.carrier \ middles G) ∧
      ∀ c s, L₁ c s ∉ middles G → L.RunsAlong (i ∘ L₁ c) s := by
  choose a r hr hU using fun k => exists_circleParam (h.contMDiffAt_axis () k) (hrun k)
  obtain ⟨ε, hε, hε'⟩ : ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ k, ε ∈ Ioc 0 (r k) :=
    ⟨min (min (r true) (r false)) 1, ⟨lt_min (lt_min (hr _) (hr _)) one_pos, min_le_right _ _⟩,
      fun k => ⟨lt_min (lt_min (hr _) (hr _)) one_pos, (min_le_left _ _).trans (by
        cases k
        exacts [min_le_right _ _, min_le_left _ _])⟩⟩
  choose U hU₁ hU₂ hU₃ hU₄ using fun k => hU k ε (hε' k)
  have ha : Injective a := by
    have key : ∀ k, b () k 0 ∈ range (L (a k)) := fun k => by
      have := hU₄ k 0 (by simp)
      rw [mul_zero, axis_zero] at this
      exact ⟨_, this.symm⟩
    have h' : a true ≠ a false := fun e => hne _ (key true) (e ▸ key false)
    intro j k e
    cases j <;> cases k
    exacts [rfl, (h' e.symm).elim, (h' e).elim, rfl]
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin (l + 2)), ∀ k, σ (firstTwo k) = a k := by
    classical
    let e := (Equiv.ofInjective firstTwo (injective_firstTwo (l := l))).symm.trans
      (Equiv.ofInjective a ha)
    refine ⟨e.extendSubtype, fun k => ?_⟩
    rw [e.extendSubtype_apply_of_mem _ ⟨k, rfl⟩]
    exact congrArg (fun k => (Equiv.ofInjective a ha k : Fin (l + 2)))
      (Equiv.ofInjective_symm_apply injective_firstTwo k)
  let V : Fin (l + 2) → ℝ → ℝ := extend firstTwo U fun _ => id
  have hV : ∀ j, (∃ k, firstTwo k = j ∧ V j = U k) ∨ V j = id := by
    intro j
    by_cases hj : ∃ k, firstTwo k = j
    · obtain ⟨k, rfl⟩ := hj
      exact Or.inl ⟨k, rfl, injective_firstTwo.extend_apply _ _ _⟩
    · exact Or.inr (extend_apply' _ _ _ hj)
  have hV₁ : ∀ j, ContDiff ℝ ∞ (V j) := fun j => by
    obtain ⟨k, -, e⟩ | e := hV j <;> rw [e]
    exacts [hU₁ k, contDiff_id]
  have hV₂ : ∀ j t, 0 < deriv (V j) t := fun j t => by
    obtain ⟨k, -, e⟩ | e := hV j <;> rw [e]
    exacts [hU₂ k t, by simp]
  have hV₃ : ∀ j t, V j (t + 2 * Real.pi) = V j t + 2 * Real.pi := fun j t => by
    obtain ⟨k, -, e⟩ | e := hV j <;> rw [e]
    exacts [hU₃ k t, rfl]
  let K := (L.reindex σ).reparam V hV₁ hV₂ hV₃
  have hK : ∀ j t, K j t = L (σ j) (V j t) := fun j t => rfl
  have hKL : K.carrier = L.carrier := by
    rw [Knot.Link.carrier_reparam]
    exact σ.surjective.iUnion_comp fun j => range (L j)
  have hax : IsOnAxes (fun k y => b () k (ε • y)) K firstTwo := by
    intro k s hs
    rw [hK, hσ, show V (firstTwo k) = U k from injective_firstTwo.extend_apply _ _ _, ← hU₄ k]
    · refine congrArg (b () k) (PiLp.ext fun m => ?_)
      cases k <;> simp [axis]
    · cases k <;> simp <;> constructor <;> linarith [hs.1, hs.2]
  obtain ⟨L₁, hL₁, hL₁'⟩ := exists_joinedLink
    (h.scale hε (b' := fun _ k y => b () k (ε • y)) fun _ _ _ _ => rfl).isNeck hax
  have hm : (fun q : ℝ × S2 => G () (ε * q.1, q.2)) '' ({0} ×ˢ univ) = middles G :=
    (middles_unit fun j q => G j (ε * q.1, q.2)).symm.trans (IsNecks.middles_scale G ε)
  rw [hm, hKL] at hL₁
  refine ⟨L₁, hL₁, fun c s hs => ?_⟩
  obtain ⟨j, φ, hφ, hj⟩ := hL₁' c s (hm ▸ hs)
  refine ⟨σ j, V j ∘ φ, ?_, hj⟩
  rw [deriv_comp s ((hV₁ j).differentiable (by simp) _) (differentiableAt_of_deriv_ne_zero hφ.ne')]
  exact mul_pos (hV₂ j _) hφ

end FurtherNotions.KnotFloer

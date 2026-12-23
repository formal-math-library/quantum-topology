/-
Logarithms from vanishing changes along paths, a sum of four squares, pushing out of bands.
-/
import Canon.Lemmas.Surface.CircleBands
import Canon.Lemmas.Topology.WindingHom

/-!
# Logarithms along paths

A function without zeros that is `1` on a set met by every component has a logarithm vanishing on
the set if its logarithm does not change along paths between points of the set.  If four squares
fit together and the top carries the square of a curve, the logarithm of the curve does not
change.  Off the cores of disjoint bands every point is pushed continuously out of their middle
parts, the points outside staying fixed.

## Main results

* `FarFloer.Sutured.exists_log_of_pathLogChange_eq_zero`: the logarithm.
* `FarFloer.Sutured.logChange_eq_zero_of_squares`: the squares.
* `FarFloer.Sutured.exists_push_off_bands`: the push.
-/

open Set Filter Function Topology Complex
open scoped unitInterval

noncomputable section

namespace FarFloer.Sutured

/-- **Logarithms from paths.**  A function without zeros, equal to `1` on a set that every
component meets, has a continuous logarithm that vanishes on the set if its logarithm does not
change along paths between points of the set. -/
theorem exists_log_of_pathLogChange_eq_zero {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {f : X → ℂ} (hf : Continuous f) (hf0 : ∀ x, f x ≠ 0) {U : Set X}
    (hfU : ∀ x ∈ U, f x = 1) (hU : ∀ x, ∃ y ∈ U, y ∈ connectedComponent x)
    (hchange : ∀ {x y : X}, x ∈ U → y ∈ U → ∀ p : Path x y, pathLogChange f p = 0) :
    ∃ l : X → ℂ, Continuous l ∧ (∀ x, exp (l x) = f x) ∧ ∀ x ∈ U, l x = 0 := by
  choose y hyU hyx using hU
  have hjoin : ∀ x, Joined (y x) x := fun x => by
    have h := hyx x
    rw [← pathComponent_eq_connectedComponent] at h
    exact Joined.symm h
  set p : ∀ x, Path (y x) x := fun x => (hjoin x).somePath
  refine ⟨fun x => pathLogChange f (p x), ?_, fun x => ?_, fun x hx => hchange (hyU x) hx (p x)⟩
  · refine continuous_iff_continuousAt.2 fun a => ?_
    set W : Set X := {x | f x / f a ∈ slitPlane}
    have hW : IsOpen W := isOpen_slitPlane.preimage (hf.div_const _)
    have haW : a ∈ W := by simp [W, div_self (hf0 a), one_mem_slitPlane]
    set V := connectedComponentIn W a
    have hV : IsOpen V := hW.connectedComponentIn
    have hVp : IsPathConnected V :=
      hV.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 haW)
    refine ((continuousAt_const (y := pathLogChange f (p a))).add
      (g := fun x => log (f x / f a)) ((hf.continuousAt.div_const _).clog (by
        simp [div_self (hf0 a), one_mem_slitPlane]))).congr ?_
    filter_upwards [hV.mem_nhds (mem_connectedComponentIn haW)] with x hx
    obtain ⟨q, hq⟩ := hVp.joinedIn a (mem_connectedComponentIn haW) x hx
    have hloop := hchange (hyU a) (hyU x) (((p a).trans q).trans (p x).symm)
    rw [pathLogChange_trans hf hf0, pathLogChange_trans hf hf0, pathLogChange_symm hf hf0] at hloop
    have hdiv : pathLogChange f q = log (f x / f a) := by
      have hc : Continuous fun t => f (q t) / f a := (hf.comp q.continuous).div_const _
      have h1 := logChange_of_mem_slitPlane hc fun t => connectedComponentIn_subset W a (hq t)
      simp only [q.target, q.source, div_self (hf0 a), log_one, sub_zero] at h1
      rw [← h1, pathLogChange]
      have h2 := logChange_const_mul (hf0 a) hc fun t => div_ne_zero (hf0 _) (hf0 a)
      rw [← h2]
      congr 1
      funext t
      field_simp [hf0 a]
    simp only [Pi.add_apply]
    linear_combination hloop - hdiv
  · obtain ⟨ℓ, hℓ, hexp⟩ := exists_continuous_log_of_ne_zero (γ := fun t => f (p x t))
      (hf.comp (p x).continuous) fun t => hf0 _
    show exp (logChange fun t => f (p x t)) = f x
    rw [logChange_eq hℓ hexp, exp_sub, hexp, hexp, (p x).source, (p x).target,
      hfU _ (hyU x), div_one]

/-- **Four squares.**  Let four functions without zeros on the square fit together, with equal
sides at both ends, the top ending with the square of a curve times the end of the last.  Then
the logarithm of the curve does not change. -/
theorem logChange_eq_zero_of_squares {N₀ N₁ Nb Nt : I × I → ℂ} (hN₀ : Continuous N₀)
    (hN₁ : Continuous N₁) (hNb : Continuous Nb) (hNt : Continuous Nt) (h₀ : ∀ p, N₀ p ≠ 0)
    (h₁ : ∀ p, N₁ p ≠ 0) (hb : ∀ p, Nb p ≠ 0) (ht : ∀ p, Nt p ≠ 0) {f : I → ℂ}
    (hf : Continuous f) (hf0 : ∀ a, f a ≠ 0) (hb₀ : ∀ a, Nb (a, 0) = N₀ (a, 0))
    (hb₁ : ∀ a, Nb (a, 1) = N₁ (a, 0)) (ht₀ : ∀ a, Nt (a, 0) = N₀ (a, 1))
    (ht₁ : ∀ a, Nt (a, 1) = f a ^ 2 * N₁ (a, 1))
    (hside : ∀ i, i = 0 ∨ i = 1 → ∀ b, N₀ (i, b) = N₁ (i, b) ∧ Nb (i, b) = Nb (i, 0) ∧
      Nt (i, b) = Nt (i, 0)) : logChange f = 0 := by
  have e₀ := logChange_boundary hN₀ h₀
  have e₁ := logChange_boundary hN₁ h₁
  have eb := logChange_boundary hNb hb
  have et := logChange_boundary hNt ht
  have hconst : ∀ {G : I × I → ℂ}, (∀ p, G p ≠ 0) → ∀ i, (∀ b, G (i, b) = G (i, 0)) →
      logChange (fun b => G (i, b)) = 0 := fun {G} hG i h => by
    rw [funext h]
    exact logChange_const (hG _)
  rw [hconst hb 0 fun b => (hside 0 (.inl rfl) b).2.1,
    hconst hb 1 fun b => (hside 1 (.inr rfl) b).2.1, funext hb₀, funext hb₁] at eb
  rw [hconst ht 0 fun b => (hside 0 (.inl rfl) b).2.2,
    hconst ht 1 fun b => (hside 1 (.inr rfl) b).2.2, funext ht₀, funext ht₁,
    logChange_mul (γ := fun a => f a ^ 2) (hf.pow 2) (fun a => pow_ne_zero 2 (hf0 a))
      (γ' := fun a => N₁ (a, 1)) (hN₁.comp (by fun_prop)) (fun a => h₁ _)] at et
  have hsq : logChange (fun a => f a ^ 2) = logChange f + logChange f := by
    rw [← logChange_mul hf hf0 hf hf0]
    exact congrArg logChange (funext fun a => sq (f a))
  rw [funext fun b => (hside 0 (.inl rfl) b).1, funext fun b => (hside 1 (.inr rfl) b).1] at e₀
  linear_combination (1 / 2 : ℂ) * e₁ - (1 / 2 : ℂ) * e₀ + (1 / 2 : ℂ) * eb - (1 / 2 : ℂ) * et -
    (1 / 2 : ℂ) * hsq

/-- **Pushing off the bands.**  Off the cores of disjoint bands the points are pushed out of the
middle parts, those outside the middle parts staying fixed. -/
theorem exists_push_off_bands {X K : Type*} [TopologicalSpace X] [T2Space X] [Finite K]
    {e : K → Circle × ℝ → X} (he : ∀ k, IsOpenEmbedding (e k))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) :
    ∃ r : I → X → X, (∀ a x, (∀ k z, x ≠ e k (z, 0)) →
        (∀ k z, r a x ≠ e k (z, 0)) ∧ ContinuousAt (uncurry r) (a, x)) ∧ (∀ x, r 0 x = x) ∧
      (∀ x, (∀ k z s, |s| < 1 → x ≠ e k (z, s)) → ∀ a, r a x = x) ∧
      ∀ x, (∀ k z, x ≠ e k (z, 0)) → ∀ k z s, |s| < 1 → r 1 x ≠ e k (z, s) := by
  have hinj : Injective fun q : K × Circle × ℝ => e q.1 q.2 := fun p q h => by
    obtain ⟨k, p⟩ := p
    obtain ⟨l, q⟩ := q
    rcases eq_or_ne k l with rfl | hne
    · exact Prod.ext rfl ((he k).injective h)
    · exact absurd (mem_range_self p) (disjoint_right.1 (hd hne) ⟨q, h.symm⟩)
  set φ : I → ℝ → ℝ := fun a => Surface.oddExt fun s => max s a
  have hφ : ∀ (a : I) (t : ℝ), t ≠ 0 → max |t| a ≤ |φ a t| ∧ ((a : ℝ) ≤ |t| → φ a t = t) :=
    fun a t ht => by
    simp only [φ, Surface.oddExt]
    rcases lt_or_gt_of_ne ht with h | h
    · rw [if_pos h, abs_of_neg h, abs_neg]
      exact ⟨le_abs_self _, fun ha => by rw [max_eq_left ha, neg_neg]⟩
    · rw [if_neg h.not_gt, abs_of_pos h]
      exact ⟨le_abs_self _, fun ha => max_eq_left ha⟩
  have hφc : ∀ (a : I) (t : ℝ), t ≠ 0 → ContinuousAt (fun p : I × ℝ => φ p.1 p.2) (a, t) :=
    fun a t ht => by
    rcases lt_or_gt_of_ne ht with h | h
    · refine ((Continuous.neg (f := fun p : I × ℝ => max (-p.2) p.1)
        (by fun_prop)).continuousAt).congr ?_
      filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds (x := (a, t)) h] with p hp
      exact (if_pos hp).symm
    · refine (Continuous.continuousAt (f := fun p : I × ℝ => max p.2 p.1) (by fun_prop)).congr ?_
      filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds (x := (a, t)) h] with p hp
      exact (if_neg (not_lt.2 (le_of_lt hp))).symm
  set r : I → X → X := fun a => Surface.bandMap e (φ a)
  have hband : ∀ a k p, r a (e k p) = e k (p.1, φ a p.2) := fun a k p =>
    Surface.bandMap_band hinj (φ a) k p
  have hfix : ∀ x, (∀ k z s, |s| < 1 → x ≠ e k (z, s)) → ∀ a, r a x = x := fun x hx a => by
    by_cases h : ∃ k, x ∈ range (e k)
    · obtain ⟨k, ⟨z, t⟩, rfl⟩ := h
      have h1 : 1 ≤ |t| := not_lt.1 fun ht => hx k z t ht rfl
      have ht0 : t ≠ 0 := fun e0 => by rw [e0, abs_zero] at h1; linarith
      rw [hband, (hφ a t ht0).2 (a.2.2.trans h1)]
    · exact Surface.bandMap_of_notMem _ fun k hk => h ⟨k, hk⟩
  have hout : ∀ a x, (∀ k z, x ≠ e k (z, 0)) → ∀ k z (s : ℝ), r a x = e k (z, s) →
      (a : ℝ) ≤ |s| ∧ s ≠ 0 := fun a x hx k z s hr => by
    by_cases h : ∃ l, x ∈ range (e l)
    · obtain ⟨l, ⟨w, t⟩, rfl⟩ := h
      have ht0 : t ≠ 0 := fun e0 => hx l w (by rw [e0])
      rw [hband] at hr
      have h3 := hinj (a₁ := (l, w, φ a t)) (a₂ := (k, z, s)) hr
      simp only [Prod.mk.injEq] at h3
      obtain ⟨-, -, rfl⟩ := h3
      obtain ⟨h1, -⟩ := hφ a t ht0
      exact ⟨le_of_max_le_right h1,
        abs_pos.1 ((abs_pos.2 ht0).trans_le (le_of_max_le_left h1))⟩
    · rw [show r a x = x from Surface.bandMap_of_notMem _ fun l hl => h ⟨l, hl⟩] at hr
      exact absurd ⟨(z, s), hr.symm⟩ fun hh => h ⟨k, hh⟩
  refine ⟨r, fun a x hx => ⟨fun k z hr => (hout a x hx k z 0 hr).2 rfl, ?_⟩, fun x => ?_, hfix,
    fun x hx k z s hs hr => absurd (hout 1 x hx k z s hr).1 (by simpa using hs)⟩
  · by_cases h : ∃ k, x ∈ range (e k)
    · obtain ⟨k, ⟨z, t⟩, rfl⟩ := h
      have ht0 : t ≠ 0 := fun e0 => hx k z (by rw [e0])
      show ContinuousAt (uncurry r) (Prod.map id (e k) (a, (z, t)))
      rw [← ((IsOpenEmbedding.id (X := I)).prodMap (he k)).continuousAt_iff (x := (a, (z, t)))]
      refine ((he k).continuous.continuousAt.comp
        (f := fun p : I × Circle × ℝ => (p.2.1, φ p.1 p.2.2))
        ((continuousAt_fst.comp continuousAt_snd).prodMk
          (ContinuousAt.comp (g := fun p : I × ℝ => φ p.1 p.2)
            (f := fun p : I × Circle × ℝ => (p.1, p.2.2)) (x := (a, (z, t))) (hφc a t ht0)
            (by fun_prop)))).congr ?_
      exact Eventually.of_forall fun p => (hband p.1 k p.2).symm
    · push Not at h
      have hev : ∀ᶠ p in 𝓝 (a, x), ∀ k, p.2 ∉ e k '' univ ×ˢ Icc (-1 : ℝ) 1 :=
        eventually_all.2 fun k =>
          (((isCompact_univ.prod isCompact_Icc).image (he k).continuous).isClosed.preimage
            continuous_snd).isOpen_compl.eventually_mem fun hh => h k (image_subset_range _ _ hh)
      refine continuousAt_snd.congr (hev.mono fun p hp =>
        (hfix p.2 (fun k z s hs e0 => ?_) p.1).symm)
      exact hp k ⟨(z, s), ⟨mem_univ _, (abs_le.1 hs.le).1, (abs_le.1 hs.le).2⟩, e0.symm⟩
  · by_cases h : ∃ k, x ∈ range (e k)
    · obtain ⟨k, ⟨z, t⟩, rfl⟩ := h
      rw [hband]
      rcases eq_or_ne t 0 with rfl | ht
      · simp [φ, Surface.oddExt]
      · rw [(hφ 0 t ht).2 (by simp)]
    · exact Surface.bandMap_of_notMem _ fun k hk => h ⟨k, hk⟩

end FarFloer.Sutured

end

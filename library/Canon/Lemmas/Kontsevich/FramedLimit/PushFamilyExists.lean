/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.FramedLimit.PushFamily
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.Knot.UnitPushoff
import Canon.Knot.SelfLinking

/-!
# The push-offs of a framed Morse knot form a push family

If the framing of a Morse knot is horizontal to first order at the critical points of the height,
then its copies at small distances along the framing are the members of a smooth family of knots
with common critical parameters and levels.  The knot and each of these copies are the components
of a link, whose linking number is the self-linking number of the framed knot.

## Main results

* `Kontsevich.FramedLimit.exists_isPushFamily`: the family exists.
* `Kontsevich.FramedLimit.IsPushFamily.exists_linkingNumber_eq`: the linking number.
-/

open scoped ContDiff Topology Manifold
open Set Filter

noncomputable section

namespace Kontsevich.FramedLimit

open Invariance

/-- The properties of the family of pictures of Morse knots only depend on the ends of the edges at
the times of the set. -/
theorem isMorseLikeOn_congr {F : PictureFamily} {Λ Λ' : Set ℝ} (h : F.IsMorseLikeOn Λ)
    (hΛ : Λ' ⊆ Λ) {lo hi : Fin F.c → ℝ → ℝ} (hlo : ∀ u ∈ Λ', ∀ e, lo e u = F.lo e u)
    (hhi : ∀ u ∈ Λ', ∀ e, hi e u = F.hi e u) :
    PictureFamily.IsMorseLikeOn { F with lo := lo, hi := hi } Λ' := by
  set F' : PictureFamily := { F with lo := lo, hi := hi }
  have halive : ∀ u ∈ Λ', ∀ (e : Fin F.c) t, (F'.pic u).Alive e t → (F.pic u).Alive e t :=
    fun u hu e t ht => ⟨(hlo u hu e).symm.trans_lt ht.1, ht.2.trans_eq (hhi u hu e)⟩
  have hlevel : ∀ u ∈ Λ', ∀ e : Fin F.c, (F'.pic u).tipLevel e = (F.pic u).tipLevel e := by
    intro u hu e
    show (if F.up e then hi e u else lo e u) = if F.up e then F.hi e u else F.lo e u
    rw [hlo u hu, hhi u hu]
  have hheight : ∀ u ∈ Λ', ∀ (e : Fin F.c) v,
      (F'.pic u).tipHeight e v = (F.pic u).tipHeight e v := by
    intro u hu e v
    show (if F.up e then hi e u - v ^ 2 else lo e u + v ^ 2) =
      if F.up e then F.hi e u - v ^ 2 else F.lo e u + v ^ 2
    rw [hlo u hu, hhi u hu]
  obtain ⟨f, δ, hδ, hf, hsep1, hsep2⟩ := h.tips
  refine ⟨fun u hu e => ?_, h.up_succ, fun u hu e he => ?_, fun u hu e he => ?_,
    fun e => ((h.smooth_lo e).mono hΛ).congr fun u hu => hlo u hu e,
    fun e => ((h.smooth_hi e).mono hΛ).congr fun u hu => hhi u hu e,
    fun e => (h.smooth e).mono ?_, fun u hu e g t heg he hg =>
      h.pos_ne u (hΛ hu) e g t heg (halive u hu e t he) (halive u hu g t hg),
    f, δ, hδ, fun e => ⟨(hf e).1.mono (prod_mono hΛ subset_rfl), fun u hu => ?_⟩,
    fun u hu e g hge hge' hg => ?_, fun u hu e e' hee hlev => hsep2 u (hΛ hu) e e' hee
      ((hlevel u hu e).symm.trans (hlev.trans (hlevel u hu e')))⟩
  · show lo e u < hi e u
    rw [hlo u hu, hhi u hu]
    exact h.lo_lt_hi u (hΛ hu) e
  · show hi _ u = hi e u
    rw [hhi u hu, hhi u hu]
    exact h.hi_succ u (hΛ hu) e he
  · show lo _ u = lo e u
    rw [hlo u hu, hlo u hu]
    exact h.lo_succ u (hΛ hu) e he
  · rintro p ⟨hp, h1, h2⟩
    exact ⟨hΛ hp, (hlo _ hp e).symm.trans_lt h1, h2.trans_eq (hhi _ hp e)⟩
  · obtain ⟨h1, h2, h3⟩ := (hf e).2 u (hΛ hu)
    refine ⟨h1, ?_, fun v hv => ?_⟩
    · show δ ^ 2 < hi e u - lo e u
      rwa [hlo u hu, hhi u hu]
    · have hv' := hheight u hu e v
      exact ⟨(congrArg (F.pos e u) hv').trans (h3 v hv).1,
        (congrArg (F.pos (finRotate F.c e) u) hv').trans (h3 v hv).2⟩
  · have hl := hlevel u hu e
    have hg' := halive u hu g _ hg
    exact fun h0 => hsep1 u (hΛ hu) e g hge hge' ⟨hg'.1.trans_eq hl, hl.symm.trans_lt hg'.2⟩
      ((congrArg (F.pos g u) hl).symm.trans h0)

/-- Critical parameters that are near those of a family of knots with common critical parameters
are these. -/
theorem eq_of_forall_lt {h : ℝ → ℝ} {c : ℕ} {s σ : Fin (c + 1) → ℝ} (hσ : StrictMono σ)
    (hσl : σ (Fin.last c) = σ 0 + 2 * Real.pi)
    (hσc : ∀ x, deriv h x = 0 ↔ ∃ (e : Fin c) (k : ℤ), x = σ e.castSucc + k * (2 * Real.pi))
    (hsl : s (Fin.last c) = s 0 + 2 * Real.pi) (hs : ∀ j, deriv h (s j) = 0)
    (h1 : ∀ e : Fin c, s e.castSucc < σ e.succ) (h2 : ∀ e : Fin c, σ e.castSucc < s e.succ)
    (j : Fin (c + 1)) : σ j = s j := by
  have hA : ∀ e : Fin c, s e.castSucc ≤ σ e.castSucc := fun e => by
    by_contra hlt
    exact PeriodicArcs.deriv_ne_zero_of_mem_Ioo hσ hσl hσc e ⟨not_le.1 hlt, h1 e⟩ (hs _)
  have hB : ∀ e : Fin c, σ e.succ ≤ s e.succ := fun e => by
    by_contra hlt
    exact PeriodicArcs.deriv_ne_zero_of_mem_Ioo hσ hσl hσc e ⟨h2 e, not_le.1 hlt⟩ (hs _)
  cases c with
  | zero =>
    have h0 : s (Fin.last 0) = s 0 := rfl
    rw [h0] at hsl
    linarith [Real.pi_pos]
  | succ n =>
    have hA0 : s 0 ≤ σ 0 := hA 0
    have hBl : σ (Fin.last (n + 1)) ≤ s (Fin.last (n + 1)) := hB (Fin.last n)
    refine le_antisymm ?_ ?_
    · cases j using Fin.cases with
      | zero => linarith
      | succ e => exact hB e
    · cases j using Fin.lastCases with
      | last => linarith
      | cast e => exact hA e

/-- Where the height component of the framing and its derivative vanish, a critical point of the
height of a framed knot is one of each of its copies along the framing. -/
theorem deriv_shift_apply_two_eq_zero (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) {x : ℝ}
    (hx : deriv (K.toLink.height 0) x = 0) (h0 : K.framing 0 x 2 = 0)
    (h1 : deriv (fun y => K.framing 0 y 2) x = 0) (a : ℝ) :
    deriv (fun y => K.shift 0 a y 2) x = 0 := by
  have hK : HasDerivAt (K.toLink.height 0) 0 x :=
    hx ▸ ((K.toLink.contDiff_height 0).differentiable (by simp) x).hasDerivAt
  have hproj : ContDiff ℝ ∞ fun y => K.framing 0 y 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      (K.contDiff_framing 0)
  have hv : HasDerivAt (fun y => K.framing 0 y 2) 0 x :=
    h1 ▸ (hproj.differentiable (by simp) x).hasDerivAt
  have hn : DifferentiableAt ℝ (fun y => a / ‖K.framing 0 y‖) x :=
    ((contDiff_const.div ((K.contDiff_framing 0).norm ℝ fun y => K.framing_ne_zero 0 y)
      fun y => norm_ne_zero_iff.2 (K.framing_ne_zero 0 y)).differentiable (by simp : ∞ ≠ 0)) x
  have h := hK.add (hn.hasDerivAt.mul hv)
  simp only [h0, mul_zero, add_zero] at h
  exact h.deriv

/-- A smooth function with small values that is the identity near zero. -/
theorem exists_small_identity {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ u, |φ u| ≤ ε) ∧ ∀ u, |u| < ε / 2 → φ u = u := by
  let f : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  refine ⟨fun u => u * f u, contDiff_id.mul f.contDiff, fun u => ?_, fun u hu => ?_⟩
  · show |u * f u| ≤ ε
    rcases lt_or_ge |u| ε with h | h
    · rw [abs_mul, abs_of_nonneg f.nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg u) f.le_one).trans h.le
    · rw [f.zero_of_le_dist (by simpa [Real.dist_eq] using h), mul_zero, abs_zero]
      exact hε.le
  · show u * f u = u
    rw [f.one_of_mem_closedBall (by simpa [Real.dist_eq] using hu.le), mul_one]

/-- **The push-offs of a framed Morse knot form a push family** if its framing is horizontal to
first order at the critical points of the height. -/
theorem exists_isPushFamily (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (hM : K.toLink.IsMorse)
    (hK : ∀ x, deriv (K.toLink.height 0) x = 0 →
      K.framing 0 x 2 = 0 ∧ deriv (fun y => K.framing 0 y 2) x = 0) :
    ∃ (G : ℝ → Knot3) (c : ℕ) (s : Fin (c + 1) → ℝ) (up : Fin c → Bool) (ξ : Fin c → ℝ → ℝ → ℝ)
      (δ : ℝ), IsPushFamily K G s up ξ δ := by
  obtain ⟨ε₀, hε₀, hinj, hder⟩ := K.exists_pos_shift_band
  obtain ⟨φ, hφ, hφε, hφu⟩ := exists_small_identity hε₀
  set G : ℝ → Knot3 := fun u => Knot.Link.ofContDiff (fun _ => K.shift 0 (φ u))
    (fun _ => K.contDiff_shift 0 _) (fun _ => K.periodic_shift 0 _)
    (fun _ t => hder 0 t _ (hφε u))
    (fun i j x y h => ⟨Subsingleton.elim i j, (hinj 0 0 x y _ _ (hφε u) (hφε u) h).2.2⟩) with hGdef
  have hGs : ∀ u, |u| < ε₀ / 2 → ∀ x, G u 0 x = K.shift 0 u x := fun u hu x => by
    show K.shift 0 (φ u) x = _
    rw [hφu u hu]
  have hG0 : G 0 = K.toLink := Knot.Link.ext fun i t => by
    rw [Subsingleton.elim i 0, hGs 0 (by rw [abs_zero]; exact half_pos hε₀), K.shift_zero]
  have hG : IsSmoothFamily G :=
    (K.contDiff_shift_prod 0).comp ((hφ.comp contDiff_fst).prodMk contDiff_snd)
  obtain ⟨c, s, hs, hlast, hcrit⟩ := ParametricMorse.exists_sorted_critical
    (IsArcData.contDiff_two G 0) ((G 0).periodic_height 0) (hG0 ▸ hM 0)
  obtain ⟨σ, up, ξ, ε, hε, hσ0, hD, hL⟩ := exists_isArcData_of_critical hG (hG0 ▸ hM) hs hlast hcrit
  rw [zero_sub, zero_add] at hD hL
  have hsc : ∀ j, deriv (K.toLink.height 0) (s j) = 0 := fun j => by
    rw [← hG0, hcrit]
    cases j using Fin.lastCases with
    | last =>
      cases c with
      | zero =>
        have h0 : s (Fin.last 0) = s 0 := rfl
        rw [h0] at hlast
        linarith [Real.pi_pos]
      | succ n => exact ⟨0, 1, by simpa using hlast⟩
    | cast e => exact ⟨e, 0, by simp⟩
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ e : Fin c,
      s e.castSucc < σ e.succ u ∧ σ e.castSucc u < s e.succ := by
    refine Filter.eventually_all.2 fun e => ?_
    have hlt : s e.castSucc < s e.succ := hs Fin.castSucc_lt_succ
    exact ((hD.contDiff_σ e.succ).continuous.continuousAt.eventually_const_lt
      (by rwa [hσ0])).and ((hD.contDiff_σ e.castSucc).continuous.continuousAt.eventually_lt_const
      (by rwa [hσ0]))
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨δ, hδ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε₀ / 2 ∧ δ ≤ ε ∧ δ ≤ ε₂ :=
    ⟨min (ε₀ / 2) (min ε ε₂), lt_min (half_pos hε₀) (lt_min hε hε₂), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hΛ : Ioo (-δ) δ ⊆ Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hδ1) hδ1
  have hshift : ∀ u ∈ Ioo (-δ) δ, ∀ x, G u 0 x = K.shift 0 u x := fun u hu =>
    hGs u ((abs_lt.2 hu).trans_le hδ0)
  have hheight : ∀ u ∈ Ioo (-δ) δ, (G u).height 0 = fun x => K.shift 0 u x 2 := fun u hu =>
    funext fun x => congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) (hshift u hu x)
  have hσ : ∀ u ∈ Ioo (-δ) δ, ∀ j, σ j u = s j := fun u hu => by
    have hb := hball (y := u) (by rw [Real.dist_eq, sub_zero]; exact (abs_lt.2 hu).trans_le hδ2)
    exact eq_of_forall_lt (hD.strictMono u (hΛ hu)) (hD.last u (hΛ hu)) (hD.crit u (hΛ hu)) hlast
      (fun j => by
        rw [hheight u hu]
        exact deriv_shift_apply_two_eq_zero K (hsc j) (hK _ (hsc j)).1 (hK _ (hsc j)).2 u)
      (fun e => (hb e).1) fun e => (hb e).2
  have hD' : IsArcData G (fun j _ => s j) up ξ (Ioo (-δ) δ) := by
    refine ⟨hG, fun _ => contDiff_const, fun _ _ => hs, fun _ _ => hlast, fun u hu x => ?_,
      fun u hu => hD.nondeg u (hΛ hu), fun u hu e => ?_, fun e u hu x hx => ?_,
      fun e u hu t h1 h2 => ?_, fun e => ?_⟩
    · rw [hD.crit u (hΛ hu)]
      simp only [hσ u hu]
    · rw [hD.up_iff u (hΛ hu), hσ u hu, hσ u hu]
    · refine hD.inv_left e u (hΛ hu) x ?_
      rwa [hσ u hu, hσ u hu]
    · have h := hD.inv_mem e u (hΛ hu) t
      rw [hσ u hu, hσ u hu] at h
      exact h h1 h2
    · refine (hD.contDiffOn_ξ e).mono ?_
      rintro p ⟨hp, h1, h2⟩
      refine ⟨hΛ hp, ?_, ?_⟩
      · rwa [hσ _ hp, hσ _ hp]
      · rwa [hσ _ hp, hσ _ hp]
  refine ⟨G, c, s, up, ξ, δ, hδ, hG0, hshift, fun u hu hu0 x y h => ?_, hD', ?_, fun u hu j => ?_,
    fun j => (hK _ (hsc j)).1, fun j => (hK _ (hsc j)).2⟩
  · rw [hG0, hshift u hu] at h
    have h0 : K.shift 0 0 x = K.shift 0 u y := by rw [K.shift_zero]; exact h
    have hu' := (abs_lt.2 hu).le.trans hδ0
    exact hu0 (hinj 0 0 x y 0 u (by rw [abs_zero]; exact hε₀.le) (by linarith) h0).2.1.symm
  · refine isMorseLikeOn_congr hL hΛ (fun u hu e => ?_) fun u hu e => ?_
    all_goals simp only [arcFamily, hσ u hu]
  · rw [hheight u hu]
    show K.toFun 0 (s j) 2 + (u / ‖K.framing 0 (s j)‖) * K.framing 0 (s j) 2 = K.toFun 0 (s j) 2
    rw [(hK _ (hsc j)).1, mul_zero, add_zero]

/-- **The linking number of a knot and its push-off.**  The knot and each copy of the push family
are the components of a link, and their linking number is the self-linking number. -/
theorem IsPushFamily.exists_linkingNumber_eq {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {G : ℝ → Knot3} {c : ℕ} {s : Fin (c + 1) → ℝ} {up : Fin c → Bool} {ξ : Fin c → ℝ → ℝ → ℝ}
    {δ : ℝ} (h : IsPushFamily K G s up ξ δ) {w : ℤ} (hw : K.IsSelfLinkingNumber w) {u : ℝ}
    (hu : u ∈ Ioo 0 δ) :
    ∃ P : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      P 0 = G 0 0 ∧ P 1 = G u 0 ∧ P.linkingNumber 0 1 = w := by
  have hΛ : ∀ a ∈ Ioc 0 u, a ∈ Ioo (-δ) δ := fun a ha =>
    ⟨by linarith [ha.1, h.pos], ha.2.trans_lt hu.2⟩
  have huΛ := hΛ u ⟨hu.1, le_rfl⟩
  have hne : ∀ x y, G 0 0 x ≠ G u 0 y := h.disjoint u huΛ hu.1.ne'
  obtain ⟨P, hP0, hP1⟩ : ∃ P : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      P 0 = G 0 0 ∧ P 1 = G u 0 := by
    refine ⟨Knot.Link.ofContDiff ![G 0 0, G u 0] (fun i => ?_) (fun i => ?_) (fun i t => ?_)
      fun i j x y hxy => ?_, rfl, rfl⟩
    · fin_cases i
      exacts [(G 0).contDiff 0, (G u).contDiff 0]
    · fin_cases i
      exacts [(G 0).periodic 0, (G u).periodic 0]
    · fin_cases i
      exacts [(G 0).deriv_ne_zero 0 t, (G u).deriv_ne_zero 0 t]
    · fin_cases i <;> fin_cases j
      · exact ⟨rfl, ((G 0).injective (i := 0) (j := 0) hxy).2⟩
      · exact absurd hxy (hne x y)
      · exact absurd hxy.symm (hne y x)
      · exact ⟨rfl, ((G u).injective (i := 0) (j := 0) hxy).2⟩
  obtain ⟨k, ⟨ε₁, hε₁, h1⟩, h2⟩ := K.exists_int_forall_linkingIntegral_shift
  obtain ⟨ε₂, hε₂, h3⟩ := hw
  have hk : k 0 = w := by
    have hpos := lt_min hε₁ hε₂
    obtain ⟨Q, hQ0, hQ1, hQ⟩ := h3 _ hpos (min_le_right _ _)
    rw [← hQ]
    refine (Q.linkingNumber_eq_of_linkingIntegral_eq (by decide) ?_).symm
    rw [hQ0, hQ1]
    exact h1 _ hpos (min_le_left _ _) 0
  refine ⟨P, hP0, hP1, P.linkingNumber_eq_of_linkingIntegral_eq (by decide) ?_⟩
  have e1 : G u 0 = K.shift 0 u := funext (h.apply_eq u huΛ)
  rw [hP0, hP1, h.zero, e1, ← hk]
  refine h2 0 u hu.1 fun a ha x y hxy => h.disjoint a (hΛ a ha) ha.1.ne' x y ?_
  rw [h.zero, h.apply_eq a (hΛ a ha)]
  exact hxy

end Kontsevich.FramedLimit

end

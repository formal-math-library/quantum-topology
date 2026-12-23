/-
The push-offs of a framed knot near the knot: a smooth family of knots with constant critical
parameters of the height.
-/
import Canon.Knot.FramedPushoff
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Analysis.NormalBand
import Canon.Lemmas.Kontsevich.Invariance.PictureFamilyOfKnots
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The push-offs of a framed knot near the knot

The copies `K_u` of a framed knot `K` in `ℝ³`, at a small distance `u` along the framing, form a
smooth family of knots that starts at `K`.  If `K` is in Morse position and the framing is
horizontal near the critical points of the height, then all these copies have the critical
parameters of `K`, at the heights of `K`, and near the critical parameters the height is the same
on all copies.  So the copies are cut into arcs at the same parameters.

## Main definitions

* `Kontsevich.Pushoff.IsArcs`: the copies of a framed knot, cut at the critical points of the
  height.

## Main results

* `Kontsevich.Pushoff.exists_smoothFamily`: the copies form a smooth family of knots.
* `Kontsevich.Pushoff.exists_isArcs`: they are cut at common critical parameters.
-/

open scoped ContDiff Topology Manifold
open Set Filter

noncomputable section

namespace Kontsevich.Pushoff

open Invariance

/-- The copies of a framed knot at the distances `u` near `0` form a smooth family of knots, and
their points are different for different distances and different parameters modulo `2π`. -/
theorem exists_smoothFamily (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (G : ℝ → Knot3) (ε : ℝ), 0 < ε ∧ IsSmoothFamily G ∧
      (∀ u ∈ Ioo (-ε) ε, ∀ x, G u 0 x = K.shiftPoint u x) ∧
      ∀ u ∈ Ioo (-ε) ε, ∀ v ∈ Ioo (-ε) ε, ∀ x y, G u 0 x = G v 0 y →
        u = v ∧ ∃ k : ℤ, x - y = k * (2 * Real.pi) := by
  -- the unit vectors of the framing
  set ν : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t => ‖K.framing i t‖⁻¹ • K.framing i t
    with hν
  have hνs : ∀ i, ContDiff ℝ ∞ (ν i) := fun i =>
    ((((K.contDiff_framing i).norm ℝ fun t => K.framing_ne_zero i t)).inv
      fun t => norm_ne_zero_iff.2 (K.framing_ne_zero i t)).smul (K.contDiff_framing i)
  have hνp : ∀ i, Function.Periodic (ν i) (2 * Real.pi) := fun i t => by
    simp only [hν, K.periodic_framing i t]
  have hνt : ∀ i t (c : ℝ), ν i t ≠ c • deriv (K.toFun i) t := fun i t c h =>
    K.not_tangent i t (‖K.framing i t‖ * c) (by
      have hne : ‖K.framing i t‖ ≠ 0 := norm_ne_zero_iff.2 (K.framing_ne_zero i t)
      have h' := congrArg (fun x => ‖K.framing i t‖ • x) h
      simpa only [hν, smul_smul, mul_inv_cancel₀ hne, one_smul] using h')
  have hshift : ∀ u x, K.shiftPoint u x = K.toFun 0 x + u • ν 0 x := fun u x => by
    simp only [Knot.FramedLink.shiftPoint, hν, smul_smul, div_eq_mul_inv]
  obtain ⟨ε, hε, hinj, hind⟩ := NormalBand.exists_pos_band (c := K.toFun) (v := ν)
    Real.two_pi_pos (fun i => (K.toLink.contDiff i).of_le (by exact_mod_cast le_top))
    (fun i => (hνs i).of_le (by exact_mod_cast le_top)) (fun i => K.toLink.periodic i) hνp
    (fun i j s t h => K.toLink.injective h)
    (fun i t => (LinearIndependent.pair_iff' (K.toLink.deriv_ne_zero i t)).2
      fun a h => hνt i t a h.symm)
  -- a smooth function with small values that is the identity near zero
  let b : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hb : ∀ u, |u * b u| ≤ ε := by
    intro u
    rw [abs_mul, abs_of_nonneg b.nonneg]
    rcases lt_or_ge |u| ε with h | h
    · exact (mul_le_of_le_one_right (abs_nonneg u) b.le_one).trans h.le
    · rw [b.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero]), mul_zero]
      exact hε.le
  have hbs : ContDiff ℝ ∞ fun u : ℝ => u * b u := contDiff_id.mul b.contDiff
  have hb1 : ∀ u ∈ Ioo (-(ε / 2)) (ε / 2), u * b u = u := by
    intro u hu
    rw [b.one_of_mem_closedBall, mul_one]
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact (abs_lt.2 hu).le
  have hcurve : ∀ u : ℝ, ContDiff ℝ ∞ fun t => K.toFun 0 t + (u * b u) • ν 0 t := fun u =>
    (K.toLink.contDiff 0).add ((hνs 0).const_smul _)
  let G : ℝ → Knot3 := fun u => Knot.Link.ofContDiff
    (fun _ t => K.toFun 0 t + (u * b u) • ν 0 t) (fun _ => hcurve u)
    (fun _ t => by
      change K.toFun 0 (t + 2 * Real.pi) + (u * b u) • ν 0 (t + 2 * Real.pi) = _
      rw [hνp 0 t, show K.toFun 0 (t + 2 * Real.pi) = K.toFun 0 t from K.toLink.periodic 0 t])
    (fun _ t => by
      have h1 : HasDerivAt (fun t => K.toFun 0 t + (u * b u) • ν 0 t)
          (deriv (K.toFun 0) t + (u * b u) • deriv (ν 0) t) t :=
        (((K.toLink.contDiff 0).differentiable (by simp)) t).hasDerivAt.add
          ((((hνs 0).differentiable (by simp)) t).hasDerivAt.const_smul (u * b u))
      rw [h1.deriv]
      simpa using (hind 0 t (u * b u) (hb u)).ne_zero 0)
    (fun i j s t h => ⟨Subsingleton.elim i j,
      (hinj 0 0 s t (u * b u) (u * b u) (hb u) (hb u) h).2.2⟩)
  have hG : ∀ u ∈ Ioo (-(ε / 2)) (ε / 2), ∀ x, G u 0 x = K.toFun 0 x + u • ν 0 x := by
    intro u hu x
    change K.toFun 0 x + (u * b u) • ν 0 x = _
    rw [hb1 u hu]
  refine ⟨G, ε / 2, half_pos hε, ?_, fun u hu x => ?_, fun u hu v hv x y h => ?_⟩
  · exact ((K.toLink.contDiff 0).comp contDiff_snd).add
      ((hbs.comp contDiff_fst).smul ((hνs 0).comp contDiff_snd))
  · rw [hG u hu, hshift]
  · rw [hG u hu, hG v hv] at h
    have hle : ∀ w ∈ Ioo (-(ε / 2)) (ε / 2), |w| ≤ ε := fun w hw =>
      (abs_lt.2 hw).le.trans (half_le_self hε.le)
    exact (hinj 0 0 x y u v (hle u hu) (hle v hv) h).2

/-- The properties of the family of pictures of a family of Morse knots hold over a smaller set of
times, also for a family whose intervals of heights agree with the given ones over this set
only. -/
theorem isMorseLikeOn_congr {c : ℕ} {up : Fin c → Bool} {lo hi lo' hi' : Fin c → ℝ → ℝ}
    {pos : Fin c → ℝ → ℝ → ℂ} {Λ Λ' : Set ℝ}
    (h : (PictureFamily.mk c up lo hi pos).IsMorseLikeOn Λ) (hΛ : Λ' ⊆ Λ)
    (hlo : ∀ u ∈ Λ', ∀ e, lo' e u = lo e u) (hhi : ∀ u ∈ Λ', ∀ e, hi' e u = hi e u) :
    (PictureFamily.mk c up lo' hi' pos).IsMorseLikeOn Λ' := by
  have hal : ∀ u ∈ Λ', ∀ (e : Fin c) t, ((PictureFamily.mk c up lo' hi' pos).pic u).Alive e t ↔
      ((PictureFamily.mk c up lo hi pos).pic u).Alive e t := fun u hu e t => by
    change lo' e u < t ∧ t < hi' e u ↔ lo e u < t ∧ t < hi e u
    rw [hlo u hu, hhi u hu]
  have hlev : ∀ u ∈ Λ', ∀ e : Fin c, ((PictureFamily.mk c up lo' hi' pos).pic u).tipLevel e =
      ((PictureFamily.mk c up lo hi pos).pic u).tipLevel e := fun u hu e => by
    change (if up e then hi' e u else lo' e u) = if up e then hi e u else lo e u
    rw [hlo u hu, hhi u hu]
  have hhei : ∀ u ∈ Λ', ∀ (e : Fin c) v,
      ((PictureFamily.mk c up lo' hi' pos).pic u).tipHeight e v =
        ((PictureFamily.mk c up lo hi pos).pic u).tipHeight e v := fun u hu e v => by
    change (if up e then hi' e u - v ^ 2 else lo' e u + v ^ 2) =
      if up e then hi e u - v ^ 2 else lo e u + v ^ 2
    rw [hlo u hu, hhi u hu]
  obtain ⟨f, δ, hδ, hf, h1, h2⟩ := h.tips
  refine ⟨fun u hu e => ?_, h.up_succ, fun u hu e he => ?_, fun u hu e he => ?_,
    fun e => ((h.smooth_lo e).mono hΛ).congr fun u hu => hlo u hu e,
    fun e => ((h.smooth_hi e).mono hΛ).congr fun u hu => hhi u hu e,
    fun e => (h.smooth e).mono fun p hp => ⟨hΛ hp.1, (hal _ hp.1 e _).1 hp.2⟩,
    fun u hu e f t hef he hf => h.pos_ne u (hΛ hu) e f t hef ((hal u hu e t).1 he)
      ((hal u hu f t).1 hf),
    f, δ, hδ, fun e => ⟨(hf e).1.mono (prod_mono hΛ Subset.rfl), fun u hu =>
      ⟨((hf e).2 u (hΛ hu)).1, ?_, fun v hv => ?_⟩⟩, fun u hu e g h3 h4 h5 => ?_,
    fun u hu e e' h3 h4 => h2 u (hΛ hu) e e' h3 ?_⟩
  · change lo' e u < hi' e u
    rw [hlo u hu, hhi u hu]
    exact h.lo_lt_hi u (hΛ hu) e
  · change hi' _ u = hi' e u
    rw [hhi u hu, hhi u hu]
    exact h.hi_succ u (hΛ hu) e he
  · change lo' _ u = lo' e u
    rw [hlo u hu, hlo u hu]
    exact h.lo_succ u (hΛ hu) e he
  · change δ ^ 2 < hi' e u - lo' e u
    rw [hlo u hu, hhi u hu]
    exact ((hf e).2 u (hΛ hu)).2.1
  · rw [hhei u hu]
    exact ((hf e).2 u (hΛ hu)).2.2 v hv
  · rw [hlev u hu] at h5 ⊢
    exact h1 u (hΛ hu) e g h3 h4 ((hal u hu g _).1 h5)
  · exact (hlev u hu e).symm.trans (h4.trans (hlev u hu e'))

/-- The family of pictures cut out of a family of knots by constant parameters. -/
abbrev family (G : ℝ → Knot3) {c : ℕ} (s : Fin (c + 1) → ℝ) (up : Fin c → Bool)
    (ξ : Fin c → ℝ → ℝ → ℝ) : PictureFamily :=
  arcFamily G (fun j _ => s j) up ξ

/-- The copies `G u` of the framed knot `K` in `ℝ³` at the distances `|u| < ε` along the framing,
cut into arcs at the critical parameters `s 0 < s 1 < ⋯ < s c = s 0 + 2π` of the height.  These are
the same for all copies, and near them all copies have the same height. -/
structure IsArcs (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (G : ℝ → Knot3) {c : ℕ}
    (s : Fin (c + 1) → ℝ) (up : Fin c → Bool) (ξ : Fin c → ℝ → ℝ → ℝ) (ε η : ℝ) : Prop where
  /-- The distances are those smaller than a positive number. -/
  pos : 0 < ε
  /-- The width of the neighbourhoods of the critical parameters is positive. -/
  eta_pos : 0 < η
  /-- The arcs between the critical parameters, and the inverses `ξ` of the height on them. -/
  arcs : IsArcData G (fun j _ => s j) up ξ (Ioo (-ε) ε)
  /-- The pictures of the copies are a family of pictures of Morse knots. -/
  morse : (family G s up ξ).IsMorseLikeOn (Ioo (-ε) ε)
  /-- The knots are the copies of the framed knot. -/
  apply : ∀ u ∈ Ioo (-ε) ε, ∀ x, G u 0 x = K.shiftPoint u x
  /-- Points of the copies at different distances or different parameters are different. -/
  band : ∀ u ∈ Ioo (-ε) ε, ∀ v ∈ Ioo (-ε) ε, ∀ x y, G u 0 x = G v 0 y →
    u = v ∧ ∃ k : ℤ, x - y = k * (2 * Real.pi)
  /-- Near the critical parameters all copies have the same height. -/
  height_eq : ∀ u ∈ Ioo (-ε) ε, ∀ j, ∀ x ∈ Ioo (s j - η) (s j + η),
    (G u).height 0 x = (G 0).height 0 x

/-- A number near one of the cut points of a family of increasing sequences of cut points is the
cut point, if it is critical for a function whose critical points are the cut points. -/
theorem eq_of_deriv_eq_zero {h : ℝ → ℝ} {c : ℕ} {s σ : Fin (c + 1) → ℝ} (hσ : StrictMono σ)
    (hlast : σ (Fin.last c) = σ 0 + 2 * Real.pi) (hslast : s (Fin.last c) = s 0 + 2 * Real.pi)
    (hcrit : ∀ x, deriv h x = 0 ↔ ∃ (e : Fin c) (k : ℤ), x = σ e.castSucc + k * (2 * Real.pi))
    (h0 : ∀ j, deriv h (s j) = 0) (h1 : ∀ e : Fin c, s e.castSucc < σ e.succ)
    (h2 : ∀ e : Fin c, σ e.castSucc < s e.succ) : σ = s := by
  have h3 : ∀ e : Fin c, s e.castSucc ≤ σ e.castSucc := fun e => not_lt.1 fun hlt =>
    PeriodicArcs.deriv_ne_zero_of_mem_Ioo hσ hlast hcrit e ⟨hlt, h1 e⟩ (h0 _)
  have h4 : ∀ e : Fin c, σ e.succ ≤ s e.succ := fun e => not_lt.1 fun hlt =>
    PeriodicArcs.deriv_ne_zero_of_mem_Ioo hσ hlast hcrit e ⟨h2 e, hlt⟩ (h0 _)
  cases c with
  | zero =>
    have h5 : (Fin.last 0 : Fin (0 + 1)) = 0 := rfl
    rw [h5] at hlast
    linarith [Real.pi_pos]
  | succ n =>
    have h5 : s 0 ≤ σ 0 := h3 0
    have h6 : σ (Fin.last (n + 1)) ≤ s (Fin.last (n + 1)) := h4 (Fin.last n)
    funext j
    refine le_antisymm ?_ ?_
    · refine Fin.cases ?_ (fun e => h4 e) j
      linarith
    · refine Fin.lastCases ?_ (fun e => h3 e) j
      linarith

/-- **The push-offs of a framed knot are cut at common critical parameters.**  Let `K` be a framed
knot in Morse position whose framing is horizontal near the critical points of the height.  Then
its copies at small distances are cut into arcs at the critical parameters of `K`. -/
theorem exists_isArcs (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (hK : K.toLink.IsMorse)
    (hframing : ∀ s, deriv (fun u => K.toFun 0 u 2) s = 0 → ∀ᶠ u in 𝓝 s, K.framing 0 u 2 = 0) :
    ∃ (G : ℝ → Knot3) (c : ℕ) (s : Fin (c + 1) → ℝ) (up : Fin c → Bool)
      (ξ : Fin c → ℝ → ℝ → ℝ) (ε η : ℝ), IsArcs K G s up ξ ε η := by
  obtain ⟨G, ε₁, hε₁, hG, happ, hband⟩ := exists_smoothFamily K
  have h0 : (0 : ℝ) ∈ Ioo (-ε₁) ε₁ := ⟨neg_lt_zero.2 hε₁, hε₁⟩
  have hG0 : (G 0).height 0 = fun x => K.toFun 0 x 2 := by
    funext x
    change G 0 0 x 2 = _
    rw [happ 0 h0]
    simp [Knot.FramedLink.shiftPoint]
  have hM : (G 0).IsMorse := fun i t => by
    rw [Subsingleton.elim i 0, hG0]
    exact hK 0 t
  obtain ⟨c, s, hs, hlast, hcrit⟩ := ParametricMorse.exists_sorted_critical
    (IsArcData.contDiff_two G 0) ((G 0).periodic_height 0) (hM 0)
  obtain ⟨σ, up, ξ, ε₂, hε₂, hσ0, hD, hF⟩ := exists_isArcData_of_critical hG hM hs hlast hcrit
  rw [zero_sub, zero_add] at hD hF
  -- the critical parameters are critical for the knot, and the framing is horizontal near them
  have hs0 : ∀ j, deriv ((G 0).height 0) (s j) = 0 := by
    intro j
    refine Fin.lastCases ?_ (fun e => ?_) j
    · cases c with
      | zero =>
        have h5 : (Fin.last 0 : Fin (0 + 1)) = 0 := rfl
        rw [h5] at hlast
        linarith [Real.pi_pos]
      | succ n => exact (hcrit _).2 ⟨0, 1, by rw [hlast]; simp⟩
    · exact (hcrit _).2 ⟨e, 0, by simp⟩
  have hη : ∀ j, ∃ η : ℝ, 0 < η ∧ ∀ x ∈ Ioo (s j - η) (s j + η), K.framing 0 x 2 = 0 := by
    intro j
    have h1 := hframing (s j) (by rw [← hG0]; exact hs0 j)
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨η, hη, fun x hx => h2 ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  choose η' hη' hfr using hη
  obtain ⟨η, hη, hηle⟩ := Finite.exists_pos_forall_le hη'
  have hheight : ∀ u ∈ Ioo (-ε₁) ε₁, ∀ j, ∀ x ∈ Ioo (s j - η) (s j + η),
      (G u).height 0 x = (G 0).height 0 x := by
    intro u hu j x hx
    change G u 0 x 2 = _
    rw [happ u hu, hG0]
    have h1 := hfr j x ⟨by linarith [hx.1, hηle j], by linarith [hx.2, hηle j]⟩
    simp [Knot.FramedLink.shiftPoint, h1]
  -- the critical parameters do not move
  have hσ : ∀ᶠ u in 𝓝 (0 : ℝ), (∀ e : Fin c, s e.castSucc < σ e.succ u) ∧
      ∀ e : Fin c, σ e.castSucc u < s e.succ := by
    refine (Filter.eventually_all.2 fun e => ?_).and (Filter.eventually_all.2 fun e => ?_)
    · refine ((hD.contDiff_σ e.succ).continuous.tendsto 0).eventually_const_lt ?_
      rw [hσ0]
      exact hs Fin.castSucc_lt_succ
    · refine ((hD.contDiff_σ e.castSucc).continuous.tendsto 0).eventually_lt_const ?_
      rw [hσ0]
      exact hs Fin.castSucc_lt_succ
  obtain ⟨ε₃, hε₃, hσ3⟩ := Metric.eventually_nhds_iff.1 hσ
  obtain ⟨ε, hε, hle1, hle2, hle3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ :=
    ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hΛ1 : Ioo (-ε) ε ⊆ Ioo (-ε₁) ε₁ := Ioo_subset_Ioo (neg_le_neg hle1) hle1
  have hΛ2 : Ioo (-ε) ε ⊆ Ioo (-ε₂) ε₂ := Ioo_subset_Ioo (neg_le_neg hle2) hle2
  have hσs : ∀ u ∈ Ioo (-ε) ε, (fun j => σ j u) = s := by
    intro u hu
    have h1 := hσ3 (y := u) (by
      rw [Real.dist_eq, sub_zero]
      exact (abs_lt.2 hu).trans_le hle3)
    refine eq_of_deriv_eq_zero (hD.strictMono u (hΛ2 hu)) (hD.last u (hΛ2 hu)) hlast
      (hD.crit u (hΛ2 hu)) (fun j => ?_) h1.1 h1.2
    have h2 : (G u).height 0 =ᶠ[𝓝 (s j)] (G 0).height 0 := by
      filter_upwards [Ioo_mem_nhds (show s j - η < s j by linarith)
        (show s j < s j + η by linarith)] with x hx
      exact hheight u (hΛ1 hu) j x hx
    rw [h2.deriv_eq]
    exact hs0 j
  have hσs' : ∀ u ∈ Ioo (-ε) ε, ∀ j, σ j u = s j := fun u hu j => congrFun (hσs u hu) j
  refine ⟨G, c, s, up, ξ, ε, η, hε, hη, ?_, ?_, fun u hu => happ u (hΛ1 hu),
    fun u hu v hv => hband u (hΛ1 hu) v (hΛ1 hv), fun u hu => hheight u (hΛ1 hu)⟩
  · refine ⟨hG, fun j => contDiff_const, fun _ _ => hs, fun _ _ => hlast, fun u hu x => ?_,
      fun u hu => hD.nondeg u (hΛ2 hu), fun u hu e => ?_, fun e u hu x hx => ?_,
      fun e u hu t h1 h2 => ?_, fun e => (hD.contDiffOn_ξ e).mono fun p hp => ⟨hΛ2 hp.1, ?_⟩⟩
    · rw [hD.crit u (hΛ2 hu)]
      simp only [hσs' u hu]
    · rw [hD.up_iff u (hΛ2 hu), hσs' u hu, hσs' u hu]
    · exact hD.inv_left e u (hΛ2 hu) x (by rwa [hσs' u hu, hσs' u hu])
    · have h3 := hD.inv_mem e u (hΛ2 hu) t
      rw [hσs' u hu, hσs' u hu] at h3
      exact h3 h1 h2
    · rw [hσs' _ hp.1, hσs' _ hp.1]
      exact hp.2
  · refine isMorseLikeOn_congr hF hΛ2 (fun u hu e => ?_) fun u hu e => ?_
    · rw [hσs' u hu, hσs' u hu]
    · rw [hσs' u hu, hσs' u hu]

namespace IsArcs

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {G : ℝ → Knot3} {c : ℕ}
  {s : Fin (c + 1) → ℝ} {up : Fin c → Bool} {ξ : Fin c → ℝ → ℝ → ℝ} {ε η : ℝ}

/-- The distance `0` is one of the distances. -/
theorem zero_mem (h : IsArcs K G s up ξ ε η) : (0 : ℝ) ∈ Ioo (-ε) ε :=
  ⟨neg_lt_zero.2 h.pos, h.pos⟩

/-- The copy at the distance `0` is the knot itself. -/
theorem apply_zero (h : IsArcs K G s up ξ ε η) : G 0 = K.toLink := by
  refine Knot.Link.ext fun i x => ?_
  rw [Subsingleton.elim i 0, h.apply 0 h.zero_mem]
  simp [Knot.FramedLink.shiftPoint]

/-- All copies have the same height at the critical parameters. -/
theorem height_critical (h : IsArcs K G s up ξ ε η) {u : ℝ} (hu : u ∈ Ioo (-ε) ε)
    (j : Fin (c + 1)) : (G u).height 0 (s j) = (G 0).height 0 (s j) :=
  h.height_eq u hu j _ ⟨by linarith [h.eta_pos], by linarith [h.eta_pos]⟩

/-- The lower ends of the intervals of heights are the same for all copies. -/
theorem lo_eq (h : IsArcs K G s up ξ ε η) {u : ℝ} (hu : u ∈ Ioo (-ε) ε) (e : Fin c) :
    (family G s up ξ).lo e u = (family G s up ξ).lo e 0 := by
  change (if up e = true then (G u).height 0 (s e.castSucc) else (G u).height 0 (s e.succ)) =
    if up e = true then (G 0).height 0 (s e.castSucc) else (G 0).height 0 (s e.succ)
  rw [h.height_critical hu, h.height_critical hu]

/-- The upper ends of the intervals of heights are the same for all copies. -/
theorem hi_eq (h : IsArcs K G s up ξ ε η) {u : ℝ} (hu : u ∈ Ioo (-ε) ε) (e : Fin c) :
    (family G s up ξ).hi e u = (family G s up ξ).hi e 0 := by
  change (if up e = true then (G u).height 0 (s e.succ) else (G u).height 0 (s e.castSucc)) =
    if up e = true then (G 0).height 0 (s e.succ) else (G 0).height 0 (s e.castSucc)
  rw [h.height_critical hu, h.height_critical hu]

/-- A copy is presented by the picture of the knot with other positions. -/
theorem presentsBy (h : IsArcs K G s up ξ ε η) {u : ℝ} (hu : u ∈ Ioo (-ε) ε) :
    Picture.PresentsBy { (family G s up ξ).pic 0 with pos := fun e => (family G s up ξ).pos e u }
      (G u) s := by
  have key : ∀ lo hi : Fin c → ℝ, (fun e => (family G s up ξ).lo e u) = lo →
      (fun e => (family G s up ξ).hi e u) = hi →
      Picture.PresentsBy ⟨c, up, lo, hi, fun e => (family G s up ξ).pos e u⟩ (G u) s := by
    rintro _ _ rfl rfl
    exact h.arcs.presentsBy hu
  exact key _ _ (funext (h.lo_eq hu)) (funext (h.hi_eq hu))

/-- At a height of an edge the parameter of its point on a copy is the value of the inverse of the
height. -/
theorem edgeParam_eq (h : IsArcs K G s up ξ ε η) {u : ℝ} (hu : u ∈ Ioo (-ε) ε) {e : Fin c}
    {t : ℝ} (ht : ((family G s up ξ).pic 0).Alive e t) :
    edgeParam (G u) s e t = ξ e u t := by
  have h1 : (family G s up ξ).lo e u < t := (h.lo_eq hu e).trans_lt ht.1
  have h2 : t < (family G s up ξ).hi e u := ht.2.trans_eq (h.hi_eq hu e).symm
  rw [h.arcs.lo_eq hu] at h1
  rw [h.arcs.hi_eq hu] at h2
  obtain ⟨h3, h4⟩ := h.arcs.inv_mem e u hu t h1 h2
  have h5 : ∃ x ∈ Ioo (s e.castSucc) (s e.succ), (G u).height 0 x = t := ⟨_, h3, h4⟩
  have h6 := Function.invFunOn_mem h5
  have h7 := Function.invFunOn_eq h5
  have h8 := h.arcs.inv_left e u hu _ h6
  rw [h7] at h8
  exact h8.symm

end IsArcs

end Kontsevich.Pushoff

end

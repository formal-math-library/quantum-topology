/-
Moves of a three-manifold that keep a function and turn a map to the circle by a known angle.
-/
import Canon.Bridge.Proofs.Waldhausen.LevelPush
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Moves that turn a map to the circle

A move that keeps a function `h` and moves only points of an open set changes a map to the circle by
an angle.  Between two points of a connected piece of the zeros of `h` there is a move, and where
the angles of the map form a connected cover of the piece, the angle at the first point can be
chosen.

## Main definitions

* `FurtherTheorems.ZeroSurgery.IsMoveIn`, `FurtherTheorems.ZeroSurgery.IsTurnIn`

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isTurnIn`: moves between two angles.
* `FurtherTheorems.ZeroSurgery.exists_isMoveIn`: moves between two points.
-/

noncomputable section

open Set Metric Filter Function Topology WaldhausenSphere
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A diffeomorphism that keeps the values of a function and moves only points of a closed part of
an open set. -/
structure IsMoveIn (h : N → ℝ) (O : Set N) (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) : Prop where
  apply_eq : ∀ x, h (Φ x) = h x
  exists_support : ∃ L, IsClosed L ∧ L ⊆ O ∧ ∀ x ∉ L, Φ x = x

/-- A move that turns the values of a map to the circle by the angle `u`. -/
structure IsTurnIn (h : N → ℝ) (φ : N → ℂ) (O : Set N) (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (u : N → ℝ) : Prop
    extends IsMoveIn h O Φ where
  continuousOn : ContinuousOn u {x | 0 ≤ h x}
  eq_zero : ∀ x ∉ O, u x = 0
  turn : ∀ x, 0 ≤ h x → φ (Φ x) = φ x * (Circle.exp (u x) : ℂ)

variable {h : N → ℝ} {φ : N → ℂ} {O O' : Set N} {Φ Ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {u v : N → ℝ}

namespace IsMoveIn

/-- A move fixes the points off the open set. -/
theorem eq_self (hΦ : IsMoveIn h O Φ) {x : N} (hx : x ∉ O) : Φ x = x :=
  let ⟨_, _, hLO, hL⟩ := hΦ.exists_support
  hL x fun h => hx (hLO h)

/-- A move maps the open set to itself. -/
theorem mem_iff (hΦ : IsMoveIn h O Φ) {x : N} : Φ x ∈ O ↔ x ∈ O := by
  refine ⟨fun hx => by_contra fun hn => hn (hΦ.eq_self hn ▸ hx), fun hx => by_contra fun hn => ?_⟩
  exact hn ((Φ.injective (hΦ.eq_self hn)).symm ▸ hx)

/-- A move in an open set is one in every larger open set. -/
theorem mono (hΦ : IsMoveIn h O Φ) (hO : O ⊆ O') : IsMoveIn h O' Φ :=
  let ⟨L, hL, hLO, hLΦ⟩ := hΦ.exists_support
  ⟨hΦ.apply_eq, L, hL, hLO.trans hO, hLΦ⟩

/-- The composition of two moves is a move. -/
theorem trans (hΦ : IsMoveIn h O Φ) (hΨ : IsMoveIn h O Ψ) : IsMoveIn h O (Φ.trans Ψ) := by
  obtain ⟨L, hL, hLO, hLΦ⟩ := hΦ.exists_support
  obtain ⟨K, hK, hKO, hKΨ⟩ := hΨ.exists_support
  refine ⟨fun x => (hΨ.apply_eq _).trans (hΦ.apply_eq x), L ∪ K, hL.union hK, union_subset hLO hKO,
    fun x hx => ?_⟩
  rw [mem_union, not_or] at hx
  rw [Diffeomorph.coe_trans, comp_apply, hLΦ x hx.1, hKΨ x hx.2]

end IsMoveIn

/-- A level move is a move in every open set that contains the closure of its open set. -/
theorem _root_.WaldhausenSphere.IsLevelMove.isMoveIn (hΦ : IsLevelMove h O Φ)
    (hO : closure O ⊆ O') : IsMoveIn h O' Φ :=
  ⟨hΦ.apply_eq, closure O, isClosed_closure, hO,
    fun _ hx => hΦ.eq_self fun h => hx (subset_closure h)⟩

/-- The angles of two turns add up, the second one taken at the new place. -/
theorem IsTurnIn.trans (hΦ : IsTurnIn h φ O Φ u) (hΨ : IsTurnIn h φ O Ψ v) :
    IsTurnIn h φ O (Φ.trans Ψ) fun x => u x + v (Φ x) where
  toIsMoveIn := hΦ.toIsMoveIn.trans hΨ.toIsMoveIn
  continuousOn := hΦ.continuousOn.add (hΨ.continuousOn.comp Φ.continuous.continuousOn
    fun x (hx : 0 ≤ h x) => hx.trans_eq (hΦ.apply_eq x).symm)
  eq_zero x hx := by rw [hΦ.eq_zero x hx, hΦ.eq_self hx, hΨ.eq_zero x hx, add_zero]
  turn x hx := by
    rw [Diffeomorph.coe_trans, comp_apply, hΨ.turn _ (hx.trans_eq (hΦ.apply_eq x).symm),
      hΦ.turn x hx, Circle.exp_add, Circle.coe_mul, mul_assoc]

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- Near a regular zero every zero is moved to every other one. -/
theorem exists_isLevelMove_near (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {x : N} (hx : h x = 0)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ G, IsOpen G ∧ x ∈ G ∧ ∀ y ∈ G, ∀ z ∈ G, h y = 0 → h z = 0 →
      ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, IsLevelMove h O Φ ∧ Φ y = z := by
  obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x v ≠ (0 : ℝ) := by
    by_contra! hall
    exact hreg (ContinuousLinearMap.ext hall)
  obtain ⟨e, hxe, heO, hes, he, he'⟩ :=
    Canon.Chartwise.exists_levelCoordinates hO hh.contMDiffOn hxO hv
  set w := (e x).1
  have hex : e x = (w, 0) := Prod.ext rfl ((hes x hxe).trans hx)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target (e x) (e.map_source hxe)
  have hbox : closedBall w (ε / 2) ×ˢ Icc (-(ε / 2)) (ε / 2) ⊆ e.target := fun p hp => hball (by
    rw [hex, mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_0_eq_abs]
    exact ⟨lt_of_le_of_lt hp.1 (by linarith), lt_of_le_of_lt (abs_le.2 hp.2) (by linarith)⟩)
  refine ⟨e.source ∩ e ⁻¹' ball (e x) (ε / 4), e.isOpen_inter_preimage isOpen_ball,
    ⟨hxe, mem_ball_self (by positivity)⟩, ?_⟩
  have hflat (y : N) (hy : y ∈ e.source ∩ e ⁻¹' ball (e x) (ε / 4)) (hy0 : h y = 0) :
      e y = ((e y).1, 0) ∧ (e y).1 ∈ ball w (ε / 4) := by
    refine ⟨Prod.ext rfl ((hes y hy.1).trans hy0), ?_⟩
    have := hy.2
    rw [mem_preimage, mem_ball, Prod.dist_eq, max_lt_iff] at this
    exact this.1
  intro y hy z hz hy0 hz0
  obtain ⟨hey, hyb⟩ := hflat y hy hy0
  obtain ⟨hez, hzb⟩ := hflat z hz hz0
  set a := (e y).1
  set b := (e z).1
  let χ : ContDiffBump w := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  obtain ⟨ψ, hψ, hψ0, hψl, hψfix, hψγ⟩ := exists_planeFlow (V := fun p => χ p • (b - a))
    (χ.contDiff.smul contDiff_const) (isCompact_closedBall w (ε / 2)) fun p hp => by
      rw [show χ p = 0 from χ.zero_of_le_dist (not_le.1 fun hle => hp hle).le, zero_smul]
  have hmove : ψ 1 a = b := by
    have h1 := hψγ (fun s => a + s • (b - a)) 1 zero_le_one fun s hs => by
      have hs' : a + s • (b - a) ∈ ball w (ε / 4) :=
        (convex_ball w (ε / 4)).add_smul_sub_mem hyb hzb hs
      rw [show χ (a + s • (b - a)) = 1 from χ.one_of_mem_closedBall (ball_subset_closedBall hs'),
        one_smul]
      simpa using ((hasDerivAt_id s).smul_const (b - a)).const_add a
    simpa using h1
  obtain ⟨Φ, hΦ, hΦe, -⟩ := exists_levelMove_of_chart (h := h) (O := O) e.symm he' he
    (isCompact_closedBall w (ε / 2)) (δ := ε / 2) (by positivity) hbox
    (fun p hp => by rw [← hes _ (e.map_target (hbox hp)), e.right_inv (hbox hp)])
    (by rintro _ ⟨p, hp, rfl⟩; exact heO (e.map_target (hbox hp)))
    (ψ := ψ) (ψ' := fun t => ψ (-t)) hψ
    (hψ.comp ((contDiff_fst.neg).prodMk contDiff_snd)) hψ0 hψl
    (fun t p => by simpa using hψl (-t) p) hψfix
  refine ⟨Φ, hΦ, ?_⟩
  have h1 := hΦe a (by rw [← hey]; exact e.map_source hy.1)
  rwa [← hey, e.left_inv hy.1, hmove, ← hez, e.left_inv hz.1] at h1

/-- A move near a point, where the map to the circle hardly changes, turns it by the small angle. -/
theorem exists_isTurnIn_near [RegularSpace N] (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hφ : Continuous φ) (h1 : ∀ x, 0 ≤ h x → ‖φ x‖ = 1) {x : N} (hx : h x = 0)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hO : IsOpen O) (hxO : x ∈ O) (θ : ℝ) :
    ∃ G : Set (N × ℝ), IsOpen G ∧ (x, θ) ∈ G ∧ ∀ p ∈ G, ∀ q ∈ G, h p.1 = 0 → h q.1 = 0 →
      (Circle.exp p.2 : ℂ) = φ p.1 → (Circle.exp q.2 : ℂ) = φ q.1 →
      ∃ Φ u, IsTurnIn h φ O Φ u ∧ Φ p.1 = q.1 ∧ u p.1 = q.2 - p.2 := by
  obtain ⟨t, ht, htc, hts⟩ := exists_mem_nhds_isClosed_subset
    ((hO.inter (isOpen_lt (hφ.sub continuous_const).norm continuous_const)).mem_nhds
      (show x ∈ O ∩ {y | ‖φ y - φ x‖ < 1 / 2} from ⟨hxO, by simp⟩))
  obtain ⟨G, hG, hxG, hmove⟩ := exists_isLevelMove_near hh hx hreg isOpen_interior
    (mem_interior_iff_mem_nhds.2 ht)
  refine ⟨G ×ˢ ball θ 1, hG.prod isOpen_ball, ⟨hxG, mem_ball_self one_pos⟩, ?_⟩
  intro p hp q hq hp0 hq0 hpe hqe
  obtain ⟨Φ, hΦ, hpq⟩ := hmove p.1 hp.1 q.1 hq.1 hp0 hq0
  have hside (y : N) (hy : 0 ≤ h y) : 0 ≤ h (Φ y) := hy.trans_eq (hΦ.apply_eq y).symm
  have hne (y : N) (hy : 0 ≤ h y) : φ y ≠ 0 := fun h0 => by simpa [h0] using h1 y hy
  have hslit (y : N) (hy : 0 ≤ h y) : φ (Φ y) / φ y ∈ Complex.slitPlane := by
    by_cases hyt : y ∈ interior t
    · have h2 : ‖φ y - φ x‖ < 1 / 2 := (hts (interior_subset hyt)).2
      have h3 : ‖φ (Φ y) - φ x‖ < 1 / 2 := (hts (interior_subset (hΦ.mem hyt))).2
      have h4 : ‖φ (Φ y) / φ y - 1‖ < 1 := by
        have h5 := norm_sub_le (φ (Φ y) - φ x) (φ y - φ x)
        rw [sub_sub_sub_cancel_right] at h5
        rw [div_sub_one (hne y hy), norm_div, h1 y hy, div_one]
        linarith
      have := Complex.mem_slitPlane_of_norm_lt_one h4
      rwa [add_sub_cancel] at this
    · rw [hΦ.eq_self hyt, div_self (hne y hy)]
      exact Complex.one_mem_slitPlane
  have hexp (y : N) (hy : 0 ≤ h y) :
      φ (Φ y) = φ y * (Circle.exp (φ (Φ y) / φ y).arg : ℂ) := by
    have h2 := Complex.norm_mul_exp_arg_mul_I (φ (Φ y) / φ y)
    rw [norm_div, h1 y hy, h1 _ (hside y hy), div_one, Complex.ofReal_one, one_mul] at h2
    rw [Circle.coe_exp, h2, mul_div_cancel₀ _ (hne y hy)]
  refine ⟨Φ, fun y => (φ (Φ y) / φ y).arg, ⟨hΦ.isMoveIn ((closure_minimal interior_subset htc).trans
    (hts.trans inter_subset_left)), fun y hy => ?_, fun y hy => ?_, hexp⟩, hpq, ?_⟩
  · exact (Complex.continuousAt_arg (hslit y hy)).comp_continuousWithinAt
      (f := fun y => φ (Φ y) / φ y)
      ((hφ.comp Φ.continuous).continuousWithinAt.div hφ.continuousWithinAt (hne y hy))
  · rw [hΦ.eq_self fun hy' => hy (hts (interior_subset hy')).1]
    rcases eq_or_ne (φ y) 0 with h0 | h0
    · simp [h0]
    · simp [h0]
  · have hA := abs_le.1 (Complex.abs_arg_le_pi (φ (Φ p.1) / φ p.1))
    have h2 := hexp p.1 hp0.ge
    show (φ (Φ p.1) / φ p.1).arg = _
    generalize (φ (Φ p.1) / φ p.1).arg = A at hA h2 ⊢
    rw [hpq, ← hqe, ← hpe, ← Circle.coe_mul, ← Circle.exp_add] at h2
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext h2)
    have hp2 := abs_lt.1 (show |p.2 - θ| < 1 from hp.2)
    have hq2 := abs_lt.1 (show |q.2 - θ| < 1 from hq.2)
    have hpi := Real.two_le_pi
    have hm1 : (m : ℝ) < 1 := by
      by_contra! hle
      nlinarith
    have hm2 : (-1 : ℝ) < m := by
      by_contra! hle
      nlinarith
    have hm0 : m = 0 := le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast hm1))
      (by have : -1 < m := by exact_mod_cast hm2
          omega)
    rw [hm, hm0]
    push_cast
    ring

/-- **Moves between two angles.**  Two zeros with angles of their values in a connected part of the
cover are joined by a move that turns the first value by the difference of the angles. -/
theorem exists_isTurnIn [RegularSpace N] (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hφ : Continuous φ)
    (h1 : ∀ x, 0 ≤ h x → ‖φ x‖ = 1) (hO : IsOpen O) {C : Set (N × ℝ)} (hC : IsPreconnected C)
    (hCO : ∀ p ∈ C, (h p.1 = 0 ∧ p.1 ∈ O) ∧ (Circle.exp p.2 : ℂ) = φ p.1) {p q : N × ℝ}
    (hp : p ∈ C) (hq : q ∈ C) :
    ∃ Φ u, IsTurnIn h φ O Φ u ∧ Φ p.1 = q.1 ∧ u p.1 = q.2 - p.2 := by
  refine hC.induction₂' (fun p q => ∃ Φ u, IsTurnIn h φ O Φ u ∧ Φ p.1 = q.1 ∧ u p.1 = q.2 - p.2)
    (fun p hp => ?_) ?_ hp hq
  · obtain ⟨⟨hp0, hpO⟩, hpe⟩ := hCO p hp
    obtain ⟨G, hG, hpG, hmove⟩ := exists_isTurnIn_near hh hφ h1 hp0 (hreg _ hp0) hO hpO p.2
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hG.mem_nhds hpG), self_mem_nhdsWithin] with q hqG hq
    obtain ⟨⟨hq0, -⟩, hqe⟩ := hCO q hq
    exact ⟨hmove p hpG q hqG hp0 hq0 hpe hqe, hmove q hqG p hpG hq0 hp0 hqe hpe⟩
  · rintro p q r - - - ⟨Φ, u, hΦ, hpq, hu⟩ ⟨Ψ, v, hΨ, hqr, hv⟩
    refine ⟨Φ.trans Ψ, _, hΦ.trans hΨ, ?_, ?_⟩
    · rw [Diffeomorph.coe_trans, comp_apply, hpq, hqr]
    · rw [hpq, hu, hv]
      ring

/-- Two points of a connected piece of the zeros are joined by a move. -/
theorem exists_isMoveIn [RegularSpace N] (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hO : IsOpen O)
    (hE : IsPreconnected ({x | h x = 0} ∩ O)) {x y : N} (hx : x ∈ {x | h x = 0} ∩ O)
    (hy : y ∈ {x | h x = 0} ∩ O) : ∃ Φ, IsMoveIn h O Φ ∧ Φ x = y := by
  obtain ⟨Φ, u, hΦ, hxy, -⟩ := exists_isTurnIn (φ := fun _ => 1) (p := (x, 0)) (q := (y, 0)) hh hreg
    continuous_const (fun _ _ => norm_one) hO (hE.prod (isPreconnected_singleton (x := (0 : ℝ))))
    (fun p hp => ⟨hp.1, by rw [show p.2 = 0 from hp.2]; simp⟩) ⟨hx, rfl⟩ ⟨hy, rfl⟩
  exact ⟨Φ, hΦ.toIsMoveIn, hxy⟩

end FurtherTheorems.ZeroSurgery

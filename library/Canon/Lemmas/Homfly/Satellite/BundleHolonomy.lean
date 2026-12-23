/-
The holonomy of turning bundles.
-/
import Canon.Lemmas.Braid.ConfLoop.BlockReads
import Canon.Lemmas.Braid.ConfLoop.HolonomyCompare
import Canon.Lemmas.Braid.ConfLoop.TorusHolonomy
import Canon.Lemmas.Braid.GammaGroup.Shift
import Canon.Lemmas.Homfly.Annulus.Closure
import Canon.Lemmas.Homfly.Satellite.BundleLoop
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The holonomy of turning bundles

When the bundles of `Homfly.bundleR` rest for half a turn, during which the pattern moves in the
first bundle, and then make their `n / m` turns, the holonomy of a turn is the word of the pattern
on the first slots followed by the torus braid of the evenly spread strands.

## Main results

* `Homfly.exists_freeze`: a change of the angle that rests for half a turn.
* `Homfly.loopClass_bundle_eq`: the class of the bundles is that of the closure of
  `dualGarside (m l) ^ (n l) * β`.
-/

noncomputable section

namespace Homfly

open Set AnnulusLoop
open Braid (IsConfLoop ConfHomotopic strand strandPerm ReadsOn Holonomy BraidGroup)
open Braid.ClosedBraid
open scoped ContDiff

/-- The change of the angle that rests up to `π` and gains a full turn up to `2π`. -/
def freezeAngle (θ : ℝ) : ℝ :=
  2 * Real.pi * Real.smoothTransition ((θ - Real.pi) / Real.pi)

/-- A smooth change of the angle that rests for half of every turn. -/
theorem exists_freeze : ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧
    (∀ θ, Φ (θ + 2 * Real.pi) = Φ θ + 2 * Real.pi) ∧ (∀ θ ∈ Icc 0 Real.pi, Φ θ = 0) ∧
      ∀ θ ∈ Icc Real.pi (2 * Real.pi), Φ θ = freezeAngle θ := by
  have hπ := Real.pi_pos
  have h0 : ∀ θ ≤ Real.pi, freezeAngle θ = 0 := fun θ hθ => by
    rw [freezeAngle, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hπ.le), mul_zero]
  have h1 : ∀ θ, 2 * Real.pi ≤ θ → freezeAngle θ = 2 * Real.pi := fun θ hθ => by
    rw [freezeAngle, Real.smoothTransition.one_of_one_le
      ((one_le_div hπ).2 (by linarith)), mul_one]
  obtain ⟨Φ, hΦ, hs, he⟩ := Braid.exists_reparam_extension
    (φ := freezeAngle)
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)))
    (fun θ hθ => h0 θ (hθ.trans hπ.le)) h1
  refine ⟨Φ, hΦ, hs, fun θ hθ => ?_, fun θ hθ => ?_⟩
  · rw [he θ ⟨hθ.1, by linarith [hθ.2]⟩, h0 θ hθ.2]
  · rcases hθ.2.eq_or_lt with rfl | h
    · have := hs 0
      rw [zero_add] at this
      rw [this, he 0 ⟨le_rfl, Real.two_pi_pos⟩, h0 0 hπ.le, zero_add, h1 _ le_rfl]
    · exact he θ ⟨hπ.le.trans hθ.1, h⟩

/-- The freezing change of the angle is continuous and monotone, from `0` to `2π`. -/
theorem freezeAngle_props : Continuous freezeAngle ∧ Monotone freezeAngle ∧
    freezeAngle Real.pi = 0 ∧ freezeAngle (2 * Real.pi) = 2 * Real.pi := by
  have hπ := Real.pi_pos
  refine ⟨continuous_const.mul (Real.smoothTransition.continuous.comp
    ((continuous_id.sub continuous_const).div_const _)), fun a b hab => ?_, ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone ?_) (by positivity)
    exact div_le_div_of_nonneg_right (by linarith) hπ.le
  · simp [freezeAngle, Real.smoothTransition.zero]
  · rw [freezeAngle, show (2 * Real.pi - Real.pi) / Real.pi = 1 by field_simp; ring,
      Real.smoothTransition.one, mul_one]

variable {m l : ℕ} {n : ℤ} {u : List (Fin (l - 1) × Bool)} {F : Set ℂ}

/-- A slot of the spread bundles gives an angle on the falling arc. -/
theorem spreadAngle_mem {p : ℕ} (hp : 0 < p) {K : ℝ} (h0 : 0 ≤ K) (h1 : K + 1 ≤ p) :
    (Real.pi + 2 * Real.pi * K) / p ∈ Ioo (torusWidth p) (2 * Real.pi - torusWidth p) := by
  have hπ := Real.pi_pos
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have e : torusWidth p * p = Real.pi / 2 := by unfold torusWidth; field_simp
  constructor
  · rw [lt_div_iff₀ hp']; nlinarith
  · rw [div_lt_iff₀ hp']; nlinarith

variable (hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior F)

/-- **The class of the turning bundles.**  With the parameters `a` of the track, `t = 1` and
`s = 1` the bundles have the class of the closure of the torus braid times the pattern. -/
theorem loopClass_bundle_eq (hm : 0 < m) (hmn : IsCoprime (m : ℤ) n) {N : ℕ}
    (hp : m * l = N + 1) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hΦs : ∀ θ, Φ (θ + 2 * Real.pi) = Φ θ + 2 * Real.pi)
    (hΦ0 : ∀ θ ∈ Icc 0 Real.pi, Φ θ = 0)
    (hΦ1 : ∀ θ ∈ Icc Real.pi (2 * Real.pi), Φ θ = freezeAngle θ)
    (e₀ : Fin m × Fin l ≃ Fin (N + 1)) {π' : Equiv.Perm (Fin (N + 1))}
    (h : IsConfLoop π'
      (fun k => bundleR m n u (trackParam (torusWidth (m * l))) 1 1 Φ (e₀.symm k))
      (fun k => bundleZ m n u (trackParam (torusWidth (m * l))) 1 Φ (e₀.symm k))) :
    loopClass hF h = braidClass hF
      (Braid.dualGarside (N + 1) ^ (n * l) *
        BraidGroup.shiftHom 0 (N := N + 1)
          (by rw [zero_add, ← hp]; exact Nat.le_mul_of_pos_left l hm)
          (BraidGroup.mk l (FreeGroup.mk u))) := by
  have hpi := Real.pi_pos
  have hp0 : 0 < m * l := hp ▸ N.succ_pos
  have hl : 0 < l := Nat.pos_of_mul_pos_left hp0
  have hδ := torusWidth_pos hp0
  have hδ2 := torusWidth_le hp0
  set a := trackParam (torusWidth (m * l))
  have ha0 : 0 ≤ a := trackParam_nonneg hδ.le hδ2
  have ha1 : a < 1 := trackParam_lt_one hδ hδ2
  have haδ := two_mul_trackParam hδ.le hδ2
  have hδπ : torusWidth (m * l) < Real.pi := by linarith
  have anti := strictAntiOn_trackRadius ha0 ha1 hδ hδπ haδ
  have hconf : IsConfLoop (bundleSucc m (strandPerm u)) (bundleR m n u a 1 1 Φ)
      (bundleZ m n u a 1 Φ) :=
    isConfLoop_bundle hm hmn hΦ hΦs (isBundleParam_chart hm hl hΦ0 ⟨zero_le_one, le_rfl⟩)
  -- the radius through the track
  let Rt : Fin m × Fin l → ℝ → ℝ := fun x θ => trackRadius a (bundleAngle m n u 1 Φ x θ)
  let Zt : Fin m × Fin l → ℝ → ℝ := fun x θ =>
    4 * bundleSigma m u 1 x θ * trackHeight a (bundleAngle m n u 1 Φ x θ)
  have hang := fun x => contDiff_bundleAngle (m := m) (n := n) (u := u) hm
    (contDiff_const (c := (1 : ℝ))) contDiff_id hΦ x
  have hshift : ∀ x θ, Rt x (θ + 2 * Real.pi) = Rt (bundleSucc m (strandPerm u) x) θ ∧
      Zt x (θ + 2 * Real.pi) = Zt (bundleSucc m (strandPerm u) x) θ := fun x θ => by
    simp only [Rt, Zt, bundleSigma_succ hm, bundleAngle_succ hm _ hΦs,
      trackRadius_add_int_mul_two_pi, trackHeight_add_int_mul_two_pi, and_self]
  have hhom : ConfHomotopic (bundleSucc m (strandPerm u)) (bundleR m n u a 1 1 Φ)
      (bundleZ m n u a 1 Φ) Rt Zt := by
    refine ConfHomotopic.of_pattern hconf
      (fun x => contDiff_trackRadius contDiff_const (hang x) (fun _ => ha0) fun _ => ha1)
      (fun x => (contDiff_const.mul (contDiff_bundleSigma hm contDiff_const contDiff_id x)).mul
        (contDiff_trackHeight contDiff_const (hang x) (fun _ => ha0) fun _ => ha1))
      (fun x θ => trackRadius_pos ha0 ha1 _) (fun x θ => (hshift x θ).1)
      (fun x θ => (hshift x θ).2) fun θ x y hxy => ?_
    have hne := fun hr hz => hxy (hconf.inj θ x y hr hz)
    have hs := fun z => bundleSigma_mem (u := u) hm (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) z θ
    have hy := fun z => ring_mem_Ioo ha0 ha1 (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
      (hs z) (bundleAngle m n u 1 Φ z θ)
    have hmono : ∀ v w, trackU a (bundleAngle m n u 1 Φ v θ) <
        trackU a (bundleAngle m n u 1 Φ w θ) →
        bundleR m n u a 1 1 Φ v θ < bundleR m n u a 1 1 Φ w θ ∧ Rt v θ < Rt w θ := fun v w hvw => by
      refine ⟨(unsquash_lt_iff (hy v).1 (hy v).2 (hy w).1 (hy w).2).2 ?_,
        trackRadius_lt_of_trackU_lt ha0 ha1 hvw⟩
      simp only [ringWeight]
      linarith
    rcases lt_trichotomy (trackU a (bundleAngle m n u 1 Φ x θ))
      (trackU a (bundleAngle m n u 1 Φ y θ)) with hU | hU | hU
    · obtain ⟨g1, g2⟩ := hmono x y hU
      exact Or.inl (mul_pos_of_neg_of_neg (sub_neg.2 g1) (sub_neg.2 g2))
    · right
      have hR : bundleR m n u a 1 1 Φ x θ = bundleR m n u a 1 1 Φ y θ := by
        simp only [bundleR, ringR, ringWeight, hU, sub_self, zero_mul, zero_add]
      have hd := sqrt_two_sub_trackU_pos ha0 ha1 (bundleAngle m n u 1 Φ y θ)
      have e : Zt x θ - Zt y θ = 4 / (Real.sqrt 2 - trackU a (bundleAngle m n u 1 Φ y θ)) *
          (bundleZ m n u a 1 Φ x θ - bundleZ m n u a 1 Φ y θ) := by
        simp only [Zt, bundleZ, ringZ, trackHeight, hU]
        ring
      rw [e, mul_left_comm]
      exact mul_pos (by positivity) (mul_self_pos.2 fun h0 => hne hR (sub_eq_zero.1 h0))
    · obtain ⟨g1, g2⟩ := hmono y x hU
      exact Or.inl (mul_pos (sub_pos.2 g1) (sub_pos.2 g2))
  have hconf' := hhom.isConfLoop_right
  -- the slots
  obtain ⟨T, hT, hT0⟩ := exists_bundlePlace hm hmn
  let π₀ := strandPerm u
  let e : Fin m × Fin l ≃ Fin (N + 1) :=
    (Equiv.prodShear T fun j => if (j : ℕ) = 0 then Equiv.refl _ else π₀).trans
      (finProdFinEquiv.trans (finCongr hp))
  let e' : Fin m × Fin l ≃ Fin (N + 1) :=
    (Equiv.prodShear T fun _ => π₀).trans (finProdFinEquiv.trans (finCongr hp))
  have he : ∀ x, (e x : ℕ) =
      (if (x.1 : ℕ) = 0 then (x.2 : ℕ) else π₀ x.2) + l * T x.1 := fun x => by
    by_cases hx : (x.1 : ℕ) = 0 <;> simp [e, hx]
  have he' : ∀ x, (e' x : ℕ) = (π₀ x.2 : ℕ) + l * T x.1 := fun x => by simp [e']
  set K : Fin m × Fin l → ℝ → ℝ := fun x θ =>
    ((T x.1 : ℕ) : ℝ) * l + ((l : ℝ) - patternR m u x.2 (bundlePhase m x.1 θ)) with hK
  have hKrest : ∀ x, ∀ θ ∈ Icc 0 (2 * Real.pi), ((x.1 : ℕ) ≠ 0 ∨ Real.pi ≤ θ) →
      K x θ = ((e' x : ℕ) : ℝ) := fun x θ hθ hx => by
    simp only [K, (pattern_phase_rest (u := u) hm x hθ hx).1, he']
    push_cast
    ring
  have hKmem : ∀ x θ, 0 ≤ K x θ ∧ K x θ + 1 ≤ (m * l : ℕ) := fun x θ => by
    obtain ⟨b1, b2, -⟩ := pattern_bounds (m := m) (u := u) x.2 (bundlePhase m x.1 θ)
    have hTl : ((T x.1 : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (T x.1).isLt
    simp only [K]
    push_cast
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (T x.1 : ℕ), Nat.cast_nonneg (α := ℝ) l]
  have hform : ∀ x θ, ∃ q : ℤ, bundleAngle m n u 1 Φ x θ =
      ((n * l : ℤ) * Φ θ + Real.pi + 2 * Real.pi * K x θ) / (m * l : ℕ) + q * (2 * Real.pi) :=
    fun x θ => by
      obtain ⟨q, hq⟩ := hT x.1
      refine ⟨q, ?_⟩
      rw [bundleAngle_window hm x hq]
      simp only [K, Int.cast_natCast]
  have hwin : ∀ x, ∀ θ ∈ Icc 0 Real.pi,
      Rt x θ = trackRadius a ((Real.pi + 2 * Real.pi * K x θ) / (m * l : ℕ)) ∧
      Zt x θ = 4 * bundleSigma m u 1 x θ *
        trackHeight a ((Real.pi + 2 * Real.pi * K x θ) / (m * l : ℕ)) := fun x θ hθ => by
    obtain ⟨q, hq⟩ := hform x θ
    simp only [Rt, Zt, hq, hΦ0 θ hθ, mul_zero, zero_add, trackRadius_add_int_mul_two_pi,
      trackHeight_add_int_mul_two_pi, and_self]
  have hlt : ∀ x y, ∀ θ ∈ Icc 0 Real.pi, K x θ < K y θ → Rt y θ < Rt x θ := fun x y θ hθ hxy => by
    rw [(hwin x θ hθ).1, (hwin y θ hθ).1]
    refine anti (Ioo_subset_Icc_self (spreadAngle_mem hp0 (hKmem x θ).1 (hKmem x θ).2))
      (Ioo_subset_Icc_self (spreadAngle_mem hp0 (hKmem y θ).1 (hKmem y θ).2)) ?_
    rw [div_lt_div_iff_of_pos_right (Nat.cast_pos.2 hp0)]
    nlinarith
  -- the loop in the slots
  have hc := hconf'.relabel e
  have hcls : loopClass hF h = loopClass hF hc := by
    have h₁ : IsConfLoop _ (fun k => bundleR m n u a 1 1 Φ (e.symm k))
        (fun k => bundleZ m n u a 1 Φ (e.symm k)) := hconf.relabel e
    refine Eq.trans ?_ (loopClass_eq_of_confHomotopic (hF := hF) (hhom.relabel e) h₁ hc)
    refine loopClass_congr h h₁ ?_
    rw [← loopPoints_relabel (fun k => bundleR m n u a 1 1 Φ (e₀.symm k))
      (fun k => bundleZ m n u a 1 Φ (e₀.symm k)) (e₀.symm.trans e)]
    congr 1 <;> funext k <;> simp
  set r : Fin (N + 1) → ℝ → ℝ := fun k => Rt (e.symm k) with hr
  set z : Fin (N + 1) → ℝ → ℝ := fun k => Zt (e.symm k) with hz
  have hrc : ∀ k, Continuous (r k) := fun k => (hc.contDiff_r k).continuous
  obtain ⟨g, hg⟩ := Braid.exists_holonomy (r := r) (z := z) hrc
    (fun k => (hc.contDiff_z k).continuous) fun θ _ p q hpq => by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact hpq (hc.inj θ p q hcon.1 hcon.2)
  obtain ⟨g₁, g₂, hg₁, hg₂, rfl⟩ :=
    hg.split (γ := Real.pi) ⟨hpi.le, by linarith⟩
  -- the window
  have hone : g₁ = BraidGroup.shiftHom 0 (N := N + 1)
      (by rw [zero_add, ← hp]; exact Nat.le_mul_of_pos_left l hm)
      (BraidGroup.mk l (FreeGroup.mk u)) := by
    let Y : Fin (N + 1) → ℝ → ℝ := fun k θ =>
      patternZ m u (e.symm k).2 (bundlePhase m (e.symm k).1 θ)
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have hread0 := readsOn_transfer (r' := fun b θ => patternR m u b (θ / m))
      (z' := fun b θ => patternZ m u b (θ / m)) hm' (fun φ p q h => h) (fun φ p q h => h)
      (readsOn_pattern (u := u) hm)
    rw [zero_mul, div_mul_cancel₀ _ hm'.ne'] at hread0
    have hι : ∀ b, (e ((⟨0, hm⟩ : Fin m), b) : ℕ) = b := fun b => by
      rw [he, if_pos rfl, (hT0 _).2 rfl, mul_zero, add_zero]
    have hphase : ∀ θ : ℝ, bundlePhase m (⟨0, hm⟩ : Fin m) θ = θ / m := fun θ => by
      simp [bundlePhase]
    have hread : ReadsOn r Y (u.map (Braid.shiftLetter 0
        (show 0 + l ≤ N + 1 by rw [zero_add, ← hp]; exact Nat.le_mul_of_pos_left l hm)))
        (Equiv.refl _) 0 Real.pi := by
      refine Braid.readsOn_block _ (fun b => e ((⟨0, hm⟩ : Fin m), b)) hread0
        (fun b => by simp [hι]) (fun θ hθ p q hpq => ?_) (fun θ hθ p q hpq => ?_)
        fun θ hθ p q hq hpq => ?_
      · simp only [r, Equiv.symm_apply_apply]
        refine hlt _ _ θ hθ ?_
        simp only [K, hphase]
        linarith
      · simpa only [Y, Equiv.symm_apply_apply, hphase] using hpq
      · simp only [Equiv.refl_apply] at hq hpq
        refine hlt _ _ θ hθ ?_
        have hθ2 : θ ∈ Icc 0 (2 * Real.pi) := ⟨hθ.1, by linarith [hθ.2]⟩
        obtain ⟨x, rfl⟩ := e.surjective p
        obtain ⟨y, rfl⟩ := e.surjective q
        simp only [Equiv.symm_apply_apply]
        have hy : (y.1 : ℕ) ≠ 0 := fun h0 => by
          rw [he, if_pos h0, (hT0 _).2 h0] at hq
          have := y.2.isLt
          omega
        have hey : (e' y : ℕ) = e y := by rw [he, if_neg hy, he']
        rw [hKrest y θ hθ2 (Or.inl hy), hey]
        by_cases hx : (x.1 : ℕ) = 0
        · obtain ⟨b1, -, -⟩ := pattern_bounds (m := m) (u := u) x.2 (bundlePhase m x.1 θ)
          have hq' : (l : ℝ) ≤ ((e y : ℕ) : ℝ) := by exact_mod_cast hq
          simp only [K, (hT0 _).2 hx, Nat.cast_zero, zero_mul]
          linarith
        · rw [hKrest x θ hθ2 (Or.inl hx), Nat.cast_lt]
          rw [show (e' x : ℕ) = e x by rw [he, if_neg hx, he']]
          exact hpq
    refine (Holonomy.eq_of_tie hrc hg₁ hread.holonomy fun p q hpq θ hθ hpq' => ?_).trans
      (Braid.mk_map_shiftLetter 0 _ u)
    obtain ⟨x, rfl⟩ := e.surjective p
    obtain ⟨y, rfl⟩ := e.surjective q
    have hxy : x ≠ y := fun h0 => hpq (congrArg e h0)
    have hθ2 : θ ∈ Icc 0 (2 * Real.pi) := ⟨hθ.1, by linarith [hθ.2]⟩
    simp only [r, Equiv.symm_apply_apply] at hpq'
    have hKeq : K x θ = K y θ := by
      rcases lt_trichotomy (K x θ) (K y θ) with h0 | h0 | h0
      · exact absurd hpq' (hlt x y θ hθ h0).ne'
      · exact h0
      · exact absurd hpq' (hlt y x θ hθ h0).ne
    have hfirst : ∀ v w : Fin m × Fin l, v ≠ w → K v θ = K w θ → (v.1 : ℕ) = 0 :=
        fun v w hvw hvw' => by
      by_contra hv
      rw [hKrest v θ hθ2 (Or.inl hv)] at hvw'
      by_cases hw : (w.1 : ℕ) = 0
      · obtain ⟨b1, -, -⟩ := pattern_bounds (m := m) (u := u) w.2 (bundlePhase m w.1 θ)
        have hT1 : 1 ≤ (T v.1 : ℕ) := Nat.one_le_iff_ne_zero.2 fun h0 => hv ((hT0 _).1 h0)
        have hle : (l : ℝ) ≤ ((e' v : ℕ) : ℝ) := by
          rw [he', Nat.cast_le]
          have := Nat.mul_le_mul_left l hT1
          omega
        simp only [K, (hT0 _).2 hw, Nat.cast_zero, zero_mul] at hvw'
        linarith
      · rw [hKrest w θ hθ2 (Or.inl hw), Nat.cast_inj] at hvw'
        exact hvw (e'.injective (Fin.ext hvw'))
    have hx0 := hfirst x y hxy hKeq
    have hy0 := hfirst y x hxy.symm hKeq.symm
    have hj : x.1 = y.1 := Fin.ext (hx0.trans hy0.symm)
    have hrr : patternR m u x.2 (bundlePhase m x.1 θ) =
        patternR m u y.2 (bundlePhase m y.1 θ) := by
      simp only [K, hj] at hKeq ⊢
      linarith
    have hzz : patternZ m u x.2 (bundlePhase m x.1 θ) ≠
        patternZ m u y.2 (bundlePhase m y.1 θ) := fun h0 => hxy <| by
      rw [← hj] at hrr h0
      exact Prod.ext hj ((isConfLoop_pattern hm).inj _ _ _ hrr h0)
    have hneg : trackHeight a ((Real.pi + 2 * Real.pi * K y θ) / (m * l : ℕ)) < 0 :=
      have hmem := spreadAngle_mem hp0 (hKmem y θ).1 (hKmem y θ).2
      trackHeight_neg ha0 ha1 hδ.le haδ hmem.1 hmem.2
    simp only [z, Y, Equiv.symm_apply_apply]
    rw [(hwin x θ hθ).2, (hwin y θ hθ).2, hKeq]
    simp only [bundleSigma]
    have hd : 0 < (patternZ m u x.2 (bundlePhase m x.1 θ) -
        patternZ m u y.2 (bundlePhase m y.1 θ)) ^ 2 := by
      have := sub_ne_zero.2 hzz
      positivity
    nlinarith [mul_pos (neg_pos.2 hneg) hd]
  -- the turns
  have htwo : g₂ = Braid.dualGarside (N + 1) ^ (n * l) := by
    have hpN : torusWidth (N + 1) = torusWidth (m * l) := by rw [hp]
    obtain ⟨hfc, hfm, hf0, hf1⟩ := freezeAngle_props
    have h2 := ((Braid.holonomy_torus N (n * l)).comp_monotone hfc hfm
      (by linarith : Real.pi ≤ 2 * Real.pi) hf0 hf1).relabel (e.symm.trans e')
    refine hg₂.unique (h2.congr (fun k θ hθ => ?_) fun k θ hθ => ?_)
    all_goals
      have hθ2 : θ ∈ Icc 0 (2 * Real.pi) := ⟨by linarith [hθ.1], hθ.2⟩
      obtain ⟨q, hq⟩ := hform (e.symm k) θ
      rw [hKrest _ θ hθ2 (Or.inr hθ.1), hΦ1 θ hθ] at hq
    · simp only [r, Rt, hq, trackRadius_add_int_mul_two_pi, Equiv.trans_apply, a, hpN, hp]
    · have hz0 := (pattern_phase_rest (u := u) hm (e.symm k) hθ2 (Or.inr hθ.1)).2
      simp only [z, Zt, hq, trackHeight_add_int_mul_two_pi, Equiv.trans_apply, a, hpN, bundleSigma,
        hz0, hp]
      ring
  rw [hcls, loopClass_eq_of_holonomy hF hc hg, braidClass_mul_comm, hone, htwo]

end Homfly

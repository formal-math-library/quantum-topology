/-
The geometry of the boxes of drawn arcs.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Drawn.Strand

/-!
# Drawn arcs

On a margin about the box the thickened drawn arcs of a braid are injective: the strands keep a
distance of one, the thickening is less than a quarter and the angle increases along the arc.
Different arcs keep apart, and near a run of slots a point of an arc stands in a slot of the run.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.Exact.arcDomain`: the margin about the box.

## Main results

* `FieldTheoryResults.SurgeryHQFT.Exact.drawnArc_eq_imp`: drawn arcs keep apart.
* `FieldTheoryResults.SurgeryHQFT.Exact.drawnArc_ne_drawnCoupon`: they keep off the coupons.
-/

open Set Function
open Braid Braid.ClosedBraid
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.Exact

variable {n : ℕ}

/-- The margin about the box on which drawn arcs keep apart. -/
def arcDomain : Set (ℝ × ℝ × ℝ) :=
  Ioo (-(1 / 2) : ℝ) (3 / 2) ×ˢ Ioo (-(1 / 16) : ℝ) (17 / 16) ×ˢ Ioo (-2 : ℝ) 2

/-- The margin is open. -/
theorem isOpen_arcDomain : IsOpen arcDomain :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

/-- The box lies in the margin. -/
theorem box_subset_arcDomain : box ⊆ arcDomain := by
  rintro q ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

variable (w : List (Fin (n - 1) × Bool))

/-- The angle along a drawn arc increases. -/
theorem hasDerivAt_drawnAngle (r : ℕ) (s : ℝ) : HasDerivAt (drawnAngle r)
    (3 * Real.pi / 2 + 2 * Real.pi * ((r : ℝ) - 1) *
      (deriv Real.smoothTransition (3 * s - 1) * 3)) s := by
  have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (3 * s - 1)).hasDerivAt.comp s (((hasDerivAt_id s).const_mul 3).sub_const 1)
  exact ((((hasDerivAt_id s).const_mul (3 * Real.pi / 2)).const_add (Real.pi / 4)).add
    (h.const_mul (2 * Real.pi * ((r : ℝ) - 1)))).congr_deriv (by ring)

/-- The speed of the angle is positive. -/
theorem deriv_drawnAngle_pos {r : ℕ} (hr : 0 < r) (s : ℝ) : 0 < deriv (drawnAngle r) s := by
  rw [(hasDerivAt_drawnAngle r s).deriv]
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h2 := (Real.smoothTransition.monotone).deriv_nonneg (x := 3 * s - 1)
  have h3 : 0 ≤ 2 * Real.pi * ((r : ℝ) - 1) * (deriv Real.smoothTransition (3 * s - 1) * 3) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  linarith [Real.pi_pos]

/-- The angle along a drawn arc is smooth. -/
theorem contDiff_drawnAngle (r : ℕ) : ContDiff ℝ ∞ (drawnAngle r) :=
  (contDiff_const.add (contDiff_const.mul contDiff_id)).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- The angle increases strictly. -/
theorem strictMono_drawnAngle {r : ℕ} (hr : 0 < r) : StrictMono (drawnAngle r) :=
  strictMono_of_deriv_pos (deriv_drawnAngle_pos hr)

/-- At its ends the angle is an eighth of a turn from whole turns. -/
theorem drawnAngle_near_ends (r : ℕ) :
    (∀ s ≤ 1 / 3, drawnAngle r s = Real.pi / 4 + 3 * Real.pi / 2 * s) ∧
      ∀ s, 2 / 3 ≤ s →
        drawnAngle r s = 3 * Real.pi / 2 * s - 7 * Real.pi / 4 + 2 * Real.pi * r := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · rw [drawnAngle, Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · rw [drawnAngle, Real.smoothTransition.one_of_one_le (by linarith)]
    ring

/-- On the margin the angle stays within the turns of the arc. -/
theorem drawnAngle_mem {r : ℕ} (hr : 0 < r) {q : ℝ × ℝ × ℝ} (hq : q ∈ arcDomain) :
    drawnAngle r (1 - q.2.1) ∈ Ioo 0 (2 * Real.pi * r) := by
  obtain ⟨h1, h2⟩ := hq.2.1
  have ha := strictMono_drawnAngle hr (show -(1 / 16 : ℝ) < 1 - q.2.1 by linarith)
  have hb := strictMono_drawnAngle hr (show 1 - q.2.1 < 17 / 16 by linarith)
  rw [(drawnAngle_near_ends r).1 (-(1 / 16)) (by norm_num)] at ha
  rw [(drawnAngle_near_ends r).2 (17 / 16) (by norm_num)] at hb
  constructor <;> linarith [Real.pi_pos]

/-- The radius and height of a point of a drawn arc, and its angle. -/
theorem drawnArc_eq_cyl (k : Fin n) (r : ℕ) (q : ℝ × ℝ × ℝ) :
    drawnArc w k r q = cyl ((n : ℝ) - (drawnPoint w k (drawnAngle r (1 - q.2.1))).re -
      (q.1 - 1 / 2) / 4, -(drawnPoint w k (drawnAngle r (1 - q.2.1))).im + q.2.2 / 8)
      (drawnAngle r (1 - q.2.1)) := by
  simp only [drawnArc, spacePoint, pagePos]
  congr 2 <;> simp <;> ring

/-- The thickened drawn arc is smooth. -/
theorem contDiff_drawnArc (k : Fin n) (r : ℕ) : ContDiff ℝ ∞ (drawnArc w k r) := by
  have hθ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => drawnAngle r (1 - q.2.1) :=
    (contDiff_drawnAngle r).comp (by fun_prop)
  have hp := (contDiff_drawnPoint w k).comp hθ
  rw [show drawnArc w k r = _ from funext (drawnArc_eq_cyl w k r)]
  exact contDiff_cyl ((((contDiff_const.sub (Complex.reCLM.contDiff.comp hp)).sub
    (by fun_prop))).prodMk
    ((Complex.imCLM.contDiff.comp hp).neg.add (by fun_prop))) hθ

/-- On the margin the radius is positive. -/
theorem drawnArc_radius_pos (k : Fin n) (θ : ℝ) {q : ℝ × ℝ × ℝ} (hq : q ∈ arcDomain) :
    0 < (n : ℝ) - (drawnPoint w k θ).re - (q.1 - 1 / 2) / 4 := by
  linarith [(drawnPoint_re_mem w k θ).2, hq.1.2]

variable {ι : Type*} {σ : ι → Fin n} {r : ι → ℕ}

/-- **Drawn arcs keep apart.**  Arcs from different slots that meet no slot of an arc between
their ends have disjoint margins, and each is injective on its own. -/
theorem drawnArc_eq_imp (hσ : Injective σ) (hr : ∀ a, 0 < r a)
    (hb : ∀ a i, 0 < i → i < r a → ∀ a', (strandPerm w ^ i) (σ a) ≠ σ a') {a a' : ι}
    {q q' : ℝ × ℝ × ℝ} (hq : q ∈ arcDomain) (hq' : q' ∈ arcDomain)
    (e : drawnArc w (σ a) (r a) q = drawnArc w (σ a') (r a') q') : a = a' ∧ q = q' := by
  rw [drawnArc_eq_cyl, drawnArc_eq_cyl] at e
  obtain ⟨e', m, hm⟩ := cyl_eq_cyl (drawnArc_radius_pos w _ _ hq)
    (drawnArc_radius_pos w _ _ hq') e
  simp only [Prod.mk.injEq] at e'
  have hm' : drawnAngle (r a) (1 - q.2.1) =
      drawnAngle (r a') (1 - q'.2.1) + m * (2 * Real.pi) := by linarith
  rw [hm', drawnPoint_add_int_mul] at e'
  have hk : (strandPerm w ^ m) (σ a) = σ a' := eq_of_drawnPoint_near w
    (θ := drawnAngle (r a') (1 - q'.2.1))
    (abs_lt.2 ⟨by linarith [e'.1, hq.1.2, hq'.1.1], by linarith [e'.1, hq.1.1, hq'.1.2]⟩)
    (abs_le.2 ⟨by linarith [e'.2, hq.2.2.1, hq'.2.2.2], by linarith [e'.2, hq.2.2.2, hq'.2.2.1]⟩)
  obtain ⟨ha1, ha2⟩ := drawnAngle_mem (hr a) hq
  obtain ⟨hb1, hb2⟩ := drawnAngle_mem (hr a') hq'
  have h1 : m < (r a : ℤ) := by
    have : (m : ℝ) * (2 * Real.pi) < (r a : ℝ) * (2 * Real.pi) := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right this Real.two_pi_pos.le
  have h2 : -(m : ℤ) < (r a' : ℤ) := by
    have : -(m : ℝ) * (2 * Real.pi) < (r a' : ℝ) * (2 * Real.pi) := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right this Real.two_pi_pos.le
  rcases lt_trichotomy m 0 with h | h | h
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = -(i : ℤ) := ⟨m.natAbs, by omega⟩
    refine absurd ?_ (hb a' i (by omega) (by omega) a)
    rw [← hk, zpow_neg, zpow_natCast, ← Equiv.Perm.mul_apply, mul_inv_cancel,
      Equiv.Perm.one_apply]
  · subst h
    rw [zpow_zero, Equiv.Perm.one_apply] at hk e'
    obtain rfl := hσ hk
    have ht : q.2.1 = q'.2.1 := by
      have := (strictMono_drawnAngle (hr a)).injective
        (show drawnAngle (r a) (1 - q.2.1) = drawnAngle (r a) (1 - q'.2.1) by simpa using hm')
      linarith
    exact ⟨rfl, Prod.ext (by linarith [e'.1]) (Prod.ext ht (by linarith [e'.2]))⟩
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = (i : ℤ) := ⟨m.natAbs, by omega⟩
    rw [zpow_natCast] at hk
    exact absurd hk (hb a i (by omega) (by omega) a')

/-- A drawn arc keeps off the box of a coupon in a run of slots of arcs, but at its ends. -/
theorem drawnArc_ne_drawnCoupon (hr : ∀ a, 0 < r a)
    (hb : ∀ a i, 0 < i → i < r a → ∀ a', (strandPerm w ^ i) (σ a) ≠ σ a') {p s : ℕ} (hs : 0 < s)
    (hps : p + s ≤ n) (hrun : ∀ m : Fin n, p ≤ m.val → m.val < p + s → ∃ a, σ a = m) (a : ι)
    {q q' : ℝ × ℝ × ℝ} (hq : q ∈ box) (hq0 : 0 < q.2.1) (hq1 : q.2.1 < 1) (hq' : q' ∈ box) :
    drawnArc w (σ a) (r a) q ≠ drawnCoupon n p s q' := by
  intro e
  have hpi := Real.pi_pos
  have hqd := box_subset_arcDomain hq
  obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hz0, hz1⟩ := hq'
  obtain ⟨⟨hu0, hu1⟩, -, hw0, hw1⟩ := hq
  have hn : (p : ℝ) + s ≤ n := by exact_mod_cast hps
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rw [drawnArc_eq_cyl, drawnCoupon, spacePoint] at e
  set φ := Real.pi / 4 * (1 - 2 * q'.2.1) with hφ
  have hφ2 : |φ| ≤ Real.pi / 4 := abs_le.2 ⟨by rw [hφ]; nlinarith, by rw [hφ]; nlinarith⟩
  set x := (p : ℝ) - 3 / 8 + q'.1 * ((s : ℝ) - 1 / 4) with hx
  have hx' : x ≤ (p : ℝ) + s - 5 / 8 := by rw [hx]; nlinarith
  have hx'' : (p : ℝ) - 3 / 8 ≤ x := by rw [hx]; nlinarith
  obtain ⟨e', m, hm⟩ := cyl_eq_cyl (drawnArc_radius_pos w _ _ hqd)
    (show 0 < (pagePos n ((x : ℂ) - (q'.2.2 / 8 : ℝ) * Complex.I)).1 by simp [pagePos]; linarith) e
  simp only [pagePos, Prod.mk.injEq] at e'
  have hθ : drawnAngle (r a) (1 - q.2.1) = φ + m * (2 * Real.pi) := by linarith
  rw [hθ, drawnPoint_add_int_mul, drawnPoint_of_abs_le w _ (hφ2.trans (by linarith))] at e'
  simp at e'
  set k := (strandPerm w ^ m) (σ a)
  -- the slot is in the run
  have hlo : p ≤ k.val := by
    have : (p : ℝ) < k.val + 1 := by linarith [e'.1]
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hhi : k.val < p + s := by
    have : (k.val : ℝ) < p + s := by linarith [e'.1]
    exact_mod_cast this
  obtain ⟨a', ha'⟩ := hrun k hlo hhi
  -- the turn is neither the first nor the last
  have hA : drawnAngle (r a) 0 < drawnAngle (r a) (1 - q.2.1) :=
    strictMono_drawnAngle (hr a) (by linarith)
  have hB : drawnAngle (r a) (1 - q.2.1) < drawnAngle (r a) 1 :=
    strictMono_drawnAngle (hr a) (by linarith)
  rw [(drawnAngle_near_ends (r a)).1 0 (by norm_num), hθ] at hA
  rw [(drawnAngle_near_ends (r a)).2 1 (by norm_num), hθ] at hB
  obtain ⟨hφl, hφu⟩ := abs_le.1 hφ2
  have h1 : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) * (2 * Real.pi) := by linarith
    exact_mod_cast (pos_iff_pos_of_mul_pos this).2 Real.two_pi_pos
  have h2 : m < (r a : ℤ) := by
    have : (m : ℝ) * (2 * Real.pi) < (r a : ℝ) * (2 * Real.pi) := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right this Real.two_pi_pos.le
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = (i : ℤ) := ⟨m.natAbs, by omega⟩
  exact hb a i (by omega) (by omega) a' (by rw [ha']; simp [k])

end FieldTheoryResults.SurgeryHQFT.Exact

end

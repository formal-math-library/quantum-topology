/-
The linking number of a drawn closed curve with its copy pushed up.
-/
import Canon.Lemmas.Braid.ClosureSelfLinking
import Canon.Lemmas.FurtherTheory.GraphHQFT.Drawn.Arc
import Canon.Lemmas.Knot.LinkingJump

/-!
# A drawn closed curve and its copy pushed up

In the drawing of a closed braid the strand from the slot `k` runs through a closed curve.  The copy
of this curve pushed up by less than `1` misses it, and the two have the linking number that the
linking matrix of the word gives for the component of `k`.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_drawnPair`: the two curves form a link with this linking number.
* `FieldTheoryResults.SurgeryHQFT.exists_drawn_eq`: they run over the slot `k` and along a drawn arc.
-/

open Set Braid Braid.ClosedBraid ReshetikhinTuraev
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

namespace Paced

/-- The point of a page where the strand from the slot `k` is at the angle `θ`: that of the closed
braid for `u = 0` and that of the drawing for `u = 1`. -/
def point (u : ℝ) (k : Fin n) (θ : ℝ) : ℂ :=
  strand w ((strandPerm w ^ ⌊θ / (2 * Real.pi)⌋) k)
    (w.length * ((1 + u ^ 2) * Int.fract (θ / (2 * Real.pi)) - u ^ 2 / 2))

/-- For `u = 1` the strand is drawn. -/
theorem point_one (k : Fin n) (θ : ℝ) : point w 1 k θ = drawnPoint w k θ := by
  norm_num [point, drawnPoint]

/-- For `u = 0` the strand is that of the closed braid. -/
theorem pagePos_point_zero (k : Fin n) (θ : ℝ) : pagePos n (point w 0 k θ) = strandPos w k θ := by
  simp [point, strandPos]

/-- After full turns a strand is the strand from the slot it has reached. -/
theorem point_add_int_mul (u : ℝ) (k : Fin n) (θ : ℝ) (j : ℤ) :
    point w u k (θ + j * (2 * Real.pi)) = point w u ((strandPerm w ^ j) k) θ := by
  have e : (θ + j * (2 * Real.pi)) / (2 * Real.pi) = θ / (2 * Real.pi) + j := by
    field_simp
  simp only [point, e, Int.floor_add_intCast, Int.fract_add_intCast, zpow_add,
    Equiv.Perm.mul_apply]

/-- Around `q` full turns a strand is given by one formula. -/
theorem point_eq (u : ℝ) (k : Fin n) (q : ℤ) {θ : ℝ} (h1 : (q : ℝ) - 1 < θ / (2 * Real.pi))
    (h2 : θ / (2 * Real.pi) < q + 1) :
    point w u k θ = strand w ((strandPerm w ^ (q - 1)) k)
        (w.length * ((1 + u ^ 2) * (θ / (2 * Real.pi) - (q - 1)) - u ^ 2 / 2)) +
      strand w ((strandPerm w ^ q) k)
        (w.length * ((1 + u ^ 2) * (θ / (2 * Real.pi) - q) - u ^ 2 / 2)) -
      (((strandPerm w ^ q) k).val : ℂ) := by
  have hl : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
  rcases lt_or_ge (θ / (2 * Real.pi)) (q : ℝ) with hq | hq
  · have hf : ⌊θ / (2 * Real.pi)⌋ = q - 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [strand_of_nonpos w ((strandPerm w ^ q) k), add_sub_cancel_right, point, Int.fract, hf]
    · push_cast
      rfl
    · exact mul_nonpos_of_nonneg_of_nonpos hl (by nlinarith [sq_nonneg u])
  · have hf : ⌊θ / (2 * Real.pi)⌋ = q := Int.floor_eq_iff.2 ⟨hq, h2⟩
    rw [strand_of_length_le w ((strandPerm w ^ (q - 1)) k), ← Equiv.Perm.mul_apply, ← zpow_one_add,
      add_sub_cancel, add_sub_cancel_left, point, Int.fract, hf]
    exact le_mul_of_one_le_right hl (by nlinarith [sq_nonneg u])

/-- The strands depend smoothly on `u` and the angle. -/
theorem contDiff_point (k : Fin n) : ContDiff ℝ ∞ fun p : ℝ × ℝ => point w p.1 k p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  set q := ⌊p.2 / (2 * Real.pi)⌋
  have hs : ∀ (l : Fin n) (a : ℝ), ContDiff ℝ ∞ fun p : ℝ × ℝ => strand w l
      (w.length * ((1 + p.1 ^ 2) * (p.2 / (2 * Real.pi) - a) - p.1 ^ 2 / 2)) := fun l a =>
    (contDiff_strand w l).comp (by fun_prop)
  refine (((hs _ _).add (hs _ _)).sub contDiff_const).contDiffAt.congr_of_eventuallyEq
    (f := fun p : ℝ × ℝ => strand w ((strandPerm w ^ (q - 1)) k)
        (w.length * ((1 + p.1 ^ 2) * (p.2 / (2 * Real.pi) - (q - 1)) - p.1 ^ 2 / 2)) +
      strand w ((strandPerm w ^ q) k)
        (w.length * ((1 + p.1 ^ 2) * (p.2 / (2 * Real.pi) - q) - p.1 ^ 2 / 2)) -
      (((strandPerm w ^ q) k).val : ℂ)) ?_
  have hc : Continuous fun p : ℝ × ℝ => p.2 / (2 * Real.pi) := by fun_prop
  filter_upwards [hc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds
    ((sub_one_lt _).trans_le (Int.floor_le (p.2 / (2 * Real.pi)))) (Int.lt_floor_add_one _))]
    with p hp
  exact point_eq w _ k q hp.1 hp.2

/-- Different strands keep a distance of one. -/
theorem one_le_norm_point_sub (u : ℝ) {k k' : Fin n} (h : k ≠ k') (θ : ℝ) :
    1 ≤ ‖point w u k θ - point w u k' θ‖ :=
  Exact.one_le_norm_strand_sub w (fun e => h (Equiv.injective _ e)) _

/-- The closed curve that a strand runs through, pushed up by `ε`. -/
def curve (u ε : ℝ) (k : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint n (point w u k (Function.minimalPeriod (strandPerm w) k * t) - (ε : ℂ) * Complex.I)
    (Function.minimalPeriod (strandPerm w) k * t)

/-- The curves are smooth, also in `u` and the height. -/
theorem contDiff_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b c : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (k : Fin n) :
    ContDiff ℝ ∞ fun p => curve w (a p) (b p) k (c p) :=
  contDiff_cyl ((contDiff_pagePos n).comp (((contDiff_point w k).comp
    (ha.prodMk (contDiff_const.mul hc))).sub
      ((Complex.ofRealCLM.contDiff.comp hb).mul contDiff_const))) (contDiff_const.mul hc)

/-- The curves are closed. -/
theorem periodic_curve (u ε : ℝ) (k : Fin n) :
    Function.Periodic (curve w u ε k) (2 * Real.pi) := fun t => by
  have e : Function.minimalPeriod (strandPerm w) k * (t + 2 * Real.pi) =
      Function.minimalPeriod (strandPerm w) k * t +
        ((Function.minimalPeriod (strandPerm w) k : ℕ) : ℤ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [curve, e, point_add_int_mul, spacePoint_add_int_mul, zpow_natCast, pow_minimalPeriod_apply,
    curve]

/-- The strands keep off the axis. -/
theorem point_sub_re_lt (u : ℝ) (k : Fin n) (θ a : ℝ) :
    (point w u k θ - (a : ℂ) * Complex.I).re < n := by
  have := (strand_re_mem w ((strandPerm w ^ ⌊θ / (2 * Real.pi)⌋) k)
    (w.length * ((1 + u ^ 2) * Int.fract (θ / (2 * Real.pi)) - u ^ 2 / 2))).2
  simp only [point, Complex.sub_re, Complex.re_ofReal_mul, Complex.I_re]
  linarith

/-- Copies at heights less than `1` apart meet only in the same point. -/
theorem eq_of_curve_eq {u ε ε' : ℝ} (h : |ε - ε'| < 1) {k : Fin n} {s t : ℝ}
    (e : curve w u ε k s = curve w u ε' k t) : ε = ε' ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  obtain ⟨hp, j, hj⟩ :=
    eq_of_spacePoint_eq (point_sub_re_lt w u k _ _).le (point_sub_re_lt w u k _ _) e
  rw [hj, point_add_int_mul] at hp
  have hd : point w u ((strandPerm w ^ j) k) (Function.minimalPeriod (strandPerm w) k * t) -
      point w u k (Function.minimalPeriod (strandPerm w) k * t) =
        ((ε - ε' : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination hp
  have hk : (strandPerm w ^ j) k = k := by
    by_contra hk
    have h1 := one_le_norm_point_sub w u hk (Function.minimalPeriod (strandPerm w) k * t)
    rw [hd, norm_mul, Complex.norm_I, mul_one, Complex.norm_real] at h1
    exact absurd h1 (not_le.2 h)
  refine ⟨?_, ?_⟩
  · rw [hk, sub_self, eq_comm, mul_eq_zero, or_iff_left Complex.I_ne_zero] at hd
    exact sub_eq_zero.1 (Complex.ofReal_eq_zero.1 hd)
  · obtain ⟨m, rfl⟩ := minimalPeriod_dvd_of_zpow_apply _ _ hk
    have hN : (Function.minimalPeriod (strandPerm w) k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (minimalPeriod_pos _ k).ne'
    refine ⟨m, mul_left_cancel₀ hN ?_⟩
    push_cast at hj
    linear_combination hj

/-- The linking integral of a curve with a copy does not depend on the stage and the height. -/
theorem linkingIntegral_curve {ε ε' : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hε' : ε' ∈ Ioo (0 : ℝ) 1)
    (k : Fin n) : Knot.linkingIntegral (curve w 0 0 k) (curve w 0 ε k) =
      Knot.linkingIntegral (curve w 1 0 k) (curve w 1 ε' k) := by
  have key := Knot.linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := fun u => curve w u 0 k)
    (g₂ := fun u => curve w u (AffineMap.lineMap ε ε' u) k) (u := 0) (u' := 1)
    ((contDiff_curve w contDiff_fst contDiff_const contDiff_snd k).of_le
      (WithTop.coe_le_coe.2 le_top))
    ((contDiff_curve w contDiff_fst (by simp only [AffineMap.lineMap_apply_ring']; fun_prop)
      contDiff_snd k).of_le (WithTop.coe_le_coe.2 le_top))
    (fun u => periodic_curve w u _ k) (fun u => periodic_curve w u _ k) fun u hu s t h => by
      rw [uIcc_of_le zero_le_one] at hu
      have hm : AffineMap.lineMap ε ε' u ∈ Ioo (0 : ℝ) 1 :=
        (convex_Ioo (0 : ℝ) 1).lineMap_mem hε hε' hu
      exact hm.1.ne (eq_of_curve_eq w (by rw [zero_sub, abs_neg, abs_of_pos hm.1]; exact hm.2) h).1
  simpa using key

/-- The linking integral of a drawn curve with a copy. -/
theorem linkingIntegral_drawn {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (k : Fin n) :
    Knot.linkingIntegral (curve w 1 0 k) (curve w 1 ε k) =
      4 * Real.pi * linkingMatrix w (Component.mk w k) (Component.mk w k) := by
  classical
  -- base slots for all cycles, among them `k`
  obtain ⟨i, hi, -⟩ := existsUnique_sameCycle_cycleMin (strandPerm w) k
  set g := Function.update (cycleMin (strandPerm w)) i k with hgdef
  have hgi : g i = k := Function.update_self ..
  have hsc : ∀ c, (strandPerm w).SameCycle (cycleMin (strandPerm w) c) (g c) := fun c => by
    rcases eq_or_ne c i with rfl | h
    · rwa [hgi]
    · rw [hgdef, Function.update_of_ne h]
  have hg : ∀ l, ∃! c, (strandPerm w).SameCycle (g c) l := fun l =>
    (existsUnique_congr fun c => ⟨(hsc c).symm.trans, (hsc c).trans⟩).1
      (existsUnique_sameCycle_cycleMin (strandPerm w) l)
  have hC := isClosedBraidFrom_closedBraid w g hg
  obtain ⟨ε₀, hε₀, h⟩ := IsClosedBraidFrom.exists_pos_linkingIntegral_pushoff_eq
    (K := upright (closedBraid w g hg) (IsClosedBraid.isBraided ⟨g, hC⟩)) hC
    (isBlackboard_upright _ _) i
  have key := h (min ε₀ (1 / 2)) (by positivity) (min_le_left _ _)
  rw [hgi] at key
  rw [← linkingIntegral_curve w (ε := min ε₀ (1 / 2))
    ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩ hε, ← key]
  have e : ∀ a t, curve w 0 a k t = closedBraid w g hg i t + a • EuclideanSpace.single 2 1 :=
    fun a t => by
      rw [closedBraid_apply, hgi, ← pagePos_point_zero]
      ext j
      fin_cases j <;> simp [curve, spacePoint, cyl, pagePos, sub_eq_neg_add]
  exact congrArg₂ _ (funext fun t => (e 0 t).trans (by simp)) (funext fun t => e _ t)

/-- The curves are immersed. -/
theorem deriv_curve_ne_zero (u ε : ℝ) (k : Fin n) (t : ℝ) : deriv (curve w u ε k) t ≠ 0 :=
  deriv_cyl_ne_zero (P := fun θ => pagePos n (point w u k θ - (ε : ℂ) * Complex.I))
    ((contDiff_pagePos n).comp (((contDiff_point w k).comp
      (contDiff_const.prodMk contDiff_id)).sub contDiff_const))
    (fun θ => sub_pos.2 (point_sub_re_lt w u k θ ε))
    (Nat.cast_pos.2 (minimalPeriod_pos (strandPerm w) k)) t

end Paced

open Paced in
/-- **A drawn closed curve and its copy pushed up** form a link, and their linking number is the
entry of the linking matrix. -/
theorem exists_drawnPair (k : Fin n) : ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
    (∀ (j : Fin 2) (s : ℝ), K j s = spacePoint n
      (drawnPoint w k (Function.minimalPeriod (strandPerm w) k * s) - ((j : ℕ) / 8 : ℝ) * Complex.I)
      (Function.minimalPeriod (strandPerm w) k * s)) ∧
    K.toSphere.sphereLinkingNumber 0 1 =
      linkingMatrix w (Component.mk w k) (Component.mk w k) := by
  have hd : ∀ i j : Fin 2, |(((i : ℕ) : ℝ) / 8 - ((j : ℕ) : ℝ) / 8)| < 1 := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [abs_lt]
  have hinj : ∀ (i j : Fin 2) (s t : ℝ),
      curve w 1 (((i : ℕ) : ℝ) / 8) k s = curve w 1 (((j : ℕ) : ℝ) / 8) k t →
        i = j ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := fun i j s t h => by
    obtain ⟨e, hm⟩ := eq_of_curve_eq w (hd i j) h
    exact ⟨Fin.ext (by exact_mod_cast (div_left_inj' (by norm_num : (8 : ℝ) ≠ 0)).1 e), hm⟩
  let K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
    Knot.Link.ofContDiff (fun j => curve w 1 (((j : ℕ) : ℝ) / 8) k)
      (fun j => contDiff_curve w contDiff_const contDiff_const contDiff_id k)
      (fun j => periodic_curve w 1 _ k) (fun j => deriv_curve_ne_zero w 1 _ k) hinj
  have hK : ∀ j, (⇑K) j = curve w 1 (((j : ℕ) : ℝ) / 8) k := fun _ => rfl
  refine ⟨K, fun j s => ?_, ?_⟩
  · rw [hK, curve, point_one]
  · rw [Knot.Link.sphereLinkingNumber_toSphere]
    refine Knot.Link.linkingNumber_eq_of_linkingIntegral_eq _ (by decide) ?_
    rw [← linkingIntegral_drawn w (ε := 1 / 8) (by norm_num) k, hK, hK]
    norm_num

/-- A point of the curve lies over the slot, at most an eighth of a turn from the angle `0`, or on
the drawn arc from the slot to itself, and so do the points above and below it. -/
theorem exists_drawn_eq (k : Fin n) (θ : ℝ) : ∃ t ∈ Icc (0 : ℝ) 1,
    (∀ z : ℝ, spacePoint n (drawnPoint w k θ - (z / 8 : ℝ) * Complex.I) θ =
      spacePoint n (k.val - (z / 8 : ℝ) * Complex.I) (Real.pi / 4 * (1 - 2 * t))) ∨
    ∀ z : ℝ, spacePoint n (drawnPoint w k θ - (z / 8 : ℝ) * Complex.I) θ =
      drawnArc w k (Function.minimalPeriod (strandPerm w) k) (1 / 2, t, z) := by
  have hpi := Real.pi_pos
  set N := Function.minimalPeriod (strandPerm w) k
  have hN : 0 < N := minimalPeriod_pos _ k
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  -- remove whole runs through the curve
  obtain ⟨m, ⟨h1, h2⟩, -⟩ := existsUnique_sub_zsmul_mem_Ico (mul_pos hN' Real.two_pi_pos) θ
    (-(Real.pi / 4))
  obtain ⟨θ', hθ⟩ : ∃ θ', θ = θ' + ((m * N : ℤ) : ℝ) * (2 * Real.pi) :=
    ⟨θ - m • (N * (2 * Real.pi)), by simp [zsmul_eq_mul]; ring⟩
  have hm : m • ((N : ℝ) * (2 * Real.pi)) = ((m * N : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [hm, hθ, add_sub_cancel_right] at h1 h2
  have hk : (strandPerm w ^ (m * N : ℤ)) k = k := by
    rw [mul_comm, zpow_mul, zpow_natCast]
    exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (pow_minimalPeriod_apply _ k) m
  have e : ∀ z : ℝ, spacePoint n (drawnPoint w k θ - (z / 8 : ℝ) * Complex.I) θ =
      spacePoint n (drawnPoint w k θ' - (z / 8 : ℝ) * Complex.I) θ' := fun z => by
    rw [hθ, Exact.drawnPoint_add_int_mul, hk, spacePoint_add_int_mul]
  rcases le_or_gt θ' (Real.pi / 4) with h | h
  · have h3 := (div_le_one (by positivity : 0 < Real.pi / 4)).2 h
    have h4 := (le_div_iff₀ (by positivity : 0 < Real.pi / 4)).2
      (show -1 * (Real.pi / 4) ≤ θ' by linarith)
    refine ⟨(1 - θ' / (Real.pi / 4)) / 2, ⟨by linarith, by linarith⟩, .inl fun z => ?_⟩
    rw [e, Exact.drawnPoint_of_abs_le w k (abs_le.2 ⟨by linarith, by linarith⟩)]
    congr 1
    field_simp
    ring
  · obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Icc (0 : ℝ) 1, drawnAngle N t = θ' := by
      refine intermediate_value_Icc zero_le_one
        (Exact.contDiff_drawnAngle N).continuous.continuousOn ?_
      rw [(Exact.drawnAngle_near_ends N).1 0 (by norm_num),
        (Exact.drawnAngle_near_ends N).2 1 (by norm_num)]
      constructor <;> linarith
    refine ⟨1 - t, ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, .inr fun z => ?_⟩
    rw [e, drawnArc]
    simp

end FieldTheoryResults.SurgeryHQFT

end

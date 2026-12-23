/-
The charts of a space glued from squares: inside a square, on a side, at a point of corners.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Squares.Chart
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The charts of glued squares

A small disc inside a square is a chart, two half discs on glued sides make one, and the quarter
discs at the `n` corners of one point make one by the branches of the power `4 / n`.

## Main definitions

* `FloerTheory.BorderedUniqueness.SquareGluing.order`: the number of corners at a point.
* `FloerTheory.BorderedUniqueness.SquareGluing.branch`: the branches.

## Main results

* `FloerTheory.BorderedUniqueness.SquareGluing.isPieceSystem_inner`, `isPieceSystem_side`,
  `isPieceSystem_vert`: the three kinds of pieces.
-/

noncomputable section

open Set Metric Complex Topology
open scoped Real

namespace FloerTheory.BorderedUniqueness

/-- Two corners of a square are at distance one at least. -/
theorem one_le_dist_vertex {k k' : ZMod 4} (h : k ≠ k') : 1 ≤ dist (vertex k) (vertex k') := by
  rw [dist_eq]
  rcases zmod_four_cases k with rfl | rfl | rfl | rfl <;>
    rcases zmod_four_cases k' with rfl | rfl | rfl | rfl <;>
    first
      | exact absurd rfl h
      | (refine le_trans ?_ (abs_re_le_norm _)
         simp [vertex, sidePoint, turn_zero, turn_one, turn_two, turn_three]
         norm_num; done)
      | (refine le_trans ?_ (abs_im_le_norm _)
         simp [vertex, sidePoint, turn_zero, turn_one, turn_two, turn_three]
         norm_num; done)

/-- Points of two sides away from their ends are apart. -/
theorem two_mul_lt_dist_sidePoint {k k' : ZMod 4} (h : k ≠ k') {a b r : ℝ}
    (ha : 2 * r < a ∧ 2 * r < 1 - a) (hb : 2 * r < b ∧ 2 * r < 1 - b) :
    2 * r < dist (sidePoint k a) (sidePoint k' b) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  rw [dist_eq]
  rcases zmod_four_cases k with rfl | rfl | rfl | rfl <;>
    rcases zmod_four_cases k' with rfl | rfl | rfl | rfl <;>
    first
      | exact absurd rfl h
      | (refine lt_of_lt_of_le ?_ (abs_re_le_norm _)
         simp [sidePoint, turn_zero, turn_one, turn_two, turn_three, lt_abs]
         first
           | (left; linarith)
           | (right; linarith))
      | (refine lt_of_lt_of_le ?_ (abs_im_le_norm _)
         simp [sidePoint, turn_zero, turn_one, turn_two, turn_three, lt_abs]
         first
           | (left; linarith)
           | (right; linarith))

namespace SquareGluing

variable {Q : Type} (S : SquareGluing Q)

/-- Near a point of a side the square has only inner points and points of that side. -/
theorem point_cases_side {s : Q × ZMod 4} {t r : ℝ} (ht : r < t) (ht' : r < 1 - t)
    {p : S.Point} (hp : p ∈ S.disc s.1 (sidePoint s.2 t) r) :
    0 ≤ (cornerCoord s.2 p.2.1).im ∧ (p.2.1 ∈ openSquare ↔ 0 < (cornerCoord s.2 p.2.1).im) ∧
      ((cornerCoord s.2 p.2.1).im = 0 → ∃ u : Icc (0 : ℝ) 1, (u : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
        p = S.side s u ∧ |(u : ℝ) - t| ≤ r ∧ cornerCoord s.2 p.2.1 = (u : ℝ)) := by
  obtain ⟨hre, him⟩ := (cornerCoord_re_im s.2 p.2.1).1.1 p.2.2
  set w := cornerCoord s.2 p.2.1 with hw
  have hn : ‖w - (t : ℂ)‖ ≤ r := by
    rw [hw, ← cornerCoord_sidePoint s.2 t, norm_cornerCoord_sub]
    exact hp.2
  have h1 := (abs_re_le_norm _).trans hn
  have h2 := (abs_im_le_norm _).trans hn
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero] at h1 h2
  rw [abs_le] at h1 h2
  refine ⟨him.1, ?_, fun h0 => ?_⟩
  · rw [(cornerCoord_re_im s.2 p.2.1).2]
    exact ⟨fun h => h.2.1, fun h => ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h,
      by linarith [h2.2]⟩⟩
  · refine ⟨⟨w.re, hre⟩, ⟨show (0 : ℝ) < w.re by linarith [h1.1],
      show w.re < 1 by linarith [h1.2]⟩, S.point_ext hp.1 ?_,
      abs_le.2 h1, Complex.ext rfl (by simpa using h0)⟩
    refine cornerCoord_injective s.2 ?_
    rw [← hw]
    show w = cornerCoord s.2 (sidePoint s.2 w.re)
    rw [cornerCoord_sidePoint]
    exact Complex.ext rfl (by simpa using h0)

/-- A disc inside a square is a piece by itself. -/
theorem isPieceSystem_inner (q : Q) {z₀ : ℂ} {r : ℝ} (h : closedBall z₀ r ⊆ openSquare) :
    S.IsPieceSystem (fun _ : Unit => q) (fun _ => z₀) r (fun _ z => z - z₀) r where
  continuousOn _ := (continuous_id.sub continuous_const).continuousOn
  agree _ _ p hp p' hp' := by
    rw [sub_left_inj, S.pt_eq_pt_inner (h (mem_closedBall.2 hp.2))]
    exact ⟨fun e => S.point_ext (hp'.1.trans hp.1.symm) e.symm, fun e => e ▸ rfl⟩
  norm_iff _ p _ := by rw [dist_eq]
  surj w hw := by
    rw [mem_ball_zero_iff] at hw
    have hd : dist (w + z₀) z₀ < r := by rwa [dist_eq, add_sub_cancel_right]
    exact ⟨(), ⟨q, ⟨w + z₀, openSquare_subset_square (h (mem_closedBall.2 hd.le))⟩⟩, ⟨rfl, hd⟩,
      add_sub_cancel_right _ _⟩
  saturated i p hp p' he :=
    ⟨(), (S.pt_eq_pt_inner (h (mem_closedBall.2 hp.2.le))).1 he.symm ▸ hp⟩

/-- The squares on the two sides of a point of a side. -/
def sideSquare (s : Q × ZMod 4) (b : Bool) : Q × ZMod 4 :=
  bif b then S.pair s else s

/-- The times of a point of a side on the two sides. -/
def sideTime (t : ℝ) (b : Bool) : ℝ :=
  bif b then 1 - t else t

/-- The coordinate on the two sides of a point of a side. -/
def sideFun (s : Q × ZMod 4) (t : ℝ) (b : Bool) (z : ℂ) : ℂ :=
  (bif b then -1 else 1) * (cornerCoord (S.sideSquare s b).2 z - sideTime t b)

theorem norm_sideFun (s : Q × ZMod 4) (t : ℝ) (b : Bool) (z : ℂ) :
    ‖S.sideFun s t b z‖ = dist z (sidePoint (S.sideSquare s b).2 (sideTime t b)) := by
  rw [sideFun, norm_mul, ← cornerCoord_sidePoint (S.sideSquare s b).2 (sideTime t b),
    norm_cornerCoord_sub]
  cases b <;> simp

theorem pair_sideSquare (s : Q × ZMod 4) (b : Bool) :
    S.pair (S.sideSquare s b) = S.sideSquare s (!b) := by
  cases b <;> simp [sideSquare, S.pair_pair]

/-- Two half discs at a point of a side are pieces of one chart. -/
theorem isPieceSystem_side (s : Q × ZMod 4) {t r : ℝ} (hr : 0 ≤ r) (h2t : 2 * r < t)
    (h2t' : 2 * r < 1 - t) :
    S.IsPieceSystem (fun b => (S.sideSquare s b).1)
      (fun b => sidePoint (S.sideSquare s b).2 (sideTime t b)) r (S.sideFun s t) r := by
  have ht : r < t := by linarith
  have ht' : r < 1 - t := by linarith
  have h2b : ∀ b, 2 * r < sideTime t b ∧ 2 * r < 1 - sideTime t b := fun b => by
    cases b
    · exact ⟨h2t, h2t'⟩
    · exact ⟨h2t', by simpa [sideTime] using h2t⟩
  have hb : ∀ b, r < sideTime t b ∧ r < 1 - sideTime t b := fun b => by
    cases b
    · exact ⟨ht, ht'⟩
    · exact ⟨ht', by simpa [sideTime] using ht⟩
  have hdata : ∀ b, ∀ p ∈ S.disc (S.sideSquare s b).1
      (sidePoint (S.sideSquare s b).2 (sideTime t b)) r,
      (p.2.1 ∈ openSquare ∧ 0 < (bif b then -1 else 1) * (S.sideFun s t b p.2.1).im) ∨
      ∃ u : Icc (0 : ℝ) 1, (u : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ p = S.side (S.sideSquare s b) u ∧
        |(u : ℝ) - sideTime t b| ≤ r ∧
        S.sideFun s t b p.2.1 = ((bif b then sideTime t b - u else u - sideTime t b : ℝ) : ℂ) := by
    intro b p hp
    obtain ⟨h1, h2, h3⟩ := S.point_cases_side (hb b).1 (hb b).2 hp
    rcases h1.eq_or_lt with h0 | h0
    · obtain ⟨u, hu, rfl, hd, hw⟩ := h3 h0.symm
      refine Or.inr ⟨u, hu, rfl, hd, ?_⟩
      rw [sideFun, hw]
      cases b <;> simp
    · refine Or.inl ⟨h2.2 h0, ?_⟩
      cases b <;> simpa [sideFun] using h0
  have hrange : ∀ b, ∀ u : Icc (0 : ℝ) 1, |(u : ℝ) - sideTime t b| ≤ r →
      |(flipTime u : ℝ) - sideTime t (!b)| ≤ r := by
    intro b u hu
    rw [show (flipTime u : ℝ) = 1 - u from rfl, abs_sub_comm]
    cases b <;> simp only [sideTime, Bool.not_false, Bool.not_true, cond_true, cond_false] at hu ⊢
    · rwa [show 1 - t - (1 - (u : ℝ)) = u - t by ring]
    · rwa [show t - (1 - (u : ℝ)) = u - (1 - t) by ring]
  have hmem : ∀ b, ∀ u : Icc (0 : ℝ) 1, |(u : ℝ) - sideTime t b| ≤ r →
      S.side (S.sideSquare s b) u ∈ S.disc (S.sideSquare s b).1
        (sidePoint (S.sideSquare s b).2 (sideTime t b)) r := fun b u hu => ⟨rfl, by
    rw [← norm_cornerCoord_sub (S.sideSquare s b).2, S.side_coe, cornerCoord_sidePoint,
      cornerCoord_sidePoint, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    exact hu⟩
  refine ⟨fun b => ?_, ?_, fun b p _ => by rw [norm_sideFun], ?_, ?_⟩
  · exact (continuous_const.mul (((continuous_id.sub continuous_const).div_const _).sub
      continuous_const)).continuousOn
  · intro b b' p hp p' hp'
    constructor
    · intro he
      rcases eq_or_ne b b' with rfl | hne
      · rw [show p = p' from S.point_ext (hp.1.trans hp'.1.symm) ?_]
        refine cornerCoord_injective (S.sideSquare s b).2 ?_
        cases b <;> simpa [sideFun] using he
      · rcases hdata b p hp with ⟨-, hi⟩ | ⟨u, hu, rfl, hd, hF⟩ <;>
          rcases hdata b' p' hp' with ⟨-, hi'⟩ | ⟨u', hu', rfl, hd', hF'⟩
        · rw [he] at hi
          cases b <;> cases b' <;> simp at hne hi hi' <;> linarith
        · rw [he, hF'] at hi
          simp at hi
        · rw [← he, hF] at hi'
          simp at hi'
        · rw [hF, hF', ofReal_inj] at he
          refine (S.pt_eq_pt_side hu).2 (Or.inr ?_)
          rw [S.pair_sideSquare, show (!b) = b' by cases b <;> cases b' <;> simp at hne ⊢,
            show u' = flipTime u from ?_]
          refine Subtype.ext (show (u' : ℝ) = 1 - u from ?_)
          cases b <;> cases b' <;> simp [sideTime] at hne he ⊢ <;> linarith
    · intro he
      rcases hdata b p hp with ⟨hi, -⟩ | ⟨u, hu, rfl, hd, hF⟩
      · obtain rfl := (S.pt_eq_pt_inner hi).1 he
        have hbb : b = b' := by
          by_contra hne
          rcases hdata b p' hp with ⟨-, h1⟩ | ⟨u, hu, e, -, -⟩
          · rcases hdata b' p' hp' with ⟨-, h2⟩ | ⟨u, hu, e, -, -⟩
            · have hk : (S.sideSquare s b).2 = (S.sideSquare s b').2 := by
                by_contra hk
                have t1 := dist_triangle_left (sidePoint (S.sideSquare s b).2 (sideTime t b))
                  (sidePoint (S.sideSquare s b').2 (sideTime t b')) p'.2.1
                linarith [two_mul_lt_dist_sidePoint hk (h2b b) (h2b b'), hp.2, hp'.2]
              have e : S.sideSquare s b = S.sideSquare s b' :=
                Prod.ext (hp.1.symm.trans hp'.1) hk
              cases b <;> cases b' <;> simp at hne <;> simp [sideSquare] at e
              · exact S.pair_ne s e.symm
              · exact S.pair_ne s e
            · exact absurd hi (e ▸ sidePoint_notMem_openSquare _ _)
          · exact absurd hi (e ▸ sidePoint_notMem_openSquare _ _)
        subst hbb
        rfl
      · rcases (S.pt_eq_pt_side hu).1 he with rfl | rfl
        · have hbb : b = b' := by
            by_contra hne
            obtain ⟨-, h2, -⟩ := S.point_cases_side (hb b').1 (hb b').2 hp'
            obtain ⟨h1, -, h3⟩ := S.point_cases_side (hb b').1 (hb b').2 hp'
            rcases h1.eq_or_lt with h0 | h0
            · obtain ⟨u', -, e, -, -⟩ := h3 h0.symm
              have e' := (S.side_inj hu e.symm).1
              cases b <;> cases b' <;> simp at hne <;> simp [sideSquare] at e'
              · exact S.pair_ne s e'
              · exact S.pair_ne s e'.symm
            · exact absurd (h2.2 h0) (sidePoint_notMem_openSquare _ _)
          subst hbb
          rfl
        · have hbb : b' = !b := by
            by_contra hne
            obtain rfl : b' = b := by cases b <;> cases b' <;> simp at hne ⊢
            obtain ⟨h1, h2, h3⟩ := S.point_cases_side (hb b').1 (hb b').2 hp'
            rcases h1.eq_or_lt with h0 | h0
            · obtain ⟨u', -, e, -, -⟩ := h3 h0.symm
              exact S.pair_ne _ (S.side_inj (flipTime_mem hu) e.symm).1.symm
            · exact absurd (h2.2 h0) (sidePoint_notMem_openSquare _ _)
          subst hbb
          rw [hF, S.pair_sideSquare, sideFun, S.side_coe, cornerCoord_sidePoint,
            show (flipTime u : ℝ) = 1 - u from rfl]
          cases b <;> simp [sideTime]; ring
  · intro w hw
    rw [mem_ball_zero_iff] at hw
    obtain ⟨b, hb'⟩ : ∃ b : Bool, 0 ≤ (bif b then -1 else 1 : ℝ) * w.im := by
      rcases le_total 0 w.im with h | h
      · exact ⟨false, by simpa using h⟩
      · exact ⟨true, by simpa using h⟩
    set k := (S.sideSquare s b).2
    set v : ℂ := (bif b then -1 else 1) * w + sideTime t b with hv
    set z := vertex k + turn k * v
    have hc : cornerCoord k z = v := by
      rw [cornerCoord, add_sub_cancel_left, mul_div_cancel_left₀ _ (turn_ne_zero k)]
    have h1 : |w.re| < r := (abs_re_le_norm w).trans_lt hw
    have h2 : |w.im| < r := (abs_im_le_norm w).trans_lt hw
    rw [abs_lt] at h1 h2
    have hz : z ∈ square := by
      rw [(cornerCoord_re_im k z).1, hc, hv]
      have := hb b
      cases b <;> simp [sideTime] at this hb' ⊢ <;>
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
    have hF : S.sideFun s t b z = w := by
      rw [sideFun, hc, hv]
      cases b <;> simp
    refine ⟨b, ⟨_, ⟨z, hz⟩⟩, ⟨rfl, ?_⟩, hF⟩
    rw [← norm_sideFun, hF]
    exact hw
  · intro b p hp p' he
    rcases hdata b p (S.openDisc_subset_disc _ _ _ hp) with ⟨hi, -⟩ | ⟨u, hu, rfl, hd, hF⟩
    · exact ⟨b, (S.pt_eq_pt_inner hi).1 he.symm ▸ hp⟩
    · rcases (S.pt_eq_pt_side hu).1 he.symm with rfl | rfl
      · exact ⟨b, hp⟩
      · refine ⟨!b, ?_, ?_⟩
        · rw [← S.pair_sideSquare]; rfl
        · have h := hp.2
          rw [← norm_sideFun, hF] at h
          rw [← norm_sideFun, S.pair_sideSquare, sideFun, S.side_coe, cornerCoord_sidePoint,
            show (flipTime u : ℝ) = 1 - u from rfl]
          refine lt_of_eq_of_lt ?_ h
          cases b <;> simp [sideTime] ;
            congr 1; ring

/-! ### The point of corners -/

/-- The number of corners at the point of a corner. -/
def order (c : Q × ZMod 4) : ℕ :=
  Function.minimalPeriod S.rot c

/-- The branch of the coordinate on the corner with the number `i`. -/
def branch (n i : ℕ) (w : ℂ) : ℂ :=
  exp (((4 / n * (i * (π / 2)) : ℝ) : ℂ) * I) * w ^ ((4 / n : ℝ) : ℂ)

theorem norm_branch {n : ℕ} (i : ℕ) (w : ℂ) :
    ‖branch n i w‖ = ‖w‖ ^ (4 / n : ℝ) := by
  rw [branch, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_cpow_real]

theorem branch_polar (n i : ℕ) (w : ℂ) :
    branch n i w = ((‖w‖ ^ (4 / n : ℝ) : ℝ) : ℂ) *
      exp (((4 / n * (i * (π / 2) + arg w) : ℝ) : ℂ) * I) := by
  rw [branch, cpow_ofReal, exp_mul_I, exp_mul_I]
  have key : ∀ a b : ℝ, (Complex.cos a + Complex.sin a * I) * (Complex.cos b + Complex.sin b * I) =
      Complex.cos ((a + b : ℝ) : ℂ) + Complex.sin ((a + b : ℝ) : ℂ) * I := fun a b => by
    rw [← exp_mul_I, ← exp_mul_I, ← exp_mul_I, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [mul_left_comm]
  congr 1
  rw [show (Real.cos (arg w * (4 / n)) : ℂ) = Complex.cos ((arg w * (4 / n) : ℝ) : ℂ) from
      ofReal_cos _, show (Real.sin (arg w * (4 / n)) : ℂ) = Complex.sin ((arg w * (4 / n) : ℝ) : ℂ)
      from ofReal_sin _, key]
  congr 3 <;> ring_nf

/-- The branches fit together at the common side of two corners. -/
theorem branch_succ {n : ℕ} (hn : 0 < n) (i : ℕ) {R : ℝ} (hR : 0 < R) :
    branch n i (I * R) = branch n ((i + 1) % n) R := by
  have e1 : arg (I * R : ℂ) = π / 2 := by rw [mul_comm, arg_real_mul _ hR, arg_I]
  rw [branch_polar n i, branch_polar n _, e1,
    arg_ofReal_of_nonneg hR.le, norm_mul, norm_I, one_mul]
  congr 1
  refine exp_eq_exp_iff_exists_int.2 ⟨((i + 1) / n : ℕ), ?_⟩
  have h : ((i : ℝ) + 1) = ((i + 1) % n : ℕ) + n * ((i + 1) / n : ℕ) := by
    exact_mod_cast (Nat.mod_add_div (i + 1) n).symm
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have key : (4 / n * (i * (π / 2) + π / 2) : ℝ) =
      4 / n * (((i + 1) % n : ℕ) * (π / 2) + 0) + ((i + 1) / n : ℕ) * (2 * π) := by
    rw [show (i : ℝ) * (π / 2) + π / 2 = ((i : ℝ) + 1) * (π / 2) by ring, h]
    field_simp
    ring
  rw [key]
  generalize (i + 1) % n = a
  generalize (i + 1) / n = N
  push_cast
  ring

theorem iterate_mod_order (c : Q × ZMod 4) (i : ℕ) :
    S.rot^[i % S.order c] c = S.rot^[i] c :=
  Function.iterate_mod_minimalPeriod_eq

theorem sameCycle_iterate (c : Q × ZMod 4) (i j : ℕ) :
    S.rot.SameCycle (S.rot^[i] c) (S.rot^[j] c) := by
  rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow]
  exact (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.sameCycle_pow_right.2 (.refl _ _)))

theorem iterate_inj {c : Q × ZMod 4} {i j : ℕ} (hi : i < S.order c) (hj : j < S.order c)
    (h : S.rot^[i] c = S.rot^[j] c) : i = j :=
  (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).1 h

/-- The corners at one point, each once. -/
def cornerAt (c : Q × ZMod 4) (i : Fin (S.order c)) : Q × ZMod 4 :=
  S.rot^[i] c

theorem cornerAt_injective (c : Q × ZMod 4) : Function.Injective (S.cornerAt c) := fun i j h =>
  Fin.ext (S.iterate_inj i.2 j.2 h)

/-- The coordinate at the point of a corner on the corner with the number `i`. -/
def vertFun (c : Q × ZMod 4) (i : Fin (S.order c)) (z : ℂ) : ℂ :=
  branch (S.order c) i (cornerCoord (S.cornerAt c i).2 z)

theorem norm_vertFun (c : Q × ZMod 4) (i : Fin (S.order c)) (z : ℂ) :
    ‖S.vertFun c i z‖ = dist z (vertex (S.cornerAt c i).2) ^ (4 / S.order c : ℝ) := by
  rw [vertFun, norm_branch, norm_cornerCoord]

variable [Finite Q]

theorem order_pos (c : Q × ZMod 4) : 0 < S.order c :=
  Function.minimalPeriod_pos_of_mem_periodicPts (S.rot.injective.mem_periodicPts c)

theorem exists_iterate_eq {c c' : Q × ZMod 4} (h : S.rot.SameCycle c c') :
    ∃ i < S.order c, S.rot^[i] c = c' := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  exact ⟨i % S.order c, Nat.mod_lt _ (S.order_pos c), by
    rw [S.iterate_mod_order, Equiv.Perm.coe_pow]⟩

theorem cornerAt_next (c : Q × ZMod 4) (i : Fin (S.order c)) :
    S.cornerAt c ⟨(i + 1) % S.order c, Nat.mod_lt _ (S.order_pos c)⟩ =
      S.rot (S.cornerAt c i) := by
  rw [cornerAt, S.iterate_mod_order, Function.iterate_succ_apply']
  rfl

theorem exists_cornerAt_rot_eq (c : Q × ZMod 4) (i : Fin (S.order c)) :
    ∃ j, S.rot (S.cornerAt c j) = S.cornerAt c i := by
  have := S.order_pos c
  refine ⟨⟨(i + (S.order c - 1)) % S.order c, Nat.mod_lt _ this⟩, ?_⟩
  rw [cornerAt, cornerAt, S.iterate_mod_order, ← Function.iterate_succ_apply' S.rot,
    Nat.succ_eq_add_one,
    show (i : ℕ) + (S.order c - 1) + 1 = i + S.order c by omega, ← S.iterate_mod_order,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

variable {S} in
omit [Finite Q] in
theorem eq_of_mem_disc {c : Q × ZMod 4} {r : ℝ} (hr : r < 1 / 2) {i j : Fin (S.order c)}
    {p : S.Point} (hi : p ∈ S.disc (S.cornerAt c i).1 (vertex (S.cornerAt c i).2) r)
    (hj : p ∈ S.disc (S.cornerAt c j).1 (vertex (S.cornerAt c j).2) r) : i = j := by
  refine S.cornerAt_injective c (Prod.ext (hi.1.symm.trans hj.1) ?_)
  by_contra hk
  have h1 := one_le_dist_vertex hk
  have h2 := dist_triangle_left (vertex (S.cornerAt c i).2) (vertex (S.cornerAt c j).2) p.2.1
  linarith [hi.2, hj.2]

/-- A point of a piece off the centre is glued to one with its coordinate off the imaginary
axis. -/
theorem exists_canonical {c : Q × ZMod 4} {r : ℝ} (hr : r < 1 / 2) {i : Fin (S.order c)}
    {p : S.Point} (hp : p ∈ S.disc (S.cornerAt c i).1 (vertex (S.cornerAt c i).2) r)
    (h0 : p.2.1 ≠ vertex (S.cornerAt c i).2) :
    ∃ (j : Fin (S.order c)) (p' : S.Point),
      p' ∈ S.disc (S.cornerAt c j).1 (vertex (S.cornerAt c j).2) r ∧ S.pt p' = S.pt p ∧
      S.vertFun c j p'.2.1 = S.vertFun c i p.2.1 ∧
      dist p'.2.1 (vertex (S.cornerAt c j).2) = dist p.2.1 (vertex (S.cornerAt c i).2) ∧
      0 < (cornerCoord (S.cornerAt c j).2 p'.2.1).re ∧
      0 ≤ (cornerCoord (S.cornerAt c j).2 p'.2.1).im := by
  set a := S.cornerAt c i
  obtain ⟨⟨hre, hre'⟩, him, him'⟩ := (cornerCoord_re_im a.2 p.2.1).1.1 p.2.2
  rcases hre.eq_or_lt with h | h
  swap
  · exact ⟨i, p, hp, rfl, rfl, rfl, h, him⟩
  set R := (cornerCoord a.2 p.2.1).im with hRdef
  have hw : cornerCoord a.2 p.2.1 = I * R := Complex.ext (by simp [← h]) (by simp [R])
  have hR : 0 < R := lt_of_le_of_ne him fun e => h0 (cornerCoord_injective a.2 (by
    rw [cornerCoord_vertex, hw, ← e]
    simp))
  have hdist : dist p.2.1 (vertex a.2) = R := by
    rw [← norm_cornerCoord, hw]
    simp [abs_of_pos hR]
  have hRr : R ≤ r := hdist ▸ hp.2
  have hu : (1 - R : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set u : Icc (0 : ℝ) 1 := ⟨1 - R, Ioo_subset_Icc_self hu⟩
  have hpe : p = S.side (a.1, a.2 - 1) u := by
    refine S.point_ext hp.1 (cornerCoord_injective a.2 ?_)
    rw [hw, S.side_coe, cornerCoord_sidePoint_sub_one]
    simp [u]
  set j : Fin (S.order c) := ⟨(i + 1) % S.order c, Nat.mod_lt _ (S.order_pos c)⟩
  have hj : S.cornerAt c j = S.pair (a.1, a.2 - 1) := S.cornerAt_next c i
  have hd : cornerCoord (S.cornerAt c j).2 (S.side (S.cornerAt c j) (flipTime u)).2.1 = (R : ℂ) := by
    rw [S.side_coe, cornerCoord_sidePoint]
    simp [u, flipTime]
  refine ⟨j, S.side (S.cornerAt c j) (flipTime u), ⟨rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← norm_cornerCoord, hd]
    simpa [abs_of_pos hR] using hRr
  · rw [hj, hpe, S.pt_side_pair]
  · rw [vertFun, vertFun, hd, hw, branch_succ (S.order_pos c) i hR]
  · rw [← norm_cornerCoord, hd, hdist]
    simp [abs_of_pos hR]
  · simp [hd, hR]
  · simp [hd]

/-- The coordinates of the canonical points take each value once. -/
theorem canonical_inj {c : Q × ZMod 4} {i j : Fin (S.order c)} {w w' : ℂ}
    (hw : 0 < w.re ∧ 0 ≤ w.im) (hw' : 0 < w'.re ∧ 0 ≤ w'.im)
    (he : branch (S.order c) i w = branch (S.order c) j w') : i = j ∧ w = w' := by
  have hn := S.order_pos c
  have hne : ∀ {v : ℂ}, 0 < v.re → v ≠ 0 := fun h e => by simp [e] at h
  have hθ : ∀ {v : ℂ}, 0 < v.re ∧ 0 ≤ v.im → arg v ∈ Ico (0 : ℝ) (π / 2) := fun h =>
    ⟨arg_nonneg_iff.2 h.2, by
      refine lt_of_le_of_ne (arg_le_pi_div_two_iff.2 (Or.inl h.1.le)) fun e => ?_
      have := (arg_eq_pi_div_two_iff.1 e).1
      linarith [h.1]⟩
  have hnorm : ‖w‖ = ‖w'‖ := by
    have e := congrArg (‖·‖) he
    simp only [norm_branch] at e
    exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) (by positivity)).1 e
  rw [branch_polar, branch_polar, hnorm] at he
  have he' := mul_left_cancel₀ (ofReal_ne_zero.2
    (Real.rpow_pos_of_pos (norm_pos_iff.2 (hne hw'.1)) _).ne') he
  obtain ⟨N, hN⟩ := exp_eq_exp_iff_exists_int.1 he'
  have hN' : (4 / S.order c * (i * (π / 2) + arg w) : ℝ) =
      4 / S.order c * (j * (π / 2) + arg w') + N * (2 * π) := by
    have := congrArg im hN
    simpa using this
  obtain ⟨a1, a2⟩ := hθ hw
  obtain ⟨b1, b2⟩ := hθ hw'
  have hn' : (0 : ℝ) < S.order c := by exact_mod_cast hn
  have hi : (i : ℝ) + 1 ≤ S.order c := by exact_mod_cast i.2
  have hj : (j : ℝ) + 1 ≤ S.order c := by exact_mod_cast j.2
  have hdiff : (i : ℝ) * (π / 2) + arg w - (j * (π / 2) + arg w') = N * (S.order c * (π / 2)) := by
    field_simp at hN' ⊢
    linarith
  have hN0 : N = 0 := by
    have hpi : 0 < π / 2 := by positivity
    have f1 : (N : ℝ) < 1 := by
      by_contra hh
      nlinarith [not_lt.1 hh, mul_pos hn' hpi, Nat.cast_nonneg (α := ℝ) (j : ℕ)]
    have f2 : (-1 : ℝ) < N := by
      by_contra hh
      nlinarith [not_lt.1 hh, mul_pos hn' hpi, Nat.cast_nonneg (α := ℝ) (i : ℕ)]
    have : N < 1 := by exact_mod_cast f1
    have : -1 < N := by exact_mod_cast f2
    omega
  rw [hN0, Int.cast_zero, zero_mul] at hdiff
  have hpi : 0 < π / 2 := by positivity
  have hij : i = j := by
    refine Fin.ext ?_
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · have : (i : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      nlinarith
    · exact h
    · have : (j : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
      nlinarith
  subst hij
  refine ⟨rfl, ?_⟩
  rw [← norm_mul_exp_arg_mul_I w, ← norm_mul_exp_arg_mul_I w', hnorm,
    show arg w = arg w' by linarith]

/-- Quarter discs at the corners of one point are pieces of one chart. -/
theorem isPieceSystem_vert (c : Q × ZMod 4) {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) :
    S.IsPieceSystem (fun i => (S.cornerAt c i).1) (fun i => vertex (S.cornerAt c i).2) r
      (S.vertFun c) (r ^ (4 / S.order c : ℝ)) := by
  have hn := S.order_pos c
  have he : (0 : ℝ) < 4 / S.order c := by positivity
  have hcase : ∀ i, ∀ p ∈ S.disc (S.cornerAt c i).1 (vertex (S.cornerAt c i).2) r,
      p.2.1 = vertex (S.cornerAt c i).2 → p = S.vert (S.cornerAt c i) := fun i p hp h =>
    S.point_ext hp.1 h
  have hzero : ∀ i z, S.vertFun c i z = 0 ↔ z = vertex (S.cornerAt c i).2 := fun i z => by
    rw [← norm_eq_zero, norm_vertFun, Real.rpow_eq_zero dist_nonneg he.ne', dist_eq_zero]
  have hbd : ∀ j, ∀ p ∈ S.disc (S.cornerAt c j).1 (vertex (S.cornerAt c j).2) r,
      0 < (cornerCoord (S.cornerAt c j).2 p.2.1).re → 0 ≤ (cornerCoord (S.cornerAt c j).2 p.2.1).im →
      p.2.1 ∈ openSquare ∨ ∃ u : Icc (0 : ℝ) 1, (u : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
        (u : ℝ) < 1 / 2 ∧ p = S.side (S.cornerAt c j) u := by
    intro j p hp hre him
    have hw : ‖cornerCoord (S.cornerAt c j).2 p.2.1‖ ≤ r := by
      rw [norm_cornerCoord]
      exact hp.2
    have h1 := (le_abs_self _).trans ((abs_re_le_norm _).trans hw)
    have h2 := (le_abs_self _).trans ((abs_im_le_norm _).trans hw)
    rcases him.eq_or_lt with h | h
    · right
      refine ⟨⟨_, hre.le, by linarith⟩, ⟨hre, by linarith [h1]⟩, by simp only; linarith,
        S.point_ext hp.1 (cornerCoord_injective (S.cornerAt c j).2 ?_)⟩
      rw [S.side_coe, cornerCoord_sidePoint]
      exact Complex.ext rfl (by simpa using h.symm)
    · left
      rw [(cornerCoord_re_im (S.cornerAt c j).2 _).2]
      exact ⟨⟨hre, by linarith⟩, h, by linarith⟩
  refine ⟨fun i => ?_, ?_, fun i p hp => ?_, ?_, ?_⟩
  · intro z hz
    refine (ContinuousAt.comp (g := branch (S.order c) i) (continuousAt_const.mul
      (continuousAt_cpow_const_of_re_pos (Or.inl ?_) (by simpa using he)))
      ((continuous_id.sub continuous_const).div_const _).continuousAt).continuousWithinAt
    exact ((cornerCoord_re_im _ z).1.1 hz.1).1.1
  · intro i j p hp p' hp'
    rcases eq_or_ne p.2.1 (vertex (S.cornerAt c i).2) with h | h
    · obtain rfl := hcase i p hp h
      rw [(hzero i _).2 h, eq_comm, hzero, S.pt_eq_pt_vert]
      constructor
      · intro h'
        exact ⟨_, S.sameCycle_iterate c i j, hcase j p' hp' h'⟩
      · rintro ⟨b, -, rfl⟩
        by_contra hne
        have := one_le_dist_vertex fun e => hne (congrArg vertex e)
        have h2 := hp'.2
        rw [S.vert_coe] at h2
        linarith
    rcases eq_or_ne p'.2.1 (vertex (S.cornerAt c j).2) with h' | h'
    · obtain rfl := hcase j p' hp' h'
      rw [(hzero j _).2 h', hzero]
      refine ⟨fun e => absurd e h, fun e => absurd ?_ h⟩
      obtain ⟨b, -, rfl⟩ := (S.pt_eq_pt_vert).1 e.symm
      by_contra hne
      have := one_le_dist_vertex fun e => hne (congrArg vertex e)
      have h2 := hp.2
      rw [S.vert_coe] at h2
      linarith
    obtain ⟨a, q, hq, hqp, hqf, -, hq1, hq2⟩ := S.exists_canonical hr hp h
    obtain ⟨b, q', hq', hqp', hqf', -, hq1', hq2'⟩ := S.exists_canonical hr hp' h'
    rw [← hqf, ← hqf', ← hqp, ← hqp']
    constructor
    · intro e
      obtain ⟨rfl, e'⟩ := S.canonical_inj ⟨hq1, hq2⟩ ⟨hq1', hq2'⟩ e
      rw [S.point_ext (hq.1.trans hq'.1.symm) (cornerCoord_injective _ e')]
    · intro e
      suffices q = q' by
        subst this
        rw [eq_of_mem_disc hr hq hq']
      rcases hbd a q hq hq1 hq2 with hi | ⟨u, hu, hu2, rfl⟩
      · exact ((S.pt_eq_pt_inner hi).1 e).symm
      rcases (S.pt_eq_pt_side hu).1 e with e' | e'
      · exact e'.symm
      rcases hbd b q' hq' hq1' hq2' with hi | ⟨u', hu', hu2', rfl⟩
      · exact absurd hi (e' ▸ sidePoint_notMem_openSquare _ _)
      · obtain ⟨-, rfl⟩ := S.side_inj (flipTime_mem hu) e'
        have : (1 : ℝ) - u < 1 / 2 := hu2'
        linarith
  · rw [norm_vertFun]
    exact Real.rpow_lt_rpow_iff dist_nonneg (dist_nonneg.trans hp.2) he
  · intro w hw
    rw [mem_ball_zero_iff] at hw
    set n := S.order c
    rcases eq_or_ne w 0 with rfl | hw0
    · refine ⟨⟨0, hn⟩, S.vert (S.cornerAt c ⟨0, hn⟩), ⟨rfl, ?_⟩, (hzero _ _).2 rfl⟩
      rw [S.vert_coe, dist_self]
      exact hr0
    set θ := toIcoMod Real.two_pi_pos 0 (arg w) * (n / 4) with hθ
    set R := ‖w‖ ^ ((n : ℝ) / 4) with hR
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hmem := toIcoMod_mem_Ico' Real.two_pi_pos (arg w)
    have hθ0 : 0 ≤ θ := mul_nonneg hmem.1 (by positivity)
    have hθn : θ < n * (π / 2) := by
      have := mul_lt_mul_of_pos_right hmem.2 (by positivity : (0 : ℝ) < n / 4)
      rw [hθ]
      linarith
    set i := ⌊θ / (π / 2)⌋₊ with hi
    have hin : i < n := (Nat.floor_lt (by positivity)).2 ((div_lt_iff₀ (by positivity)).2 hθn)
    set ψ := θ - i * (π / 2)
    have hψ0 : 0 ≤ ψ := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < π / 2)).1 (Nat.floor_le
        (by positivity : 0 ≤ θ / (π / 2)))
      simp only [ψ, hi]
      linarith
    have hψ1 : ψ < π / 2 := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < π / 2)).1
        (Nat.lt_floor_add_one (θ / (π / 2)))
      simp only [ψ, hi]
      linarith
    have hR0 : 0 < R := Real.rpow_pos_of_pos (norm_pos_iff.2 hw0) _
    have hRr : R < r := by
      have := Real.rpow_lt_rpow (norm_nonneg w) hw (by positivity : (0 : ℝ) < n / 4)
      rwa [← Real.rpow_mul hr0.le, show (4 / n : ℝ) * (n / 4) = 1 by field_simp,
        Real.rpow_one] at this
    set v : ℂ := R * exp (ψ * I) with hv
    have hvn : ‖v‖ = R := by simp [v, norm_exp_ofReal_mul_I, abs_of_pos hR0]
    have hva : arg v = ψ := by
      rw [hv, arg_real_mul _ hR0, arg_exp_mul_I]
      exact (toIocMod_eq_self _).2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    set a := S.cornerAt c ⟨i, hin⟩
    set z := vertex a.2 + turn a.2 * v
    have hc : cornerCoord a.2 z = v := by
      rw [cornerCoord, add_sub_cancel_left, mul_div_cancel_left₀ _ (turn_ne_zero _)]
    have hz : z ∈ square := by
      rw [(cornerCoord_re_im a.2 z).1, hc]
      have hre : 0 ≤ v.re := by
        simp [v, exp_ofReal_mul_I_re]
        exact mul_nonneg hR0.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
      have him : 0 ≤ v.im := by
        simp [v, exp_ofReal_mul_I_im]
        exact mul_nonneg hR0.le (Real.sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith [Real.pi_pos]))
      have h1 := (le_abs_self _).trans (abs_re_le_norm v)
      have h2 := (le_abs_self _).trans (abs_im_le_norm v)
      exact ⟨⟨hre, by linarith⟩, him, by linarith⟩
    refine ⟨⟨i, hin⟩, ⟨a.1, ⟨z, hz⟩⟩, ⟨rfl, ?_⟩, ?_⟩
    · rw [← norm_cornerCoord]
      show ‖cornerCoord a.2 z‖ < r
      rw [hc, hvn]
      exact hRr
    · show branch n i (cornerCoord a.2 z) = w
      rw [hc, branch_polar, hvn, hva,
        show (i : ℝ) * (π / 2) + ψ = θ by simp only [ψ]; ring]
      conv_rhs => rw [← norm_mul_exp_arg_mul_I w]
      have e1 : R ^ (4 / n : ℝ) = ‖w‖ := by
        rw [hR, ← Real.rpow_mul (norm_nonneg w), show (n : ℝ) / 4 * (4 / n) = 1 by field_simp,
          Real.rpow_one]
      rw [e1]
      congr 1
      refine exp_eq_exp_iff_exists_int.2 ⟨-toIcoDiv Real.two_pi_pos 0 (arg w), ?_⟩
      have e2 : (4 / n * θ : ℝ) = arg w - toIcoDiv Real.two_pi_pos 0 (arg w) * (2 * π) := by
        rw [hθ, toIcoMod, zsmul_eq_mul]
        field_simp
      rw [e2]
      push_cast
      ring
  · intro i p hp p' he'
    rcases eq_or_ne p.2.1 (vertex (S.cornerAt c i).2) with h | h
    · obtain rfl := hcase i p (S.openDisc_subset_disc _ _ _ hp) h
      obtain ⟨b, hb, rfl⟩ := (S.pt_eq_pt_vert).1 he'.symm
      obtain ⟨j, hj, rfl⟩ := S.exists_iterate_eq
        ((show S.rot.SameCycle c (S.cornerAt c i) from S.sameCycle_iterate c 0 i).trans hb)
      refine ⟨⟨j, hj⟩, rfl, ?_⟩
      rw [S.vert_coe, cornerAt, dist_self]
      exact dist_nonneg.trans_lt hp.2
    obtain ⟨a, q, hq, hqp, -, hqd, hq1, hq2⟩ :=
      S.exists_canonical hr (S.openDisc_subset_disc _ _ _ hp) h
    rw [← hqp] at he'
    have hqlt : dist q.2.1 (vertex (S.cornerAt c a).2) < r := hqd ▸ hp.2
    rcases hbd a q hq hq1 hq2 with hi | ⟨u, hu, -, rfl⟩
    · exact ⟨a, (S.pt_eq_pt_inner hi).1 he'.symm ▸ ⟨hq.1, hqlt⟩⟩
    rcases (S.pt_eq_pt_side hu).1 he'.symm with rfl | rfl
    · exact ⟨a, hq.1, hqlt⟩
    · obtain ⟨b, hb⟩ := S.exists_cornerAt_rot_eq c a
      rw [S.rot_apply] at hb
      have hbp : S.pair (S.cornerAt c a) = ((S.cornerAt c b).1, (S.cornerAt c b).2 - 1) := by
        rw [← hb, S.pair_pair]
      refine ⟨b, ?_, ?_⟩
      · rw [hbp]; rfl
      · rw [hbp, ← norm_cornerCoord, S.side_coe, cornerCoord_sidePoint_sub_one,
          show ((flipTime u : ℝ) : ℂ) = 1 - (u : ℝ) by simp [flipTime], sub_sub_cancel, norm_mul,
          norm_I, one_mul]
        rwa [← norm_cornerCoord, S.side_coe, cornerCoord_sidePoint] at hqlt

end SquareGluing

end FloerTheory.BorderedUniqueness

end

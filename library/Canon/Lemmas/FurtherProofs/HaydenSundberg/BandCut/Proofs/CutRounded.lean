/-
The link that is left when the band of the fused knot is cut, in the class of its polygons.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.BandCut.Proofs.CutLink
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.FusionRun

/-!
# The class of the cut link

Along each part the cut link runs forwards in the directions in which the edge does, and two parts
in a row meet only at their common end.  So the link runs along its polygons, in cells off the
rings, and it is in the class of the polygons of the cut knot off the rings.

## Main results

* `FurtherProofs.HaydenSundberg.IsCut.exists_isRoundedWithin`.
-/

noncomputable section

open Set Knot Knot.PolygonChain Diagram FarFloer.HaydenSundberg
open TopologicalFour.BallSurfaces hiding point
open scoped Manifold InnerProductSpace Topology

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

theorem inner_fusedPoint_sub (k : ℕ) (w : Point) :
    ⟪fusedPoint (k + 1) - fusedPoint k, point 1 w⟫_ℝ = dot w (fusedEdge k) := by
  have := fusedPoint_natCast (k + 1)
  push_cast at this
  rw [this, fusedPoint_natCast]
  simp [PiLp.inner_apply, Fin.sum_univ_three, PolygonChain.point, dot, fusedEdge, diff]

/-- Along a stretch the knot runs forwards where the stretch does. -/
theorem CutPart.Forward.inner_deriv_knotAt_pos {w : Point} {k : ℕ} {a b : ℤ}
    (hw : (CutPart.stretch k a b).Forward w) {σ : ℝ} (hσ : σ ∈ Icc (a / 27000 : ℝ) (b / 27000))
    (hσ' : σ ∈ Icc (-(1 / 500) : ℝ) (1 + 1 / 500)) :
    0 < ⟪deriv knotAt (k + σ), point 1 w⟫_ℝ := by
  obtain ⟨h0, h1, h2⟩ := hw
  have e0 := inner_fusedPoint_sub k w
  rify at h0 h1 h2
  rw [← e0] at h0
  rcases lt_or_ge (1 / 1000) σ with h3 | h3
  · rcases lt_or_ge σ (999 / 1000) with h4 | h4
    · have := deriv_knotAt_edge k ⟨h3, h4⟩
      rw [Int.cast_natCast] at this
      rwa [this]
    · have h5 := h2 (by linarith [hσ.2])
      have e2 := inner_fusedPoint_sub (k + 1) w
      rw [← e2] at h5
      push_cast at h5
      refine HaydenSundberg.inner_deriv_knotAt_pos (k + 1) ?_ (by rwa [add_sub_cancel_right]) h5
      push_cast
      rw [abs_le]
      constructor <;> linarith [hσ'.2]
  · have h5 := h1 (by linarith [hσ.1])
    have e2 := inner_fusedPoint_sub (k + 67) w
    have e3 := periodic_fusedPoint k
    have e4 := periodic_fusedPoint (k - 1)
    push_cast at e2 e3 e4
    rw [← e2, show (k : ℤ) + 67 + 1 = k + 68 by ring, e3,
      show (k : ℤ) + 67 = k - 1 + 68 by ring, e4] at h5
    refine HaydenSundberg.inner_deriv_knotAt_pos k ?_ h5 h0
    rw [Int.cast_natCast, add_sub_cancel_left, abs_le]
    constructor <;> linarith [hσ'.1]

/-- What it means for a part of a turn to run forwards. -/
theorem CutPart.Forward.turn {w : Point} {r : Bool} {j : Fin 3}
    (hw : (CutPart.turn r j).Forward w) :
    ![0 < turnSign r * w.1 ∧ 0 ≤ turnSign r * w.2.1,
      0 < turnSign r * w.2.1 ∧ |turnSign r * w.1| ≤ turnSign r * w.2.1,
      0 < -(turnSign r * w.1) ∧ 0 ≤ turnSign r * w.2.1] j := by
  obtain rfl | rfl | rfl := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j <;> cases r <;>
    simp [CutPart.Forward, turnSign] at hw ⊢ <;> exact_mod_cast hw

/-- **The cut link runs forwards on a part in each direction in which the part does.** -/
theorem IsCut.inner_deriv_pos {n : ℕ} {U : Link (𝓡 3) E3 n} (h : IsCut U) {p : CutPart}
    (hv : p.Valid) {w : Point} (hw : p.Forward w) {i : Fin n} {t : ℝ} (hx : U i t ∈ p.region) :
    0 < ⟪deriv (U i) t, point 1 w⟫_ℝ := by
  rcases p with ⟨k, a, b⟩ | ⟨r, j⟩
  · obtain ⟨σ, hσ, he⟩ := hx
    have hd := hw.inner_deriv_knotAt_pos hσ (hv.mem_Icc hσ)
    have hoff := hv.notMem_bandPlaces hσ
    dsimp only at he
    rw [he] at hoff
    obtain ⟨c, hc, hd'⟩ := h.off.direction i t 0 _ he.symm hoff
    rw [deriv_knotAt, real_inner_smul_left] at hd
    rw [hd', real_inner_smul_left]
    exact mul_pos hc (pos_of_mul_pos_right hd (by positivity))
  · obtain ⟨⟨q, s⟩, ⟨hs, hq, hj⟩, he⟩ := hx
    have h1 := (turnGate_mem j.castSucc).2.2.1
    have h2 := (turnGate_mem j.succ).2.2.2
    dsimp only at hs hq hj he
    obtain ⟨c, hc, hd⟩ := h.inner_deriv_turn (by rw [abs_lt]; constructor <;> linarith [hq.1, hq.2])
      (by rw [abs_lt]; constructor <;> linarith [hj.1, hj.2]) he.symm w
    rw [hd]
    refine mul_pos hc ?_
    have hw := hw.turn
    have hq0 : 0 < q := by linarith [hq.1]
    have hd0 := deriv_bandLevel_nonneg hq0
    set W₁ := turnSign r * w.1 with hW₁
    set W₂ := turnSign r * w.2.1 with hW₂
    have e : turnSign r * (deriv (fun q => bandLevel q 1) q / 2 * w.2.1 - 2 * s * w.1) =
        deriv (fun q => bandLevel q 1) q / 2 * W₂ - 2 * s * W₁ := by
      rw [hW₁, hW₂]
      ring
    rw [e]
    obtain rfl | rfl | rfl := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j
    · obtain ⟨h3, h4⟩ := hw
      have h5 : s ≤ -1 / 2 := hj.2
      nlinarith [mul_nonneg hd0 h4]
    · obtain ⟨h3, h4⟩ := hw
      have h5 : |s| ≤ 1 / 2 := abs_le.2 ⟨by linarith [show -1 / 2 ≤ s from hj.1], hj.2⟩
      obtain ⟨h6, h7⟩ := sq_eq_of_bandLevel hs h5
      have h8 : |s| < 2 * q := abs_lt_of_sq_lt_sq (by nlinarith) (by linarith)
      have h9 : s * W₁ ≤ |s| * W₂ := (le_abs_self _).trans
        ((abs_mul s W₁).trans_le (mul_le_mul_of_nonneg_left h4 (abs_nonneg s)))
      rw [deriv_bandLevel_one h7]
      nlinarith [mul_lt_mul_of_pos_right h8 h3]
    · obtain ⟨h3, h4⟩ := hw
      have h5 : 1 / 2 ≤ s := hj.1
      nlinarith [mul_nonneg hd0 h4]

/-- In such a direction the last point is beyond the first one. -/
theorem CutPart.Forward.inner_first_lt_last {p : CutPart} (hv : p.Valid) {w : Point}
    (hw : p.Forward w) : ⟪p.first, point 1 w⟫_ℝ < ⟪p.last, point 1 w⟫_ℝ := by
  rcases p with ⟨k, a, b⟩ | ⟨r, j⟩
  · refine inner_lt_inner_of_deriv_pos differentiable_knotAt ?_ fun τ hτ => ?_
    · have := hv.2.1
      rify at this
      linarith
    · have hσ : τ - k ∈ Icc (a / 27000 : ℝ) (b / 27000) :=
        ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have := hw.inner_deriv_knotAt_pos hσ (hv.mem_Icc hσ)
      rwa [add_sub_cancel] at this
  · have h1 : √(1 / 8 : ℝ) < 3 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    rw [one_div 8, Real.sqrt_inv] at h1
    have e : ∀ q s, ⟪turnPoint r q s, point 1 w⟫_ℝ =
        35 * w.1 + 19 * w.2.1 - 2 * q * (turnSign r * w.1) + s * (turnSign r * w.2.1) := by
      intro q s
      simp [turnPoint, PiLp.inner_apply, Fin.sum_univ_three, PolygonChain.point]
      ring
    simp only [CutPart.first, CutPart.last, e]
    obtain rfl | rfl | rfl := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j <;>
      obtain ⟨h3, h4⟩ := hw.turn <;> simp [turnGate] <;> nlinarith

/-! ### Cells -/

/-- A vertex on an edge of the fused knot, in eighths. -/
theorem point_eq_lineMap {k : ℕ} {c : ℤ} {P : Point} (hk : k < 68)
    (h : (27000 * P.1, 27000 * P.2.1, 27000 * P.2.2) =
      eighths (27000 * (fusedPolygon.getD k 0).1 + c * (fusedEdge k).1,
        27000 * (fusedPolygon.getD k 0).2.1 + c * (fusedEdge k).2.1,
        27000 * (fusedPolygon.getD k 0).2.2 + c * (fusedEdge k).2.2)) :
    point (1 / 8) P = AffineMap.lineMap (fusedPoint k) (fusedPoint (k + 1)) (c / 27000 : ℝ) := by
  have hQ := fusedPoint_natCast (k + 1)
  push_cast at hQ
  rw [hQ, fusedPoint_natCast, Nat.mod_eq_of_lt hk, AffineMap.lineMap_apply_module]
  simp only [eighths, fusedEdge, diff, Nat.mod_eq_of_lt hk, Prod.mk.injEq] at h
  generalize fusedPolygon.getD k 0 = F at *
  generalize fusedPolygon.getD ((k + 1) % 68) 0 = F' at *
  obtain ⟨h0, h1, h2⟩ := h
  rify at h0 h1 h2
  ext i
  fin_cases i <;> simp [PolygonChain.point] <;> linarith

/-- A part is in its cell. -/
theorem CutPart.Fits.region_subset {p : CutPart} (hv : p.Valid) {P Q : Point} (hf : p.Fits P Q) :
    p.region ⊆ cellSet (1 / 8) (p.cell P Q) := by
  rcases p with ⟨k, a, b⟩ | ⟨r, j⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨ρ, hρ, hd⟩ : ∃ ρ ∈ Icc (trim a / 27000 : ℝ) (trim b / 27000),
        ‖knotAt (k + σ) - AffineMap.lineMap (fusedPoint k) (fusedPoint (k + 1)) ρ‖ ≤ 3 / 8 := by
      have hσ' := hv.mem_Icc hσ
      obtain ⟨hk, hab, h⟩ := hv
      split_ifs at h with h2
      · obtain ⟨rfl, rfl⟩ := h
        obtain ⟨ρ, hρ, -, hd⟩ := exists_norm_knotAt_sub_le k hσ'
        exact ⟨ρ, by simpa [trim] using hρ, hd⟩
      · obtain ⟨ha, hb, -⟩ := h
        have h3 : trim a ≤ a := by unfold trim; split_ifs <;> omega
        have h4 : b ≤ trim b := by unfold trim; split_ifs <;> omega
        rify at ha hb h3 h4
        refine ⟨σ, ⟨by linarith [hσ.1], by linarith [hσ.2]⟩, ?_⟩
        have := knotAt_edge k (σ := σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
        rw [Int.cast_natCast] at this
        rw [this, sub_self, norm_zero]
        norm_num
    obtain ⟨u, v, hu, hv', huv, rfl⟩ := Icc_subset_segment hρ
    obtain rfl : u = 1 - v := by linarith
    have e : AffineMap.lineMap (fusedPoint k) (fusedPoint (k + 1))
        ((1 - v) • (trim a / 27000 : ℝ) + v • (trim b / 27000 : ℝ)) =
          (1 - v) • point (1 / 8) P + v • point (1 / 8) Q := by
      rw [point_eq_lineMap hv.1 hf.1, point_eq_lineMap hv.1 hf.2]
      simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
      module
    rw [e] at hd
    refine mem_cellSet_padded (by norm_num) ⟨hv', by linarith⟩ fun i => ?_
    exact ((PiLp.norm_apply_le _ i).trans hd).trans (by norm_num)
  · rintro _ ⟨⟨q, s⟩, ⟨hs, hq, hj⟩, rfl⟩
    have key : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
        ![3 / 2 - a, 1 - a / 2, 3 / 2 - a] j = 2 * q →
        ![b / 2 - 1, 2 * b - 1, b / 2 + 1 / 2] j = s →
          turnPoint r q s ∈ cellSet (1 / 8) (turnBox r j) := by
      intro a ha b hb h0 h1
      simp only [turnBox]
      convert mem_cellSet_parCell (1 / 8) _ _ _ _ ha hb (left_mem_Icc.2 zero_le_one) using 1
      obtain rfl | rfl | rfl := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j <;> cases r <;>
        simp at h0 h1 <;> ext i <;> fin_cases i <;>
          simp [turnPoint, turnSign, PolygonChain.point, ← h0, ← h1] <;> ring
    dsimp only at hs hq hj
    obtain rfl | rfl | rfl := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j
    · exact key (3 / 2 - 2 * q) ⟨by linarith [hq.2], by linarith [hq.1]⟩ (2 * (1 + s))
        ⟨by linarith [show -1 ≤ s from hj.1], by linarith [show s ≤ -1 / 2 from hj.2]⟩
        (by simp) (by simp)
    · have h5 : |s| ≤ 1 / 2 := abs_le.2 ⟨by linarith [show -1 / 2 ≤ s from hj.1], hj.2⟩
      obtain ⟨-, h7⟩ := sq_eq_of_bandLevel hs h5
      obtain ⟨h8, h9⟩ := abs_le.1 h5
      exact key (2 - 4 * q) ⟨by nlinarith, by linarith [hq.1]⟩ ((1 + s) / 2)
        ⟨by linarith, by linarith⟩ (by simp; ring) (by simp; ring)
    · exact key (3 / 2 - 2 * q) ⟨by linarith [hq.2], by linarith [hq.1]⟩ (2 * s - 1)
        ⟨by linarith [show 1 / 2 ≤ s from hj.1], by linarith [show s ≤ 1 from hj.2]⟩
        (by simp) (by simp; ring)

/-! ### Joins -/

/-- The rows of the band are in line with the strands of the turns. -/
theorem knotAt_row_eq_turnPoint (r : Bool) {σ : ℝ} (hσ : σ ∈ Icc (1 / 1000 : ℝ) (999 / 1000)) :
    knotAt ((43 : ℕ) + σ) = turnPoint r (turnSign r * (39 - 50 * σ) / 2) (-turnSign r) ∧
      knotAt ((63 : ℕ) + σ) = turnPoint r (turnSign r * (54 * σ - 13) / 2) (turnSign r) := by
  rw [(knotAt_row hσ).1, (knotAt_row hσ).2]
  constructor <;> cases r <;> ext i <;> fin_cases i <;> simp [turnPoint, turnSign] <;> ring

/-- A turn begins where the stretch before it ends. -/
theorem knotAt_before_turn {r : Bool} {k : ℕ} {b : ℤ} (hk : k = if r then 63 else 43)
    (hb : b = if r then 5750 else 20250) : k % 2 = 1 ∧ ∃ f : ℝ → ℝ, f (b / 27000) = 3 / 4 ∧
      ∀ σ ∈ Icc (54 / 27000 : ℝ) (b / 27000),
        3 / 4 ≤ f σ ∧ knotAt (k + σ) = turnPoint r (f σ) (-1) := by
  cases r <;> simp at hk hb <;> subst hk hb
  · refine ⟨rfl, fun σ => (39 - 50 * σ) / 2, by norm_num, fun σ hσ => ?_⟩
    norm_num at hσ
    refine ⟨by linarith [hσ.2], ?_⟩
    simpa [turnSign] using (knotAt_row_eq_turnPoint false (σ := σ)
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).1
  · refine ⟨rfl, fun σ => (13 - 54 * σ) / 2, by norm_num, fun σ hσ => ?_⟩
    norm_num at hσ
    refine ⟨by linarith [hσ.2], ?_⟩
    simpa [turnSign] using (knotAt_row_eq_turnPoint true (σ := σ)
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).2

/-- A turn ends where the stretch after it begins. -/
theorem knotAt_after_turn {r : Bool} {k : ℕ} {a : ℤ} (hk : k = if r then 43 else 63)
    (ha : a = if r then 21870 else 7250) : k % 2 = 1 ∧ ∃ f : ℝ → ℝ, f (a / 27000) = 3 / 4 ∧
      ∀ σ ∈ Icc (a / 27000 : ℝ) (26946 / 27000),
        3 / 4 ≤ f σ ∧ knotAt (k + σ) = turnPoint r (f σ) 1 := by
  cases r <;> simp at hk ha <;> subst hk ha
  · refine ⟨rfl, fun σ => (54 * σ - 13) / 2, by norm_num, fun σ hσ => ?_⟩
    norm_num at hσ
    refine ⟨by linarith [hσ.1], ?_⟩
    simpa [turnSign] using (knotAt_row_eq_turnPoint false (σ := σ)
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).2
  · refine ⟨rfl, fun σ => (50 * σ - 39) / 2, by norm_num, fun σ hσ => ?_⟩
    norm_num at hσ
    refine ⟨by linarith [hσ.1], ?_⟩
    simpa [turnSign] using (knotAt_row_eq_turnPoint true (σ := σ)
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).1

/-- **Two parts in a row meet only at their common end.** -/
theorem CutPart.Joined.eq_last {p p' : CutPart} (hv : p.Valid) (hv' : p'.Valid)
    (h : p.Joined p') : p'.first = p.last ∧ ∀ x ∈ p.region, x ∈ p'.region → x = p.last := by
  rcases p with ⟨k, a, b⟩ | ⟨r, j⟩ <;> rcases p' with ⟨k', a', b'⟩ | ⟨r', j'⟩
  · obtain ⟨rfl, h⟩ := h
    have h : (b / 27000 : ℝ) = 1 + a' / 27000 := by
      rify at h
      linarith
    refine ⟨(knotAt_succ_mod hv.1 _).trans (by rw [← h]; rfl), ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩ ⟨σ', hσ', he⟩
    have h1 := hv.mem_Icc hσ
    have h2 := hv'.mem_Icc hσ'
    dsimp only at he
    rw [knotAt_succ_mod hv.1] at he
    obtain ⟨z, hz⟩ := exists_sub_eq_of_knotAt_eq he
    obtain rfl : z = 0 := by
      have h3 : (-1 : ℝ) < z := by linarith [h1.2, h2.1]
      have h4 : (z : ℝ) < 1 := by linarith [h1.1, h2.2]
      have h3 : -1 < z := by exact_mod_cast h3
      have h4 : z < 1 := by exact_mod_cast h4
      omega
    have : σ = b / 27000 := le_antisymm hσ.2 (by push_cast at hz; linarith [hσ'.1])
    rw [this]
    rfl
  · obtain ⟨rfl, hk, hb⟩ := h
    obtain ⟨hk, f, hf, hr⟩ := knotAt_before_turn hk hb
    obtain ⟨-, hab, ha⟩ := hv
    have ha := ((if_neg (by omega)).mp ha).1
    rify at ha hab
    have hl : (CutPart.stretch k a b).last = turnPoint r' (3 / 4) (-1) :=
      (hr _ ⟨by linarith, le_rfl⟩).2.trans (by rw [hf])
    refine ⟨hl.symm, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩ ⟨⟨q, s⟩, ⟨-, hq, -⟩, he⟩
    obtain ⟨h1, h2⟩ := hr σ ⟨by linarith [hσ.1], hσ.2⟩
    dsimp only at he ⊢
    rw [h2] at he ⊢
    rw [hl, le_antisymm ((turnPoint_injective he).1 ▸ hq.2) h1]
  · obtain ⟨rfl, hk, ha⟩ := h
    obtain ⟨hk, f, hf, hr⟩ := knotAt_after_turn hk ha
    obtain ⟨-, hab, hb⟩ := hv'
    have hb := ((if_neg (by omega)).mp hb).2.1
    rify at hb hab
    have hl : (CutPart.stretch k' a' b').first = turnPoint r (3 / 4) 1 :=
      (hr _ ⟨le_rfl, by linarith⟩).2.trans (by rw [hf])
    refine ⟨hl, ?_⟩
    rintro _ ⟨⟨q, s⟩, ⟨-, hq, -⟩, rfl⟩ ⟨σ, hσ, he⟩
    obtain ⟨h1, h2⟩ := hr σ ⟨hσ.1, by linarith [hσ.2]⟩
    dsimp only at he ⊢
    rw [h2] at he
    obtain ⟨h3, rfl⟩ := turnPoint_injective he
    rw [← h3, le_antisymm (h3 ▸ hq.2) h1]
    rfl
  · obtain ⟨rfl, h⟩ := h
    have hj : j'.castSucc = j.succ := Fin.ext h
    refine ⟨by simp only [CutPart.first, CutPart.last, hj], ?_⟩
    rintro _ ⟨⟨q, s⟩, ⟨hs, hq, hj₁⟩, rfl⟩ ⟨⟨q', s'⟩, ⟨-, -, hj₂⟩, he⟩
    obtain ⟨rfl, rfl⟩ := turnPoint_injective he
    rw [hj] at hj₂
    have h1 := le_antisymm hj₁.2 hj₂.1
    have h2 : (turnGate j.succ).1 = √(1 / 8) ∧ |(turnGate j.succ).2| = 1 / 2 := by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact ⟨rfl, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num [abs_div]⟩
      · exact ⟨rfl, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num⟩
    dsimp only at hs hq h1 ⊢
    rw [CutPart.last, h2.1, h1]
    rw [h1] at hs
    have h3 := (sq_eq_of_bandLevel hs h2.2.le).1
    rw [← sq_abs (turnGate _).2, h2.2] at h3
    rw [show (1 / 8 : ℝ) = q' ^ 2 by rw [h3]; norm_num, Real.sqrt_sq (by linarith [hq.1])]

/-! ### The parts in their cyclic order -/

/-- The number of edges of a component. -/
abbrev turnedLength (i : ℕ) : ℕ := (turnedPolygons.getD i []).length

theorem turned_lengths : (∀ i < 2, 5 ≤ turnedLength i ∧
    (turnCells.getD i []).length = turnedLength i ∧
      (cutParts.getD i []).length = turnedLength i) ∧ cutParts.length = 2 := by
  decide +kernel

/-- The index of a place in a cyclic list. -/
def turnedIndex (i : ℕ) (k : ℤ) : ℕ := (k % (turnedLength i : ℤ)).toNat

theorem turnedIndex_lt {i : ℕ} (hi : i < 2) (k : ℤ) : turnedIndex i k < turnedLength i := by
  have h := (turned_lengths.1 i hi).1
  have := Int.emod_lt_of_pos k (show (0 : ℤ) < turnedLength i by omega)
  unfold turnedIndex
  omega

theorem turnedIndex_add {i : ℕ} (hi : i < 2) (k : ℤ) (d : ℕ) :
    turnedIndex i (k + d) = (turnedIndex i k + d) % turnedLength i := by
  have h := (turned_lengths.1 i hi).1
  unfold turnedIndex
  generalize turnedLength i = N at *
  have h0 := Int.emod_nonneg k (show (N : ℤ) ≠ 0 by omega)
  have : (((((k % (N : ℤ)).toNat + d) % N : ℕ)) : ℤ) = (k + d) % (N : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg h0, Int.emod_add_emod]
  omega

theorem cyclicPoint_turned {i : ℕ} (hi : i < 2) (k : ℤ) (d : ℕ) :
    cyclicPoint (1 / 8) (turnedPolygons.getD i []) (k + d) =
      point (1 / 8) (turnedVertex i (turnedIndex i k + d)) := by
  rw [turnedVertex, ← turnedIndex_add hi]
  rfl

theorem inner_point_sub_pos {w P Q : Point} (h : 0 < dot w (diff Q P)) :
    0 < ⟪point (1 / 8) Q - point (1 / 8) P, point 1 w⟫_ℝ := by
  rify at h
  simp [PiLp.inner_apply, Fin.sum_univ_three, PolygonChain.point, dot, diff] at h ⊢
  linarith

/-- **The cut link runs along its polygons**, in cells off the rings. -/
theorem IsCut.exists_isRoundedWithin_turnedPolygons {n : ℕ} {U : Link (𝓡 3) E3 n} (h : IsCut U) :
    ∃ σ : Fin 2 ≃ Fin n, IsRoundedWithin (twistCircles ringSite)ᶜ
      (polyLink 2 (1 / 8) turnedPolygons) (U.sublink σ.toEmbedding) := by
  obtain ⟨hper, hcell, hd⟩ := cells_of_hullsFitB (n := 2) (s := 1 / 8) (by norm_num) rfl
    hullsFitB_turnCells
  have fit : ∀ (i : Fin 2) (k : ℤ), PartsFit i (turnedIndex i k) := fun i k =>
    partsFit i i.2 _ (turnedIndex_lt i.2 k)
  have next : ∀ (i : Fin 2) (k : ℤ),
      cutPart i (turnedIndex i k + 1) = cutPart i (turnedIndex i (k + 1)) := fun i k => by
    rw [← Nat.cast_one (R := ℤ), turnedIndex_add i.2, cutPart, cutPart, Nat.mod_mod]
  have hper' : ∀ (i : Fin 2) (k : ℤ), turnedIndex i (k + turnedLength i) = turnedIndex i k :=
    fun i k => by rw [turnedIndex, Int.add_emod_right, turnedIndex]
  have cell : ∀ (i : Fin 2) (k : ℤ), cyclicCell (turnCells.getD i []) k =
      (turnCells.getD i []).getD (turnedIndex i k) [] := fun i k => by
    rw [cyclicCell, (turned_lengths.1 i i.2).2.1, turnedIndex]
  have hC : ∀ (i : Fin 2) (k : ℤ), (cutPart i (turnedIndex i k)).region ⊆
      cellSet (1 / 8) (cyclicCell (turnCells.getD i []) k) := fun i k => by
    obtain ⟨hv, hf, hc, -⟩ := fit i k
    exact (hf.region_subset hv).trans (cellSet_mono _ (cell i k ▸ hc))
  have hj : ∀ (i : Fin 2) (k : ℤ), (cutPart i (turnedIndex i (k + 1))).first =
      (cutPart i (turnedIndex i k)).last ∧ ∀ x ∈ (cutPart i (turnedIndex i k)).region,
        x ∈ (cutPart i (turnedIndex i (k + 1))).region → x = (cutPart i (turnedIndex i k)).last :=
    fun i k => CutPart.Joined.eq_last (fit i k).1 (fit i (k + 1)).1 (next i k ▸ (fit i k).2.2.2.1)
  obtain ⟨σ, e, he⟩ := exists_runsAlong_of_gates (N := fun i : Fin 2 => turnedLength i)
    (fun i => le_trans (by norm_num) (turned_lengths.1 i i.2).1)
    (v := fun i => cyclicPoint (1 / 8) (turnedPolygons.getD i []))
    (C := fun i k => cellSet (1 / 8) (cyclicCell (turnCells.getD i []) k))
    (A := fun i k => (cutPart i (turnedIndex i k)).region)
    (g := fun i k => (cutPart i (turnedIndex i k)).last)
    (w := fun i k => point 1 (turnedDirection i (turnedIndex i k)))
    (fun i k => by simp only [hper']) (fun i k => by simp only [hper'])
    (fun i k => CutPart.isClosed_region _) hC hd U
    (fun x hx => by
      obtain ⟨p, hp, hx⟩ := h.exists_mem_region hx
      obtain ⟨l, hl, hp⟩ := List.mem_flatten.1 hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hp
      rw [turned_lengths.2] at hi
      have hN := (turned_lengths.1 i hi).2.2
      have hl := List.getD_eq_getElem (l := cutParts) (d := []) (n := i) (by rwa [turned_lengths.2])
      rw [hl] at hN
      refine ⟨⟨i, hi⟩, a, ?_⟩
      have ha' : a % turnedLength i = a := Nat.mod_eq_of_lt (hN ▸ ha)
      have e : turnedIndex i a = a := by
        rw [turnedIndex, ← Int.natCast_mod, Int.toNat_natCast, ha']
      rwa [e, cutPart, ha', hl, List.getD_eq_getElem _ _ ha])
    (fun i k => by
      have hl := (fit i k).1.ends_mem.2
      exact ⟨h.region_subset (fit i k).1 hl, hl, (hj i k).1 ▸ (fit i (k + 1)).1.ends_mem.1⟩)
    (fun i k x _ => (hj i k).2 x)
    (fun i k => by
      obtain ⟨-, -, -, -, -, -, h1, h2⟩ := fit i k
      have e0 := cyclicPoint_turned i.2 k 0
      have e1 := cyclicPoint_turned i.2 k 1
      have e2 := cyclicPoint_turned i.2 k 2
      simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat] at e0 e1 e2
      rw [e0, e1, e2]
      exact ⟨inner_point_sub_pos h1, inner_point_sub_pos h2⟩)
    (fun i k => by
      have := (hj i (k - 1)).1
      rw [sub_add_cancel] at this
      rw [← this]
      exact (fit i k).2.2.2.2.1.inner_first_lt_last (fit i k).1)
    (fun i k j t hx => hx.elim (h.inner_deriv_pos (fit i k).1 (fit i k).2.2.2.2.1)
      (h.inner_deriv_pos (fit i (k + 1)).1 (next i k ▸ (fit i k).2.2.2.2.2.1)))
  exact ⟨σ, isRoundedWithin_polyLink_of_runsAlong (n := 2)
    (isValid_turnedPolygons.embedded (by norm_num) rfl)
    (fun i => (turned_lengths.1 i i.2).1) hper hcell hd isOpen_compl_ringSite
    (fun i k => cellSet_subset_compl_ringSite
      (cell i k ▸ hullOffRings_turnCells i i.2 _ (turnedIndex_lt i.2 k)))
    (U.sublink σ.toEmbedding) (e := e) he⟩

/-- A polygon is the same in either unit. -/
theorem isRotated_eighths (l : List Point) (r : ℕ) :
    ((l.map eighths).rotate r).map (point (1 / 8)) ~r l.map (point 1) := by
  have h : (l.map eighths).map (point (1 / 8)) = l.map (point 1) := by
    rw [List.map_map]
    exact List.map_congr_left fun p _ => point_eighths p
  exact h ▸ (List.IsRotated.forall (l.map eighths) r).map (point (1 / 8))

/-- **The cut link is in the class of the polygons of the cut knot**, off the rings. -/
theorem IsCut.exists_isRoundedWithin {n : ℕ} {U : Link (𝓡 3) E3 n} (h : IsCut U) :
    ∃ σ : Fin 2 ≃ Fin n, IsRoundedWithin (twistCircles ringSite)ᶜ (polyLink 2 1 cutPolygons)
      (U.sublink σ.toEmbedding) := by
  obtain ⟨σ, hσ⟩ := h.exists_isRoundedWithin_turnedPolygons
  have hc : (polyLink 2 (1 / 8) turnedPolygons).carrier ⊆ (twistCircles ringSite)ᶜ := by
    rintro x ⟨e, he, hx⟩
    obtain ⟨e₀, he₀, rfl⟩ := exists_of_mem_edges he
    have : ∀ e ∈ allEdges turnedPolygons, hullOffRings [e.1, e.2, e.2] := by decide +kernel
    exact triangle_eighth_subset_compl_ringSite (this e₀ he₀)
      (PolyLink.segment_subset_triangle _ _ _ hx)
  refine ⟨σ, ((IsRoundedWithin.of_run (safe := fun A B C => hullOffRings [A, B, C]) (by norm_num)
    isOpen_compl_ringSite (fun A B C h => triangle_eighth_subset_compl_ringSite h) rfl
    (isValid_turnedPolygons.embedded (by norm_num) rfl) hc turnedPolygons_run
    (by decide +kernel)).2.2.2 _ hσ).of_isRotated fun i => ?_⟩
  fin_cases i
  · exact isRotated_eighths (cutPolygons.getD 0 []) 43
  · exact isRotated_eighths (cutPolygons.getD 1 []) 19

end FurtherProofs.HaydenSundberg

end

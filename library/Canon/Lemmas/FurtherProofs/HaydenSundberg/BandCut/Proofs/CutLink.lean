/-
The smooth link that is left when the band of the fused knot is cut.
-/
import Canon.Knot.BallSurface.Proofs.Khovanov.PolygonWindow
import Canon.Lemmas.FloerApplications.HaydenSundberg.GatedLink
import Canon.Lemmas.FloerApplications.HaydenSundberg.WindowTurns
import Canon.Lemmas.FurtherProofs.HaydenSundberg.BandCut.CutPolygons
import Canon.Lemmas.FurtherProofs.HaydenSundberg.BandCut.KnotTimes

/-!
# The parts of the cut link

The band of the fused knot is cut in a window.  The link that is left is the fused knot off the
places of the cut and has two turns there.  So it consists of the parts that are listed along the
polygons, and runs along them.

## Main definitions

* `FurtherProofs.HaydenSundberg.IsCut`: the link is the fused knot with its band cut.
* `FurtherProofs.HaydenSundberg.CutPart.region`: the points of a part.
-/

noncomputable section

open Set Knot Knot.PolygonChain Diagram FarFloer.HaydenSundberg
open TopologicalFour.BallSurfaces hiding point
open scoped Manifold InnerProductSpace Topology

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The window in which the band is cut. -/
def cutWindow : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  windowAffine 35 19 2 (-2) two_ne_zero (neg_ne_zero.2 two_ne_zero)

theorem windowCoord_cutWindow (p : ℝ × ℝ) :
    windowCoord cutWindow p 0 = (p.2 - 19) / 2 ∧ windowCoord cutWindow p 1 = (35 - p.1) / 2 := by
  rw [windowCoord, cutWindow, windowAffine_symm_apply]
  constructor
  · simp
  · simp
    ring

/-- The link is the fused knot with its band cut in the window. -/
structure IsCut {n : ℕ} (U : Link (𝓡 3) E3 n) : Prop where
  /-- Off the places of the cut it is the knot. -/
  off : SameOff U ringedKnot (bandPlaces cutWindow (1 / 2))
  /-- At these places it has the two turns. -/
  turns : HasTurns U cutWindow 0 (1 / 2) univ

/-! ### The turns -/

/-- Low levels of the shape are those of a linear function. -/
theorem bandShape_eq_of_le {u : ℝ} (h : bandShape u ≤ 1 / 4) :
    bandShape u = 4 * u ∧ u ≤ 1 / 16 := by
  rcases le_or_gt u (1 / 8) with hu | hu
  · rw [bandShape_of_le hu] at h ⊢
    exact ⟨rfl, by linarith⟩
  · have h0 := smoothStep_nonneg (1 / 8) (1 / 4) u
    have h1 := smoothStep_le_one (1 / 8) (1 / 4) u
    unfold bandShape at h
    nlinarith

theorem bandLevel_one (q : ℝ) : bandLevel q 1 = bandShape (q ^ 2 - 1 / 16) :=
  bandLevel_of_ge q (by norm_num)

/-- The level of the turns between the strands. -/
theorem sq_eq_of_bandLevel {q s : ℝ} (h : s ^ 2 = bandLevel q 1) (hs : |s| ≤ 1 / 2) :
    q ^ 2 = 1 / 16 + s ^ 2 / 4 ∧ q ^ 2 ≤ 1 / 8 := by
  rw [bandLevel_one] at h
  have h1 : s ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg s]
  obtain ⟨h2, h3⟩ := bandShape_eq_of_le (h ▸ h1)
  constructor <;> linarith

theorem bandLevel_sqrt : bandLevel √(1 / 8) 1 = 1 / 4 := by
  rw [bandLevel_one, Real.sq_sqrt (by norm_num), bandShape_of_le (by norm_num)]
  norm_num

theorem bandLevel_three_quarters : bandLevel (3 / 4) 1 = 1 :=
  bandLevel_of_le_sq (by norm_num) 1

/-- The level of the turns between the strands rises at the rate `8 q`. -/
theorem deriv_bandLevel_one {q : ℝ} (h : q ^ 2 ≤ 1 / 8) :
    deriv (fun q => bandLevel q 1) q = 8 * q := by
  have h1 : (fun q => bandLevel q 1) =ᶠ[𝓝 q] fun q => 4 * (q ^ 2 - 1 / 16) := by
    filter_upwards [(continuous_pow 2).continuousAt.eventually_lt continuousAt_const
      (show q ^ 2 < 3 / 16 by linarith)] with p hp
    rw [bandLevel_one, bandShape_of_le (by linarith)]
  rw [h1.deriv_eq]
  have := ((hasDerivAt_pow 2 q).sub_const (1 / 16)).const_mul (4 : ℝ)
  rw [this.deriv]
  norm_num
  ring

/-- The level of the turns does not fall. -/
theorem deriv_bandLevel_nonneg {q : ℝ} (h : 0 < q) : 0 ≤ deriv (fun q => bandLevel q 1) q := by
  rcases lt_or_ge (q ^ 2) (5 / 16) with h1 | h1
  · exact (deriv_bandLevel_pos h h1).le
  · have : IsLocalMax (fun q => bandLevel q 1) q := Filter.Eventually.of_forall fun p =>
      (bandLevel_le_one p 1).trans (bandLevel_of_le_sq h1 1).ge
    rw [this.deriv_eq_zero]

/-- The sign of a turn: the left one is to the left of the middle of the window. -/
def turnSign (right : Bool) : ℝ := if right then -1 else 1

theorem turnSign_mul_self (r : Bool) : turnSign r * turnSign r = 1 := by
  cases r <;> norm_num [turnSign]

/-- A point near the window, from its coordinates along the strands and across them as seen on a
turn. -/
def turnPoint (r : Bool) (q s : ℝ) : E3 :=
  !₂[35 - turnSign r * (2 * q), 19 + turnSign r * s, 0]

theorem turnPoint_injective {r : Bool} {q s q' s' : ℝ} (h : turnPoint r q s = turnPoint r q' s') :
    q = q' ∧ s = s' := by
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  cases r <;> simp [turnPoint, turnSign] at h0 h1 <;> exact ⟨h0, h1⟩

theorem windowCoord_turnPoint (r : Bool) (q s : ℝ) :
    windowCoord cutWindow (turnPoint r q s 0, turnPoint r q s 1) 0 = turnSign r * s / 2 ∧
      windowCoord cutWindow (turnPoint r q s 0, turnPoint r q s 1) 1 = turnSign r * q := by
  obtain ⟨h0, h1⟩ := windowCoord_cutWindow (turnPoint r q s 0, turnPoint r q s 1)
  rw [h0, h1]
  constructor <;> simp [turnPoint]
  ring

theorem abs_turnSign (r : Bool) : |turnSign r| = 1 := by
  cases r <;> norm_num [turnSign]

theorem bandLevel_turnSign (r : Bool) (q : ℝ) : bandLevel (turnSign r * q) 1 = bandLevel q 1 := by
  rw [bandLevel_one, bandLevel_one, mul_pow, sq (turnSign r), turnSign_mul_self, one_mul]

namespace IsCut

variable {n : ℕ} {U : Link (𝓡 3) E3 n} (h : IsCut U)
include h

/-- The points of the turns. -/
theorem turnPoint_mem_iff {r : Bool} {q s : ℝ} (hq : |q| < 1) (hs : |s| < 2) :
    turnPoint r q s ∈ U.carrier ↔ s ^ 2 = bandLevel q 1 := by
  obtain ⟨h0, h1⟩ := windowCoord_turnPoint r q s
  rw [h.turns.mem_iff _ (mem_univ _) (by
    rw [h0, abs_div, abs_mul, abs_turnSign, one_mul, abs_two]
    linarith) (by rwa [h1, abs_mul, abs_turnSign, one_mul]), h0, h1, bandLevel_turnSign, div_pow,
    mul_pow, sq (turnSign r), turnSign_mul_self]
  simp [turnPoint]
  constructor <;> intro <;> linarith

/-- **The directions of the turns.** -/
theorem inner_deriv_turn {r : Bool} {q s : ℝ} (hq : |q| < 1) (hs : |s| < 2) {i : Fin n} {t : ℝ}
    (ht : U i t = turnPoint r q s) (w : Point) : ∃ a : ℝ, 0 < a ∧
      ⟪deriv (U i) t, point 1 w⟫_ℝ = a * (turnSign r *
        (deriv (fun q => bandLevel q 1) q / 2 * w.2.1 - 2 * s * w.1)) := by
  obtain ⟨h0, h1⟩ := windowCoord_turnPoint r q s
  have hd : deriv (fun q => bandLevel q 1) (turnSign r * q) =
      turnSign r * deriv (fun q => bandLevel q 1) q := by
    cases r
    · simp [turnSign]
    · have := deriv_comp_neg (fun q => bandLevel q 1) q
      simp only [show ∀ x : ℝ, bandLevel (-x) 1 = bandLevel x 1 from fun x => by
        rw [bandLevel_one, bandLevel_one, neg_sq]] at this
      simp [turnSign, this]
  obtain ⟨a, ha, h2, hv⟩ := h.turns.velocity i t (mem_univ _) (by
    rw [ht, h0, abs_div, abs_mul, abs_turnSign, one_mul, abs_two]
    linarith) (by rwa [ht, h1, abs_mul, abs_turnSign, one_mul])
  rw [ht, h0, h1, hd] at hv
  have hv0 := congrArg (· 0) hv
  have hv1 := congrArg (· 1) hv
  simp [vertProj, cutWindow, windowAffine] at hv0 hv1
  refine ⟨a, ha, ?_⟩
  simp [PiLp.inner_apply, Fin.sum_univ_three, h2, hv0, hv1]
  ring

end IsCut

/-! ### The stretches -/

theorem fusedPoint_natCast (k : ℕ) : fusedPoint k = point 1 (fusedPolygon.getD (k % 68) 0) := by
  rw [fusedPoint, cyclicPoint, show ((fusedPolygon.length : ℕ) : ℤ) = (68 : ℕ) from rfl,
    ← Int.natCast_mod, Int.toNat_natCast]
  rfl

/-- The edges of the fused knot are away from the window, except the two long rows of the band. -/
theorem fusedPolygon_misses : ∀ k < 68, k = 43 ∨ k = 63 ∨
    let P := fusedPolygon.getD (k % 68) 0
    let Q := fusedPolygon.getD ((k + 1) % 68) 0
    (P.1 ≤ 31 ∧ Q.1 ≤ 31) ∨ (39 ≤ P.1 ∧ 39 ≤ Q.1) ∨ (P.2.1 ≤ 16 ∧ Q.2.1 ≤ 16) ∨
      (22 ≤ P.2.1 ∧ 22 ≤ Q.2.1) := by
  decide +kernel

/-- Over an edge a coordinate of the knot is nearly in each half line that contains the edge. -/
theorem knotAt_apply_le {k : ℕ} {σ : ℝ} (hσ : σ ∈ Icc (-(1 / 500) : ℝ) (1 + 1 / 500)) (i : Fin 3)
    {c : ℝ} :
    (fusedPoint k i ≤ c → fusedPoint (k + 1) i ≤ c → knotAt (k + σ) i ≤ c + 3 / 8) ∧
      (c ≤ fusedPoint k i → c ≤ fusedPoint (k + 1) i → c - 3 / 8 ≤ knotAt (k + σ) i) := by
  obtain ⟨τ, hτ, -, h⟩ := exists_norm_knotAt_sub_le k hσ
  rw [Int.cast_natCast] at h
  have h' := abs_le.1 ((PiLp.norm_apply_le _ i).trans h)
  rw [PiLp.sub_apply, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
    PiLp.smul_apply, smul_eq_mul, smul_eq_mul] at h'
  constructor <;> intro h0 h1 <;> nlinarith [hτ.1, hτ.2]

/-- Only the two long rows of the band are near the window. -/
theorem knotAt_misses {k : ℕ} (hk : k < 68) {σ : ℝ} (hσ : σ ∈ Icc (-(1 / 500) : ℝ) (1 + 1 / 500)) :
    k = 43 ∨ k = 63 ∨ knotAt (k + σ) 0 ≤ 63 / 2 ∨ 77 / 2 ≤ knotAt (k + σ) 0 ∨
      knotAt (k + σ) 1 ≤ 33 / 2 ∨ 43 / 2 ≤ knotAt (k + σ) 1 := by
  refine (fusedPolygon_misses k hk).imp_right (Or.imp_right fun hm => ?_)
  have hP := fusedPoint_natCast k
  have hQ := fusedPoint_natCast (k + 1)
  push_cast at hQ
  have key := fun (i : Fin 3) (c : ℝ) => knotAt_apply_le hσ i (k := k) (c := c)
  simp only [hP, hQ, PolygonChain.point] at key
  rify at hm
  refine hm.imp (fun h => ?_) (Or.imp (fun h => ?_) (Or.imp (fun h => ?_) fun h => ?_))
  · linarith [(key 0 31).1 (by simpa using h.1) (by simpa using h.2)]
  · linarith [(key 0 39).2 (by simpa using h.1) (by simpa using h.2)]
  · linarith [(key 1 16).1 (by simpa using h.1) (by simpa using h.2)]
  · linarith [(key 1 22).2 (by simpa using h.1) (by simpa using h.2)]

theorem knotAt_succ_mod {k : ℕ} (hk : k < 68) (σ : ℝ) :
    knotAt (((k + 1) % 68 : ℕ) + σ) = knotAt (k + (1 + σ)) := by
  rcases eq_or_ne k 67 with rfl | h
  · rw [← periodic_knotAt]
    congr 1
    norm_num
    ring
  · rw [Nat.mod_eq_of_lt (by omega)]
    push_cast
    congr 1
    ring

/-- The long rows of the band. -/
theorem lineMap_row (σ : ℝ) :
    AffineMap.lineMap (fusedPoint (43 : ℕ)) (fusedPoint ((43 : ℕ) + 1)) σ =
        (!₂[-4 + 50 * σ, 18, 0] : E3) ∧
      AffineMap.lineMap (fusedPoint (63 : ℕ)) (fusedPoint ((63 : ℕ) + 1)) σ =
        (!₂[48 - 54 * σ, 20, 0] : E3) := by
  rw [← Nat.cast_succ, ← Nat.cast_succ, fusedPoint_natCast, fusedPoint_natCast, fusedPoint_natCast,
    fusedPoint_natCast, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
  constructor <;> ext i <;> fin_cases i <;> simp [PolygonChain.point, fusedPolygon, knotArc,
    bandStart, bandEnd, unknotLoop, unknotArc] <;> ring

/-- The knot on these rows. -/
theorem knotAt_row {σ : ℝ} (hσ : σ ∈ Icc (1 / 1000 : ℝ) (999 / 1000)) :
    knotAt ((43 : ℕ) + σ) = !₂[-4 + 50 * σ, 18, 0] ∧
      knotAt ((63 : ℕ) + σ) = !₂[48 - 54 * σ, 20, 0] :=
  ⟨(knotAt_edge (43 : ℕ) hσ).trans (lineMap_row σ).1,
    (knotAt_edge (63 : ℕ) hσ).trans (lineMap_row σ).2⟩

/-- The times of a stretch are near those of its edge. -/
theorem CutPart.Valid.mem_Icc {k : ℕ} {a b : ℤ} (hv : (CutPart.stretch k a b).Valid) {σ : ℝ}
    (hσ : σ ∈ Icc (a / 27000 : ℝ) (b / 27000)) : σ ∈ Icc (-(1 / 500) : ℝ) (1 + 1 / 500) := by
  obtain ⟨-, -, h⟩ := hv
  have ha : (-54 : ℤ) ≤ a := by split_ifs at h <;> omega
  have hb : b ≤ (27054 : ℤ) := by split_ifs at h <;> omega
  rify at ha hb
  constructor <;> linarith [hσ.1, hσ.2]

/-- The stretches are off the places of the cut. -/
theorem CutPart.Valid.notMem_bandPlaces {k : ℕ} {a b : ℤ} (hv : (CutPart.stretch k a b).Valid)
    {σ : ℝ} (hσ : σ ∈ Icc (a / 27000 : ℝ) (b / 27000)) :
    (knotAt (k + σ) 0, knotAt (k + σ) 1) ∉ bandPlaces cutWindow (1 / 2) := by
  rintro ⟨h0, h1⟩
  obtain ⟨e0, e1⟩ := windowCoord_cutWindow (knotAt (k + σ) 0, knotAt (k + σ) 1)
  rw [e0, abs_le] at h0
  rw [e1, abs_le] at h1
  have hσ' := hv.mem_Icc hσ
  obtain ⟨hk, hab, h⟩ := hv
  rcases knotAt_misses hk hσ' with rfl | rfl | hm
  · obtain ⟨ha, hb, h43, -⟩ := (if_neg (by norm_num)).mp h
    have h43 := h43 rfl
    rify at ha hb h43
    rw [(knotAt_row ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).1] at h1
    simp at h1
    rcases h43 with h | h <;> linarith [hσ.1, hσ.2]
  · obtain ⟨ha, hb, -, h63⟩ := (if_neg (by norm_num)).mp h
    have h63 := h63 rfl
    rify at ha hb h63
    rw [(knotAt_row ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).2] at h1
    simp at h1
    rcases h63 with h | h <;> linarith [hσ.1, hσ.2]
  · rcases hm with h | h | h | h <;> linarith

/-- The ends of the three parts of a turn, along the strands and across them. -/
def turnGate : Fin 4 → ℝ × ℝ := ![(3 / 4, -1), (√(1 / 8), -1 / 2), (√(1 / 8), 1 / 2), (3 / 4, 1)]

theorem turnGate_mem (i : Fin 4) : (turnGate i).2 ^ 2 = bandLevel (turnGate i).1 1 ∧
    (turnGate i).1 ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ (turnGate i).2 ∈ Icc (-1 : ℝ) 1 := by
  have h1 : √(1 / 8 : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4) :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), (Real.sqrt_le_left (by norm_num)).2 (by norm_num)⟩
  have h2 := bandLevel_sqrt
  rw [one_div 8, Real.sqrt_inv] at h1 h2
  revert i
  simp [Fin.forall_fin_succ, turnGate, bandLevel_three_quarters, h2, h1.2]
  norm_num
  exact h1.1

theorem turnGate_le (j : Fin 3) : (turnGate j.castSucc).2 ≤ (turnGate j.succ).2 := by
  revert j
  simp [Fin.forall_fin_succ, turnGate]
  norm_num

/-- The points of a part. -/
def CutPart.region : CutPart → Set E3
  | stretch k a b => (fun σ : ℝ => knotAt (k + σ)) '' Icc (a / 27000) (b / 27000)
  | turn r j => (fun y : ℝ × ℝ => turnPoint r y.1 y.2) '' {y | y.2 ^ 2 = bandLevel y.1 1 ∧
      y.1 ∈ Icc (1 / 4) (3 / 4) ∧ y.2 ∈ Icc (turnGate j.castSucc).2 (turnGate j.succ).2}

/-- The first point of a part. -/
def CutPart.first : CutPart → E3
  | stretch k a _ => knotAt (k + a / 27000)
  | turn r j => turnPoint r (turnGate j.castSucc).1 (turnGate j.castSucc).2

/-- The last point of a part. -/
def CutPart.last : CutPart → E3
  | stretch k _ b => knotAt (k + b / 27000)
  | turn r j => turnPoint r (turnGate j.succ).1 (turnGate j.succ).2

theorem CutPart.isClosed_region (p : CutPart) : IsClosed p.region := by
  rcases p with ⟨k, a, b⟩ | ⟨r, j⟩
  · exact (isCompact_Icc.image (differentiable_knotAt.continuous.comp (by fun_prop))).isClosed
  · have h : Continuous fun y : ℝ × ℝ => turnPoint r y.1 y.2 := by
      unfold turnPoint
      fun_prop
    have hb := contDiff_bandLevel.continuous
    have hb : IsClosed {y : ℝ × ℝ | y.2 ^ 2 = bandLevel y.1 1} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have hc : IsCompact (Icc (1 / 4 : ℝ) (3 / 4) ×ˢ
        Icc (turnGate j.castSucc).2 (turnGate j.succ).2) := isCompact_Icc.prod isCompact_Icc
    exact ((hc.inter_left hb).image h).isClosed

theorem CutPart.Valid.ends_mem {p : CutPart} (hv : p.Valid) :
    p.first ∈ p.region ∧ p.last ∈ p.region := by
  rcases p with ⟨k, a, b⟩ | ⟨r, j⟩
  · have hab : (a / 27000 : ℝ) ≤ b / 27000 := by
      have := hv.2.1
      rify at this
      linarith
    exact ⟨mem_image_of_mem _ (left_mem_Icc.2 hab), mem_image_of_mem _ (right_mem_Icc.2 hab)⟩
  · have hle := turnGate_le j
    obtain ⟨h1, h2, -⟩ := turnGate_mem j.castSucc
    obtain ⟨h3, h4, -⟩ := turnGate_mem j.succ
    exact ⟨⟨turnGate j.castSucc, ⟨h1, h2, left_mem_Icc.2 hle⟩, rfl⟩,
      ⟨turnGate j.succ, ⟨h3, h4, right_mem_Icc.2 hle⟩, rfl⟩⟩

namespace IsCut

variable {n : ℕ} {U : Link (𝓡 3) E3 n} (h : IsCut U)
include h

/-- The parts are on the link. -/
theorem region_subset {p : CutPart} (hv : p.Valid) : p.region ⊆ U.carrier := by
  rcases p with ⟨k, a, b⟩ | ⟨r, j⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact (h.off.mem_iff _ (hv.notMem_bandPlaces hσ)).2 (ringedKnot.apply_mem_carrier _ _)
  · rintro _ ⟨⟨q, s⟩, ⟨hs, hq, hj⟩, rfl⟩
    refine (h.turnPoint_mem_iff ?_ ?_).2 hs
    · rw [abs_lt]
      constructor <;> linarith [hq.1, hq.2]
    · have h1 := (turnGate_mem j.castSucc).2.2.1
      have h2 := (turnGate_mem j.succ).2.2.2
      rw [abs_lt]
      constructor <;> linarith [hj.1, hj.2]

/-- **The parts cover the link.** -/
theorem exists_mem_region {x : E3} (hx : x ∈ U.carrier) :
    ∃ p ∈ cutParts.flatten, x ∈ p.region := by
  by_cases hw : |windowCoord cutWindow (x 0, x 1) 0| < 1 ∧
    |windowCoord cutWindow (x 0, x 1) 1| ≤ 3 / 4
  · -- on a turn
    obtain ⟨e0, e1⟩ := windowCoord_cutWindow (x 0, x 1)
    obtain ⟨h2, h3⟩ := (h.turns.mem_iff x (mem_univ _) hw.1 (by linarith [hw.2])).1 hx
    obtain ⟨r, q, hq, hr⟩ : ∃ r q, 0 ≤ q ∧ windowCoord cutWindow (x 0, x 1) 1 = turnSign r * q := by
      rcases le_total 0 (windowCoord cutWindow (x 0, x 1) 1) with h | h
      · exact ⟨false, _, h, (one_mul _).symm⟩
      · exact ⟨true, _, neg_nonneg.2 h, by simp [turnSign]⟩
    have hx : x = turnPoint r q (turnSign r * (x 1 - 19)) := by
      rw [e1] at hr
      ext i
      fin_cases i <;> simp [turnPoint, ← mul_assoc, turnSign_mul_self, h2]
      linarith
    set s := turnSign r * (x 1 - 19)
    have hs : s ^ 2 = bandLevel q 1 := by
      rw [hr, bandLevel_turnSign, e0] at h3
      rw [mul_pow, sq (turnSign r), turnSign_mul_self]
      linarith
    have hs1 : |s| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one, hs]
      exact bandLevel_le_one q 1
    have hq1 : q ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
      refine ⟨?_, ?_⟩
      · by_contra! hlt
        rw [bandLevel_one, bandShape_of_le (by nlinarith)] at hs
        nlinarith [sq_nonneg s]
      · have := hw.2
        rwa [hr, abs_mul, abs_turnSign, one_mul, abs_of_nonneg hq] at this
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, s ∈ Icc (turnGate j.castSucc).2 (turnGate j.succ).2 := by
      obtain ⟨h1, h2⟩ := abs_le.1 hs1
      rcases le_total s (-1 / 2) with h3 | h3
      · exact ⟨0, h1, h3⟩
      rcases le_total s (1 / 2) with h4 | h4
      exacts [⟨1, h3, h4⟩, ⟨2, h4, h2⟩]
    exact ⟨.turn r j, mem_cutParts.2.2 r j, (q, s), ⟨hs, hq1, hj⟩, hx.symm⟩
  · -- on the knot
    have hK : x ∈ ringedKnot.carrier := (h.off.mem_iff x fun hx => hw
      ⟨hx.1.trans_lt (by norm_num), hx.2.trans (by norm_num)⟩).1 hx
    obtain ⟨τ, hτ, rfl⟩ := exists_knotAt_eq hK 0
    obtain ⟨k, σ, hk, hσ, rfl⟩ : ∃ (k : ℕ) (σ : ℝ), k < 68 ∧ σ ∈ Ico (0 : ℝ) 1 ∧ τ = k + σ := by
      refine ⟨⌊τ⌋₊, τ - ⌊τ⌋₊, (Nat.floor_lt hτ.1).2 (by simpa using hτ.2), ⟨?_, ?_⟩, by ring⟩
      · linarith [Nat.floor_le hτ.1]
      · linarith [Nat.lt_floor_add_one τ]
    have even : ∀ l : ℕ, l < 68 → l % 2 = 0 → ∀ ρ ∈ Icc (-(1 / 500) : ℝ) (1 + 1 / 500),
        knotAt (l + ρ) = knotAt (k + σ) → ∃ p ∈ cutParts.flatten, knotAt (k + σ) ∈ p.region := by
      intro l hl h2 ρ hρ he
      refine ⟨_, mem_cutParts.1 l hl (by omega) (by omega), ?_⟩
      rw [wholeEdge, if_pos h2, ← he]
      exact ⟨ρ, by norm_num at hρ ⊢; exact hρ, rfl⟩
    rcases Nat.mod_two_eq_zero_or_one k with h2 | h2
    · exact even k hk h2 σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ rfl
    rcases lt_or_ge σ (1 / 500) with h3 | h3
    · refine even (k - 1) (by omega) (by omega) (1 + σ) ⟨by linarith [hσ.1], by linarith⟩ ?_
      rw [Nat.cast_pred (by omega)]
      congr 1
      ring
    rcases lt_or_ge (1 - 1 / 500) σ with h4 | h4
    · refine even ((k + 1) % 68) (by omega) (by omega) (σ - 1) ⟨by linarith, by linarith [hσ.2]⟩ ?_
      rw [knotAt_succ_mod hk, add_sub_cancel]
    have hrow := knotAt_row (σ := σ) ⟨by linarith, by linarith⟩
    rcases eq_or_ne k 43 with rfl | h43
    · rw [hrow.1, (windowCoord_cutWindow _).1, (windowCoord_cutWindow _).2] at hw
      have h5 : 3 / 4 < |(35 - (-4 + 50 * σ)) / 2| := by
        by_contra! hle
        exact hw ⟨by norm_num [abs_lt], by simpa using hle⟩
      rcases lt_abs.1 h5 with h5 | h5
      · exact ⟨_, mem_cutParts.2.1 _ (.head _), σ, by norm_num; constructor <;> linarith, rfl⟩
      · exact ⟨_, mem_cutParts.2.1 _ (.tail _ (.head _)), σ, by norm_num; constructor <;> linarith,
          rfl⟩
    rcases eq_or_ne k 63 with rfl | h63
    · rw [hrow.2, (windowCoord_cutWindow _).1, (windowCoord_cutWindow _).2] at hw
      have h5 : 3 / 4 < |(35 - (48 - 54 * σ)) / 2| := by
        by_contra! hle
        exact hw ⟨by norm_num [abs_lt], by simpa using hle⟩
      rcases lt_abs.1 h5 with h5 | h5
      · exact ⟨_, mem_cutParts.2.1 _ (.tail _ (.tail _ (.tail _ (.head _)))), σ,
          by norm_num; constructor <;> linarith, rfl⟩
      · exact ⟨_, mem_cutParts.2.1 _ (.tail _ (.tail _ (.head _))), σ,
          by norm_num; constructor <;> linarith, rfl⟩
    refine ⟨_, mem_cutParts.1 k hk h43 h63, ?_⟩
    rw [wholeEdge, if_neg (by omega)]
    exact ⟨σ, by norm_num; constructor <;> linarith, rfl⟩

end IsCut

end FurtherProofs.HaydenSundberg

end

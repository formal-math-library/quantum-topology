/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.CapLayer
import Canon.Lemmas.FurtherTheorems.SLnInjective.EdgeFan

/-!
# A cap at a port

Two neighbouring strands through the port of a side with opposite directions are joined by a cap at
the beginning of the tangle over the face.

## Main results

* `FurtherTheorems.SLnInjective.exists_isOver_cap`: such a tangle with its picture near the port.
-/

open scoped ContDiff Manifold
open Set Skein Skein.WebPicture CategoryTheory MonoidalCategory TangleB TangleB.Curve

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- An arch in the coordinate space. -/
theorem boxCoord_bendArc (x d t : ℝ) :
    boxCoord (bendArc x d false t) = !₂[smoothHump t, -(x + d * smoothStep t), 0] := by
  simp [boxCoord_apply, bendArc]

/-- The velocity of an arch in the coordinate space. -/
theorem boxCoord_deriv_bendArc (x d t : ℝ) : boxCoord (deriv (bendArc x d false) t) =
    !₂[deriv smoothHump t, -(d * deriv smoothStep t), 0] := by
  have h : deriv (bendArc x d false) t =
      (deriv (fun t => x + d * smoothStep t) t, deriv (fun _ => (0 : ℝ)) t, deriv smoothHump t) :=
    deriv_triple (((smoothStep_differentiableAt t).const_mul d).const_add x)
      (differentiableAt_const _) (smoothHump_hasDerivAt t).differentiableAt
  rw [h, boxCoord_apply, deriv_const_add, deriv_const_mul _ (smoothStep_differentiableAt t)]
  simp

/-- **The legs of a cap**: below the height `1/3` it consists of two vertical strands. -/
theorem exists_mem_upRay_bendArc_iff {x d c : ℝ} {s : Bool} {z : TangentPair (𝓡 3) Space}
    (hc : 0 ≤ c) (hz : z.1 0 < 1 / 3) :
    (∃ t ∈ Icc (-c) (1 + c), z ∈ upRay (boxCoord (bendArc x d false t))
      (dirSign (!s) • boxCoord (deriv (bendArc x d false) t))) ↔ -c ≤ z.1 0 ∧
        (z ∈ upRay !₂[z.1 0, -x, 0] (dirSign (!s) • !₂[1, 0, 0]) ∨
          z ∈ upRay !₂[z.1 0, -(x + d), 0] (dirSign s • !₂[1, 0, 0])) := by
  have h1 : ∀ t < 1 / 3, upRay (boxCoord (bendArc x d false t))
      (dirSign (!s) • boxCoord (deriv (bendArc x d false) t)) =
        upRay !₂[t, -x, 0] (dirSign (!s) • !₂[1, 0, 0]) := fun t ht => by
    rw [bendArc_of_le _ _ _ ht.le, deriv_bendArc_of_lt _ _ _ ht]
    simp [boxCoord_apply]
  have h2 : ∀ t > 2 / 3, upRay (boxCoord (bendArc x d false t))
      (dirSign (!s) • boxCoord (deriv (bendArc x d false) t)) =
        upRay !₂[1 - t, -(x + d), 0] (dirSign s • !₂[1, 0, 0]) := fun t ht => by
    have e : (!₂[-1, 0, 0] : Space) = -!₂[1, 0, 0] := by
      ext i
      fin_cases i <;> simp
    rw [bendArc_of_ge _ _ _ (le_of_lt ht), deriv_bendArc_of_gt _ _ _ ht]
    cases s <;> simp [boxCoord_apply, dirSign, e]
  constructor
  · rintro ⟨t, ht, h⟩
    have h0 : z.1 0 = smoothHump t := by
      rw [fst_of_mem_upRay h, boxCoord_bendArc]
      rfl
    rcases lt_or_ge t (1 / 3) with h3 | h3
    · rw [smoothHump_of_le h3.le] at h0
      rw [h1 t h3] at h
      rw [h0]
      exact ⟨ht.1, Or.inl h⟩
    rcases lt_or_ge (2 / 3) t with h4 | h4
    · rw [smoothHump_of_ge h4.le] at h0
      rw [h2 t h4] at h
      rw [h0]
      exact ⟨by linarith [ht.2], Or.inr h⟩
    · rw [smoothHump_eq] at h0
      have h5 := smoothStep_nonneg t
      have h6 := smoothStep_le_one t
      nlinarith
  · rintro ⟨h0, h | h⟩
    · exact ⟨z.1 0, ⟨h0, by linarith⟩, by rwa [h1 _ hz]⟩
    · exact ⟨1 - z.1 0, ⟨by linarith, by linarith⟩, by rwa [h2 _ (by linarith), sub_sub_cancel]⟩

variable {n : ℕ} {w : Fin 3 → List Bool} {P : List (ℝ × Bool)}

/-- Different ports are at the distance two. -/
theorem le_abs_portPlace_sub {k l : Fin 3} (h : k ≠ l) : 2 ≤ |portPlace k - portPlace l| := by
  rcases lt_or_gt_of_ne h with h | h
  · have : ((k : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast h
    rw [le_abs, portPlace, portPlace]
    exact .inl (by linarith)
  · have : ((l : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h
    rw [le_abs, portPlace, portPlace]
    exact .inr (by linarith)

/-- The ends of a tangle over vertices are at a given port or far from it. -/
theorem exists_eq_or_le_of_mem_rowPlaces (hP : ∀ a ∈ P, a.1 ≤ -4) (k : Fin 3) {p : ℝ × Bool}
    (hp : p ∈ rowPlaces n w P) :
    (∃ l, (3 - strandPlace k (w k).length l, !(w k).get l) = p) ∨
      7 / 4 ≤ |3 - p.1 - portPlace k| := by
  rcases mem_rowPlaces.1 hp with ⟨k', l, rfl⟩ | ⟨a, ha, l, rfl⟩
  · rcases eq_or_ne k' k with rfl | h
    · exact .inl ⟨l, rfl⟩
    · have h1 := le_abs_portPlace_sub h
      have h2 := abs_le.1 (abs_strandPos_div_le l)
      refine .inr ?_
      rw [strandPlace, le_abs]
      rw [le_abs] at h1
      exact h1.imp (fun h1 => by dsimp only; linarith) fun h1 => by dsimp only; linarith
  · have h2 := abs_le.1 (abs_strandPos_div_le l)
    have h3 : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.2
    have h4 := hP a ha
    refine .inr ?_
    rw [le_abs, portPlace]
    exact .inr (by dsimp only; linarith)

/-- The ends of a tangle over vertices are on the bottom line of the box. -/
theorem pos_of_mem_rowPlaces (hP : ∀ a ∈ P, a.1 ≤ -4) {p : ℝ × Bool}
    (hp : p ∈ rowPlaces n w P) : 0 < p.1 := by
  rcases mem_rowPlaces.1 hp with ⟨k, l, rfl⟩ | ⟨a, ha, l, rfl⟩
  · have h2 := abs_le.1 (abs_strandPos_div_le l)
    have h3 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [strandPlace, portPlace]
    dsimp only
    linarith
  · have h2 := abs_le.1 (abs_strandPos_div_le l)
    have h4 := hP a ha
    dsimp only
    linarith

/-- **The picture at the bottom beside the vertices** consists of vertical strands. -/
theorem mem_rowPicture_iff_of_neg_three_lt (hP : ∀ a ∈ P, a.1 ≤ -4) {y : TangentPair (𝓡 3) Space}
    (hy : -3 < y.1 1) : y ∈ rowPicture n w P ↔ ∃ p ∈ rowPlaces n w P,
      y ∈ upRay !₂[y.1 0, 3 - p.1, 0] (dirSign (!p.2) • !₂[1, 0, 0]) := by
  constructor
  · rintro (h | h)
    · obtain ⟨k, h⟩ := mem_iUnion.1 h
      obtain ⟨l, h⟩ := mem_iUnion.1 h
      rw [oriented_upLine] at h
      obtain ⟨t, ht⟩ := mem_iUnion.1 h
      refine ⟨_, mem_rowPlaces.2 (.inl ⟨k, l, rfl⟩), ?_⟩
      have h0 : y.1 0 = t := by
        rw [fst_of_mem_upRay ht]
        rfl
      rwa [h0, sub_sub_cancel, Bool.not_not]
    · obtain ⟨a, ha, h⟩ := mem_iUnion₂.1 h
      rw [oriented_upFan] at h
      obtain ⟨l, h⟩ := mem_iUnion.1 h
      obtain ⟨t, h⟩ := mem_iUnion.1 h
      rw [fst_of_mem_upRay h] at hy
      have h1 : |strandPos n l / 4 * fan (16 * (t : ℝ) - 1)| ≤ 1 / 4 * 1 := by
        rw [abs_mul]
        exact mul_le_mul (abs_strandPos_div_le l)
          (abs_fan_le (by linarith [show (1 / 16 : ℝ) ≤ t from t.2])) (abs_nonneg _) (by norm_num)
      have h2 : -3 < a.1 + strandPos n l / 4 * fan (16 * (t : ℝ) - 1) := hy
      linarith [abs_le.1 h1, hP a ha]
  · rintro ⟨p, hp, h⟩
    rcases mem_rowPlaces.1 hp with ⟨k, l, rfl⟩ | ⟨a, ha, l, rfl⟩
    · refine .inl (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨l, ?_⟩⟩)
      rw [oriented_upLine]
      rw [sub_sub_cancel, Bool.not_not] at h
      exact mem_iUnion.2 ⟨_, h⟩
    · rw [fst_of_mem_upRay h] at hy
      have h2 : -3 < 3 - (3 - (a.1 + strandPos n l / 4)) := hy
      linarith [abs_le.1 (abs_strandPos_div_le l), hP a ha]

/-- **A cap at a port.**  The strands `j` and `j + 1` through the port of the side `k` are joined by
a cap between vertical strands, below a given class of framed tangles.  Near the port, from the
distance `0` to the distance `9/8` from the side, the picture is this cap. -/
theorem exists_isOver_cap (hP : IsVertexRow P) (hP' : ∀ a ∈ P, a.1 ≤ -4) {k : Fin 3} {j : ℕ}
    (hj : j + 2 ≤ (w k).length) {L R : List (ℝ × Bool)} {s : Bool} (hrow : rowPlaces n w P =
      L ++ [(3 - strandPlace k (w k).length ⟨j + 1, by omega⟩, s),
        (3 - strandPlace k (w k).length ⟨j, by omega⟩, !s)] ++ R)
    (g : FT.of ((L.map Prod.snd ++ []) ++ R.map Prod.snd) ⟶ FT.of []) :
    ∃ (a c : ℕ) (T : FramedTangleB a c), IsPlain T ∧
      FT.IsMember (((FT.of (L.map Prod.snd) ◁ (FramedHom.cap' s : FT.of [s, !s] ⟶ FT.of [])) ▷
        FT.of (R.map Prod.snd)) ≫ g) T ∧ IsOver n w P T ∧
      ∀ y : TangentPair (𝓡 3) Space, 0 ≤ y.1 0 → y.1 0 < 9 / 8 → |y.1 1 - portPlace k| < 3 / 8 →
        (∀ l : Fin (w k).length, (l : ℕ) ≠ j → (l : ℕ) ≠ j + 1 →
          y.1 1 ≠ strandPlace k (w k).length l) →
        (y ∈ facePicture n w P T ↔ ∃ t ∈ Icc (-(1 / 8) : ℝ) (9 / 8), y ∈ upRay
          !₂[smoothHump t + 1 / 8, strandPlace k (w k).length ⟨j + 1, by omega⟩ -
            1 / (2 * (w k).length) * smoothStep t, 0]
          (dirSign (!s) • !₂[deriv smoothHump t, -(1 / (2 * (w k).length) * deriv smoothStep t),
            0])) := by
  set N := (w k).length with hN
  set d : ℝ := 1 / (2 * N) with hd
  set x : ℝ := 3 - strandPlace k N ⟨j + 1, by omega⟩ with hx
  have hN0 : (2 : ℝ) ≤ N := by exact_mod_cast le_of_add_le_right hj
  have hd0 : 0 < d := by positivity
  -- the places of the strands through the port
  have hpl : ∀ l : Fin N, 3 - strandPlace k N l = x + (j + 1 - (l : ℕ)) * d := fun l => by
    rw [hx, strandPlace, strandPlace, strandPos, strandPos, hd]
    push_cast
    field_simp
    ring
  have hxd : 3 - strandPlace k N ⟨j, by omega⟩ = x + d := by
    rw [hpl]
    simp
  rw [hxd] at hrow
  -- the other ends
  have hmem : ∀ p ∈ L ++ R, p ∈ rowPlaces n w P := fun p hp => by
    rw [hrow]
    exact (List.mem_append.1 hp).elim (fun h => List.mem_append_left _ (List.mem_append_left _ h))
      fun h => List.mem_append_right _ h
  have hpw := pairwise_rowPlaces (n := n) (w := w) hP
  rw [hrow] at hpw
  obtain ⟨h1, hR, h2⟩ := List.pairwise_append.1 hpw
  obtain ⟨hL, -, h3⟩ := List.pairwise_append.1 h1
  have hLx : ∀ p ∈ L, p.1 < x := fun p hp => h3 p hp _ List.mem_cons_self
  have hRx : ∀ p ∈ R, x + d < p.1 := fun p hp => h2 (x + d, !s) (by simp) p hp
  have hfar : ∀ p ∈ L ++ R, (∃ l : Fin N, (l : ℕ) ≠ j ∧ (l : ℕ) ≠ j + 1 ∧
      3 - p.1 = strandPlace k N l) ∨ 7 / 4 ≤ |3 - p.1 - portPlace k| := fun p hp => by
    have hne : p.1 < x ∨ x + d < p.1 := (List.mem_append.1 hp).imp (hLx p) (hRx p)
    refine (exists_eq_or_le_of_mem_rowPlaces hP' k (hmem p hp)).imp_left ?_
    rintro ⟨l, rfl⟩
    have h4 := hpl l
    refine ⟨l, fun h => ?_, fun h => ?_, sub_sub_cancel _ _⟩
    · rw [h] at h4
      rcases hne with hne | hne <;> dsimp only at hne <;> linarith
    · rw [h] at h4
      push_cast at h4
      rcases hne with hne | hne <;> dsimp only at hne <;> linarith
  have hx4 := abs_le.1 (abs_strandPos_div_le (⟨j + 1, by omega⟩ : Fin N))
  have hx5 : x = 3 - portPlace k - strandPos N ⟨j + 1, by omega⟩ / 4 := by
    rw [hx, strandPlace]
    ring
  have hpk : portPlace k ≤ 2 := by
    have h3 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [portPlace]
    linarith
  obtain ⟨a, c, T, hT, hm, hpic⟩ := exists_capTangle hL hR hd0 (by linarith) (fun p hp =>
    ⟨pos_of_mem_rowPlaces hP' (hmem p (List.mem_append_left _ hp)), hLx p hp⟩) hRx (s := s) g
  -- the ends as vertical strands
  have hstr : ∀ z : TangentPair (𝓡 3) Space, (∃ p ∈ rowPlaces n w P,
      z ∈ upRay !₂[z.1 0, -p.1, 0] (dirSign (!p.2) • !₂[1, 0, 0])) ↔ (∃ p ∈ L ++ R,
        z ∈ upRay !₂[z.1 0, -p.1, 0] (dirSign (!p.2) • !₂[1, 0, 0])) ∨
          (z ∈ upRay !₂[z.1 0, -x, 0] (dirSign (!s) • !₂[1, 0, 0]) ∨
            z ∈ upRay !₂[z.1 0, -(x + d), 0] (dirSign s • !₂[1, 0, 0])) := fun z => by
    rw [hrow]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or,
      exists_eq_left, Bool.not_not]
    exact or_right_comm
  have hov : IsOver n w P T := fun y hy => by
    have h4 := exists_mem_upRay_bendArc_iff (x := x) (d := d) (s := s) (z := y) le_rfl (by linarith)
    rw [neg_zero, add_zero] at h4
    rw [hpic y (by linarith), mem_vertPicture, h4]
    by_cases h0 : 0 ≤ y.1 0
    · have h8 : (shiftPair !₂[1 / 8, 3, 0] y).1 0 = y.1 0 + 1 / 8 := rfl
      have h01 : y.1 0 ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
      rw [mem_rowPicture_iff (by rw [h8]; linarith), h8, and_iff_right h0, and_iff_right h01,
        and_iff_right h0]
      simp only [shiftPair_mem_upRay_iff]
      exact (hstr y).symm
    · exact iff_of_false (fun h => h0 (h.elim (fun h => h.1.1) And.left)) fun h => h0 h.1
  refine ⟨a, c, T, hT, hm, hov, fun y hy0 hy1 hyk hyl => ?_⟩
  obtain ⟨z, rfl⟩ := (bijective_shiftPair !₂[1 / 8, 3, 0]).2 y
  have h8 : (shiftPair !₂[1 / 8, 3, 0] z).1 0 = z.1 0 + 1 / 8 := rfl
  have h9 : (shiftPair !₂[1 / 8, 3, 0] z).1 1 = z.1 1 + 3 := rfl
  rw [h8] at hy0 hy1
  simp only [h9] at hyk hyl
  -- the other strands are not in the region
  have hno : ¬ ∃ p ∈ L ++ R,
      z ∈ upRay !₂[z.1 0, -p.1, 0] (dirSign (!p.2) • !₂[1, 0, 0]) := by
    rintro ⟨p, hp, h⟩
    have h4 : z.1 1 + 3 = 3 - p.1 := by
      rw [fst_of_mem_upRay h]
      show -p.1 + 3 = 3 - p.1
      ring
    rcases hfar p hp with ⟨l, hl, hl', h5⟩ | h5
    · exact hyl l hl hl' (h4.trans h5)
    · rw [← h4] at h5
      linarith
  have hcap : ∀ t : ℝ, shiftPair !₂[1 / 8, 3, 0] z ∈ upRay
      !₂[smoothHump t + 1 / 8, strandPlace k N ⟨j + 1, by omega⟩ - d * smoothStep t, 0]
      (dirSign (!s) • !₂[deriv smoothHump t, -(d * deriv smoothStep t), 0]) ↔
      z ∈ upRay (boxCoord (bendArc x d false t))
        (dirSign (!s) • boxCoord (deriv (bendArc x d false) t)) := fun t => by
    rw [boxCoord_bendArc, boxCoord_deriv_bendArc, ← shiftPair_mem_upRay_iff, ← sub_sub, hx,
      sub_sub_cancel]
  refine Iff.trans ?_ (exists_congr fun t => and_congr_right fun _ => hcap t).symm
  rcases lt_or_ge (z.1 0) 0 with h0 | h0
  · have hpk' : -2 ≤ portPlace k := by
      have h3 : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.2
      rw [portPlace]
      linarith
    rw [mem_facePicture_iff hov (by rw [h8]; linarith), mem_rowPicture_iff_of_neg_three_lt hP'
      (by rw [h9]; linarith [abs_lt.1 hyk])]
    simp only [h8, shiftPair_mem_upRay_iff]
    have h4 := exists_mem_upRay_bendArc_iff (x := x) (d := d) (s := s) (c := 1 / 8) (z := z)
      (by norm_num) (by linarith)
    rw [show (1 : ℝ) + 1 / 8 = 9 / 8 by norm_num, and_iff_right (by linarith)] at h4
    rw [hstr, or_iff_right hno, h4]
  · have h4 : shiftPair !₂[1 / 8, 3, 0] z ∈ facePicture n w P T ↔ z ∈ tanglePicture T := by
      refine (or_iff_right fun h => ?_).trans (bijective_shiftPair !₂[1 / 8, 3, 0]).1.mem_set_image
      have h5 : z.1 0 + 1 / 8 < 1 / 8 := h.2
      linarith
    rw [h4, hpic z (by linarith), or_iff_right fun h => hno (mem_vertPicture.1 h).2]
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, h⟩
    · rintro ⟨t, ht, h⟩
      have h5 : z.1 0 = smoothHump t := by
        rw [fst_of_mem_upRay h, boxCoord_bendArc]
        rfl
      refine ⟨t, ⟨?_, ?_⟩, h⟩
      · by_contra! h6
        rw [smoothHump_of_le (by linarith)] at h5
        linarith
      · by_contra! h6
        rw [smoothHump_of_ge (by linarith)] at h5
        linarith

end FurtherTheorems.SLnInjective

/-
Barycentric coordinates on the ribbons and coupons dual to the boundary of the 4-simplex.
-/
import Canon.Lemmas.FurtherTheory.DualSphere.Diagram

/-!
# The dual diagram of the boundary of the 4-simplex in coordinates

The barycentric coordinates, and their derivatives, along the ribbons and on the coupons of the
diagram dual to the boundary of the 4-simplex.

## Main definitions

* `FurtherTheory.DualSphere.corner m p`: the coordinates of the point drawn at `p`, at the vertices
  of the tetrahedron opposite to `m`.
* `FurtherTheory.DualSphere.part e`: the part of a ribbon in the tetrahedron where it starts
  (`e = false`) or ends.
-/

open scoped ContDiff
open RibbonGraphB Set

noncomputable section

namespace FurtherTheory.DualSphere

variable {m o : Fin 5} {v : ℝ}

/-- The points of the tetrahedron opposite to `m`. -/
theorem mem_simplex_facet_iff {m : Fin 5} {x : (BordismB.sphere 2).carrier} :
    x ∈ DefectTQFT.SphereModel.bordism.toTriangulation.simplex
      (TriangulationB.simplexBoundaryB.facet (n := 3) m).1 ↔ coord x m = 0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have e : coord (DefectTQFT.SphereModel.bordism.toTriangulation.toHomeomorph y) = y.1 :=
      congrArg Subtype.val (Homeomorph.symm_apply_apply _ y)
    rw [e]
    exact hy.2 m (Finset.notMem_erase m _)
  · intro h
    refine ⟨DefectTQFT.SphereModel.bordism.toTriangulation.toHomeomorph.symm x,
      ⟨?_, fun i hi => ?_⟩, Homeomorph.apply_symm_apply _ x⟩
    · obtain ⟨s, -, hs⟩ := mem_iUnion₂.1
        (DefectTQFT.SphereModel.bordism.toTriangulation.toHomeomorph.symm x).2
      exact hs.1
    · obtain rfl : i = m := by
        by_contra hne
        exact hi (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)
      exact h

/-- The coordinates along the half of a curve that starts opposite to `m`. -/
theorem coord_leg (h : m ≠ o) (hv : v ∈ Icc (0 : ℝ) (1 / 2)) (j : Fin 5) :
    coord (chart (draw (leg m o v))) j =
      (leg m o v j - leg m o v m) / (-4 - 5 * leg m o v m) := by
  rw [coord_chart_draw (isDrawn_leg h ⟨hv.1, by linarith [hv.2]⟩).1 (leg_self_le h hv),
    excess_eq (sum_leg _ _ _)]

theorem coord_leg_other (h : m ≠ o) (hv : v ∈ Icc (0 : ℝ) (1 / 2)) :
    coord (chart (draw (leg m o v))) o = share m o v :=
  coord_leg h hv o

theorem coord_leg_pos (h : m ≠ o) (hv : v ∈ Icc (0 : ℝ) (1 / 2)) {j : Fin 5} (hm : j ≠ m)
    (ho : j ≠ o) : 0 < coord (chart (draw (leg m o v))) j := by
  rw [coord_leg h hv]
  exact div_pos (by linarith [leg_self_add_one_le h hm ho hv.1 hv.2])
    (by linarith [leg_self_add_one_le_zero h hv.1 hv.2])

/-- Where the curve of a ribbon lies in a tetrahedron. -/
theorem coord_curve_eq_zero_iff (r : Fin 10) (e : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    coord (chart (draw (curve r s))) (ends r e) = 0 ↔ if e then 1 / 2 ≤ s else s ≤ 1 / 2 := by
  obtain ⟨e', v, hv, rfl, hl⟩ := exists_half r hs
  rw [hl]
  have hne := ends_ne r e'
  by_cases he : e = e'
  · subst he
    rw [coord_leg hne hv, sub_self, zero_div, eq_self_iff_true, true_iff]
    cases e
    · exact hv.2
    · show 1 / 2 ≤ 1 - v
      linarith [hv.2]
  · obtain rfl : e = !e' := by
      cases e <;> cases e' <;> simp_all
    rw [coord_leg_other hne hv, share_eq_zero_iff hne hv]
    cases e'
    · simp
      constructor
      · rintro rfl
        norm_num
      · intro h
        linarith [hv.2]
    · simp
      constructor
      · rintro rfl
        norm_num
      · intro h
        linarith [hv.2]

theorem coord_curve_pos (r : Fin 10) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {j : Fin 5}
    (h : ∀ e, j ≠ ends r e) : 0 < coord (chart (draw (curve r s))) j := by
  obtain ⟨e, v, hv, rfl, hl⟩ := exists_half r hs
  rw [hl]
  exact coord_leg_pos (ends_ne r e) hv (h _) (h _)

/-- The part of a ribbon that lies in the tetrahedron where it starts (`false`) or ends. -/
def part (e : Bool) : Set ℝ := if e then Icc (1 / 2) 1 else Icc 0 (1 / 2)

/-- The part of a ribbon in a tetrahedron is a half of it. -/
theorem setOf_mem_facet (r : Fin 10) (e : Bool) : {u | u ∈ Icc (0 : ℝ) 1 ∧
    draw (curve r u) ∈ openCube ∧ chart (draw (curve r u)) ∈
      DefectTQFT.SphereModel.bordism.toTriangulation.simplex
        (TriangulationB.simplexBoundaryB.facet (n := 3) (ends r e)).1} = part e := by
  ext u
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · have := (coord_curve_eq_zero_iff r e hu.1).1 (mem_simplex_facet_iff.1 hu.2.2)
    cases e
    · exact ⟨hu.1.1, this⟩
    · exact ⟨this, hu.1.2⟩
  · have h01 : u ∈ Icc (0 : ℝ) 1 := by
      cases e
      · exact ⟨hu.1, by linarith [hu.2]⟩
      · exact ⟨by linarith [hu.1], hu.2⟩
    refine ⟨h01, (isDrawn_leg (ends_ne r false) h01).2, mem_simplex_facet_iff.2
      ((coord_curve_eq_zero_iff r e h01).2 ?_)⟩
    cases e
    · exact hu.2
    · exact hu.1

/-- The part of a ribbon in a tetrahedron is the half of a curve. -/
theorem exists_of_mem_part (r : Fin 10) {e : Bool} {s : ℝ} (hs : s ∈ part e) :
    ∃ v ∈ Icc (0 : ℝ) (1 / 2), s = (if e then 1 - v else v) ∧
      curve r s = leg (ends r e) (ends r (!e)) v ∧
      legVelocity (ends r false) (ends r true) s =
        -outward e • legVelocity (ends r e) (ends r (!e)) v := by
  cases e
  · exact ⟨s, hs, rfl, rfl, by simp [outward]⟩
  · refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp, (leg_one_sub _ _ _).symm,
      funext fun j => ?_⟩
    have := legVelocity_one_sub (ends r false) (ends r true) (1 - s) j
    rw [sub_sub_cancel] at this
    simp [outward, this]

/-- Along a ribbon the coordinate of the vertex opposite to its triangle falls towards the
triangle. -/
theorem derivWithin_coord_curve (r : Fin 10) (e : Bool) {s : ℝ} (hs : s ∈ part e) :
    0 < outward e *
      derivWithin (fun s => coord (chart (draw (curve r s))) (ends r (!e))) (part e) s := by
  have hne := ends_ne r e
  cases e
  · have h1 : derivWithin (fun s => coord (chart (draw (curve r s))) (ends r true)) (part false) s =
        shareVelocity (ends r false) (ends r true) s := by
      refine ((hasDerivAt_share hne hs.1 hs.2).hasDerivWithinAt.congr
        (fun u hu => ?_) ?_).derivWithin (uniqueDiffOn_Icc (by norm_num) s hs)
      · exact coord_leg_other hne hu
      · exact coord_leg_other hne hs
    rw [Bool.not_false, h1, outward, if_neg (by decide)]
    linarith [shareVelocity_neg (o := ends r true) hne hs.1 hs.2]
  · have hs' : 1 - s ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h1 : derivWithin (fun s => coord (chart (draw (curve r s))) (ends r false)) (part true) s =
        -shareVelocity (ends r true) (ends r false) (1 - s) := by
      have hd := (hasDerivAt_share hne hs'.1 hs'.2).scomp s ((hasDerivAt_id' s).const_sub 1)
      have hc : ∀ u ∈ part true, coord (chart (draw (curve r u))) (ends r false) =
          (share (ends r true) (ends r false) ∘ fun u => 1 - u) u := fun u hu => by
        rw [curve, ← leg_one_sub (ends r true)]
        exact coord_leg_other hne ⟨by linarith [hu.2], by linarith [hu.1]⟩
      refine ((hd.hasDerivWithinAt.congr hc (hc s hs)).derivWithin
        (uniqueDiffOn_Icc (by norm_num) s hs)).trans ?_
      simp
    rw [Bool.not_true, h1, outward, if_pos rfl]
    linarith [shareVelocity_neg (o := ends r false) hne hs'.1 hs'.2]

/-- The coordinates at the middle of a square, and along it. -/
theorem coord_square {q : ℝ × ℝ} (hq : q ∈ unitSquare) (m j : Fin 5) :
    coord (chart (draw (square m q))) j =
      (side m (q - (1 / 2, 1 / 2)) j + if j = m then 0 else 4) / 16 := by
  have h : ∀ j, square m q m ≤ square m q j := fun j => by
    by_cases hj : j = m
    · rw [hj]
    · linarith [square_self_add_one_le m hq hj]
  rw [coord_chart_draw (isDrawn_square m hq).1 h, excess_eq (sum_square _ _), square_self,
    square_eq]
  congr 1
  · split_ifs <;> ring
  · norm_num

/-- The derivatives of the coordinates along a square. -/
theorem hasFDerivAt_coord_square {q : ℝ × ℝ} (hq : q ∈ unitSquare) {m j : Fin 5} (hj : j ≠ m) :
    HasFDerivAt (fun q => coord (chart (draw (square m q))) j)
      ((rightSign m j / 1600 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((-1) ^ (m : ℕ) * upSign m j / 3200 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have hopen : IsOpen {u : Fin 5 → ℝ | ∀ j, j ≠ m → u m < u j} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_apply _) (continuous_apply _)
  have hev : ∀ᶠ p in nhds q, IsDrawn (square m p) ∧ ∀ j, j ≠ m → square m p m < square m p j :=
    ((contDiff_square m).continuous.continuousAt.eventually
      (isOpen_isDrawn.mem_nhds (isDrawn_square m hq).1)).and
      ((contDiff_square m).continuous.continuousAt.eventually (hopen.mem_nhds fun j hj => by
        linarith [square_self_add_one_le m hq hj]))
  have hd : HasFDerivAt (fun p : ℝ × ℝ => (side m (p - (1 / 2, 1 / 2)) j + 4) / 16)
      ((rightSign m j / 1600 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((-1) ^ (m : ℕ) * upSign m j / 3200 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).fun_const_smul
      (rightSign m j / 1600 : ℝ)
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).fun_const_smul
      ((-1) ^ (m : ℕ) * upSign m j / 3200 : ℝ)
    refine ((h1.fun_add h2).add_const ((4 - rightSign m j / 200 -
      (-1) ^ (m : ℕ) * upSign m j / 400) / 16 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p => ?_)
    simp [side]
    ring
  refine hd.congr_of_eventuallyEq (hev.mono fun p hp => ?_)
  have h : ∀ j, square m p m ≤ square m p j := fun j => by
    rcases eq_or_ne j m with rfl | hj
    · exact le_rfl
    · exact (hp.2 j hj).le
  show coord (chart (draw (square m p))) j = _
  rw [coord_chart_draw hp.1 h, excess_eq (sum_square _ _), square_self, square_eq, if_neg hj]
  norm_num

/-- The coordinates of a drawn point at the vertices of the tetrahedron opposite to `m`. -/
def corner (m : Fin 5) (p : ℝ × ℝ × ℝ) (k : Fin 4) : ℝ := coord (chart p) (m.succAbove k)

/-- The coordinates of the points of a square. -/
theorem corner_square (m : Fin 5) {q : ℝ × ℝ} (hq : q ∈ unitSquare) (k : Fin 4) :
    corner m (draw (square m q)) k = 1 / 4 + ![-1, 1, 1, -1] k * (q.1 - 1 / 2) / 1600 +
      (-1) ^ (m : ℕ) * ![1, -1, 1, -1] k * (q.2 - 1 / 2) / 3200 := by
  rw [corner, coord_square hq, if_neg (Fin.succAbove_ne m k), side, rightSign_succAbove,
    upSign_succAbove]
  fin_cases k <;> simp <;> ring

theorem corner_square_pos (m : Fin 5) {q : ℝ × ℝ} (hq : q ∈ unitSquare) (k : Fin 4) :
    0 < corner m (draw (square m q)) k := by
  rw [corner_square m hq]
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ : (0 ≤ q.1 ∧ q.1 ≤ 1) ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 := hq
  rcases neg_one_pow_eq_or ℝ (m : ℕ) with h | h <;> rw [h] <;> fin_cases k <;> simp <;> linarith

/-- The coordinates of a square grow to the right and upwards. -/
theorem fderiv_corner_square_pos (m : Fin 5) {q : ℝ × ℝ} (hq : q ∈ unitSquare) {z : ℝ × ℝ}
    (hz : z ≠ 0) : 0 < z.1 * fderiv ℝ (fun q => corner m (draw (square m q)) 1 +
        corner m (draw (square m q)) 2) q z +
      (-1) ^ (m : ℕ) * z.2 * fderiv ℝ (fun q => corner m (draw (square m q)) 0 +
        corner m (draw (square m q)) 2) q z := by
  have h := fun k => hasFDerivAt_coord_square hq (Fin.succAbove_ne m k)
  have h1 := ((h 1).fun_add (h 2)).fderiv
  have h2 := ((h 0).fun_add (h 2)).fderiv
  simp only [corner]
  rw [h1, h2]
  simp only [rightSign_succAbove, upSign_succAbove]
  have hs : ((-1 : ℝ) ^ (m : ℕ)) * (-1) ^ (m : ℕ) = 1 := by
    rw [← mul_pow]
    norm_num
  have e : 0 < z.1 ^ 2 + z.2 ^ 2 := by
    rcases eq_or_ne z.1 0 with h | h
    · have : z.2 ≠ 0 := fun h' => hz (Prod.ext h h')
      positivity
    · positivity
  simp
  rcases neg_one_pow_eq_or ℝ (m : ℕ) with h | h <;> rw [h] <;>
    nlinarith [sq_nonneg z.1, sq_nonneg z.2]

/-- The coordinates along the half of a curve, paired with signs. -/
theorem corner_leg (i : Fin 4) (hv : v ∈ Icc (0 : ℝ) (1 / 2)) :
    let w := leg m (m.succAbove i) v
    let x := corner m (draw w)
    let S := -4 - 5 * w m
    0 < S ∧ S ≤ 16 ∧ x 0 + x 1 + x 2 + x 3 = 1 ∧
      S * (![-1, 1, 1, -1] i * (-x 0 + x 1 + x 2 - x 3)) ≤ -(1 / 100) - 2 * v ∧
      S * (![1, -1, 1, -1] i * (x 0 - x 1 + x 2 - x 3)) ≤ -(1 / 100) - 2 * v := by
  intro w x S
  have h : m ≠ m.succAbove i := (Fin.succAbove_ne m i).symm
  have hS : 0 < S := by linarith [leg_self_add_one_le_zero h hv.1 hv.2]
  have hx : ∀ k, S * x k = w (m.succAbove k) - w m := fun k => by
    show S * coord (chart (draw w)) (m.succAbove k) = _
    rw [coord_leg h hv]
    exact mul_div_cancel₀ _ hS.ne'
  have hm : w m = v ^ 2 * (1 - v - 1 / 200) - 4 * (1 - v) := leg_self h v
  have hw : ∑ j, w j = -4 := sum_leg _ _ v
  have hR : ∑ j, ((rightSign m (m.succAbove i) * rightSign m j : ℤ) : ℝ) * w j ≤ _ :=
    sum_rightSign_leg_le h hv.1 hv.2
  have hU : ∑ j, ((upSign m (m.succAbove i) * upSign m j : ℤ) : ℝ) * w j ≤ _ :=
    sum_upSign_leg_le h hv.1 hv.2
  rw [Fin.sum_univ_succAbove _ m, Fin.sum_univ_four] at hw hR hU
  simp only [rightSign_succAbove, upSign_succAbove] at hR hU
  rw [(by decide : ∀ m, rightSign m m = 0) m] at hR
  rw [(by decide : ∀ m, upSign m m = 0) m] at hU
  have hS' : S = -4 - 5 * w m := rfl
  clear_value S x w
  refine ⟨hS, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (sq_nonneg v) (show 0 ≤ 1 - v - 1 / 200 by linarith [hv.2]), hv.1]
  · refine mul_left_cancel₀ hS.ne' ?_
    linear_combination hx 0 + hx 1 + hx 2 + hx 3 + hw - hS'
  · clear hU
    fin_cases i <;> simp at hR ⊢ <;> linarith [hx 0, hx 1, hx 2, hx 3]
  · clear hR
    fin_cases i <;> simp at hU ⊢ <;> linarith [hx 0, hx 1, hx 2, hx 3]

/-- On its half the curve lies in the quarter of the tetrahedron that faces its triangle. -/
theorem corner_leg_lt (i : Fin 4) (hv : v ∈ Icc (0 : ℝ) (1 / 2)) :
    let x := corner m (draw (leg m (m.succAbove i) v))
    x i + x (i + 2) < 1 / 2 ∧ x i + x i.rev < 1 / 2 := by
  intro x
  obtain ⟨hS, -, h1, hR, hU⟩ := corner_leg (m := m) i hv
  have key : ∀ {S y : ℝ}, 0 < S → S * y ≤ -(1 / 100) - 2 * v → y < 0 := fun {S y} hS h => by
    by_contra hy
    linarith [mul_nonneg hS.le (not_lt.1 hy), hv.1]
  have hR' := key hS hR
  have hU' := key hS hU
  change x 0 + x 1 + x 2 + x 3 = 1 at h1
  change _ * (-x 0 + x 1 + x 2 - x 3) < 0 at hR'
  change _ * (x 0 - x 1 + x 2 - x 3) < 0 at hU'
  clear_value x
  fin_cases i <;> simp [Fin.rev] at hR' hU' ⊢ <;> constructor <;> linarith

/-- A curve passes neither over nor under the square where it starts. -/
theorem draw_leg_eq_of_corner_eq (i : Fin 4) (hv : v ∈ Icc (0 : ℝ) (1 / 2)) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    let x := corner m (draw (leg m (m.succAbove i) v))
    let y := corner m (draw (square m q))
    x 1 + x 2 = y 1 + y 2 → x 0 + x 2 = y 0 + y 2 →
      draw (leg m (m.succAbove i) v) = draw (square m q) := by
  intro x y h1 h2
  obtain ⟨hS, hS', hx, -, hU⟩ := corner_leg (m := m) i hv
  change x 0 + x 1 + x 2 + x 3 = 1 at hx
  change _ * (_ * (x 0 - x 1 + x 2 - x 3)) ≤ _ at hU
  have hy : ∀ k, y k = _ := corner_square m hq
  have hy1 : y 1 + y 2 = 1 / 2 + (q.1 - 1 / 2) / 800 := by
    rw [hy, hy]
    simp
    ring
  have hy2 : y 0 + y 2 = 1 / 2 + (-1) ^ (m : ℕ) * (q.2 - 1 / 2) / 1600 := by
    rw [hy, hy]
    simp
    ring
  have e : x 0 - x 1 + x 2 - x 3 = (-1) ^ (m : ℕ) * (q.2 - 1 / 2) / 800 := by linarith
  rw [e] at hU
  obtain ⟨⟨hx0, hx1⟩, hy0, hy1'⟩ : (0 ≤ q.1 ∧ q.1 ≤ 1) ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 := hq
  have hκ : (-1 : ℝ) ^ (m : ℕ) * ![1, -1, 1, -1] i = 1 ∨
      (-1 : ℝ) ^ (m : ℕ) * ![1, -1, 1, -1] i = -1 := by
    rcases neg_one_pow_eq_or ℝ (m : ℕ) with h | h <;> rw [h] <;> fin_cases i <;> simp
  set S := -4 - 5 * leg m (m.succAbove i) v m
  obtain ⟨hv0, hq2⟩ : v = 0 ∧ q.2 = 1 / 2 - (-1) ^ (m : ℕ) * ![1, -1, 1, -1] i / 2 := by
    have hU' : S * ((-1) ^ (m : ℕ) * ![1, -1, 1, -1] i * (q.2 - 1 / 2) / 800) ≤
        -(1 / 100) - 2 * v := by
      refine le_trans (le_of_eq ?_) hU
      ring
    rcases hκ with hκ | hκ <;> rw [hκ] at hU' ⊢
    · constructor <;> nlinarith [hv.1]
    · constructor <;> nlinarith [hv.1]
  subst hv0
  have hl := leg_zero m (m.succAbove i)
  set q' : ℝ × ℝ := (1 / 2 - rightSign m (m.succAbove i) / 4,
    1 / 2 - (-1) ^ (m : ℕ) * upSign m (m.succAbove i) / 2) with hq'
  have h2' : q'.2 = q.2 := by
    rw [hq2, hq', upSign_succAbove]
    fin_cases i <;> simp
  have h1' : q'.1 = q.1 := by
    have hmem : q' ∈ unitSquare := by
      refine ⟨?_, h2' ▸ ⟨hy0, hy1'⟩⟩
      rw [hq', rightSign_succAbove]
      fin_cases i <;> norm_num
    have hx' : ∀ k, x k = _ := fun k => (congrArg (fun w => corner m (draw w) k) hl).trans
      (corner_square m hmem k)
    have : x 1 + x 2 = 1 / 2 + (q'.1 - 1 / 2) / 800 := by
      rw [hx', hx']
      simp
      ring
    linarith
  rw [hl, Prod.ext h1' h2']

/-- The derivatives of the coordinates at a drawn point, in the directions that are drawn. -/
def cornerVelocity (m : Fin 5) (w ξ : Fin 5 → ℝ) (k : Fin 4) : ℝ :=
  fderiv ℝ (fun p => corner m p k) (draw w) (fderiv ℝ draw w ξ)

/-- The derivatives of the coordinates along the half of a curve. -/
theorem cornerVelocity_leg (i : Fin 4) (hv : v ∈ Ico (0 : ℝ) (1 / 2)) {ξ : Fin 5 → ℝ}
    (hξ : ∑ j, ξ j = 0) (k : Fin 4) :
    let w := leg m (m.succAbove i) v
    cornerVelocity m w ξ k = ((ξ (m.succAbove k) - ξ m) * (-4 - 5 * w m) +
      5 * ξ m * (w (m.succAbove k) - w m)) / (-4 - 5 * w m) ^ 2 := by
  intro w
  have h : m ≠ m.succAbove i := (Fin.succAbove_ne m i).symm
  have hm : ∀ j, j ≠ m → w m < w j := fun j hj => by
    by_cases ho : j = m.succAbove i
    · have := leg_other_sub h v
      have hp : 0 < (1 - 2 * v) * (4 + v * (1 - v) - 1 / 200) :=
        mul_pos (by linarith [hv.2]) (by nlinarith [hv.1, hv.2])
      rw [ho]
      linarith
    · linarith [leg_self_add_one_le h hj ho hv.1 hv.2.le]
  refine (fderiv_coord_draw (isDrawn_leg h ⟨hv.1, by linarith [hv.2]⟩).1 hm ξ _).trans ?_
  rw [excess_eq (sum_leg _ _ v)]
  have e : excess m ξ = -5 * ξ m := by
    simp [excess, Finset.sum_sub_distrib, hξ]
  rw [e]
  congr 1
  ring

theorem insertNth_apply (i : Fin 4) (a b c : ℝ) :
    ((i.insertNth (0 : ℝ) ![a, b, c] : Fin 4 → ℝ) 1, (i.insertNth (0 : ℝ) ![a, b, c] : Fin 4 → ℝ) 2,
      (i.insertNth (0 : ℝ) ![a, b, c] : Fin 4 → ℝ) 3) =
        (![(a, b, c), (0, b, c), (b, 0, c), (b, c, 0)] : Fin 4 → ℝ × ℝ × ℝ) i := by
  fin_cases i <;> rfl

/-- The velocity of the half of a curve, the direction along its triangle and the direction across
both, as seen in coordinates. -/
theorem det3_cornerVelocity_leg (i : Fin 4) (hv : v ∈ Ico (0 : ℝ) (1 / 2)) :
    let w := leg m (m.succAbove i) v
    let δ := cornerVelocity m w (legVelocity m (m.succAbove i) v)
    let f := cornerVelocity m w fun j => tilt m (m.succAbove i) j
    let n : Fin 4 → ℝ := i.insertNth 0 ![1, -2, 1]
    (-1) ^ (i : ℕ) * det3 (δ 1, δ 2, δ 3) (n 1, n 2, n 3) (f 1, f 2, f 3) < 0 := by
  intro w δ f n
  have h : m ≠ m.succAbove i := (Fin.succAbove_ne m i).symm
  have hS : 0 < -4 - 5 * w m := by linarith [leg_self_add_one_le_zero h hv.1 hv.2.le]
  have hδ : ∀ k, δ k = _ := cornerVelocity_leg (m := m) i hv (sum_legVelocity m (m.succAbove i) v)
  have ht : ∑ j, (tilt m (m.succAbove i) j : ℝ) = 0 := by
    exact_mod_cast (by decide : ∀ m o, m ≠ o → ∑ j, tilt m o j = 0) m _ h
  have hf : ∀ k, f k = _ := cornerVelocity_leg (m := m) i hv ht
  have hi : δ i < 0 := (hδ i).trans_lt (shareVelocity_neg h hv.1 hv.2.le)
  have hsum : δ 0 + δ 1 + δ 2 + δ 3 = 0 := by
    have e1 := sum_legVelocity m (m.succAbove i) v
    have e2 := sum_leg m (m.succAbove i) v
    rw [Fin.sum_univ_succAbove _ m, Fin.sum_univ_four] at e1 e2
    rw [hδ, hδ, hδ, hδ, ← add_div, ← add_div, ← add_div]
    refine div_eq_zero_iff.2 (Or.inl ?_)
    linear_combination (-4 - 5 * w m) * e1 + 5 * legVelocity m (m.succAbove i) v m * e2
  have hf' : (f 1, f 2, f 3) = (-4 - 5 * w m)⁻¹ •
      (![(-1, 0, 1), (0, 0, 1), (0, 0, 1), (0, 1, 0)] : Fin 4 → ℝ × ℝ × ℝ) i := by
    have e1 : ∀ k, f k = (-4 - 5 * w m)⁻¹ * tilt m (m.succAbove i) (m.succAbove k) := fun k => by
      rw [hf, (by decide : ∀ m o, tilt m o m = 0) m]
      have : -4 - 5 * leg m (m.succAbove i) v m ≠ 0 := hS.ne'
      change _ = (-4 - 5 * leg m (m.succAbove i) v m)⁻¹ * _
      field_simp
      simp
    have e2 := (by decide : ∀ m i, (tilt m (m.succAbove i) (m.succAbove 1),
      tilt m (m.succAbove i) (m.succAbove 2), tilt m (m.succAbove i) (m.succAbove 3)) =
        (![(-1, 0, 1), (0, 0, 1), (0, 0, 1), (0, 1, 0)] : Fin 4 → ℤ × ℤ × ℤ) i) m i
    rw [e1, e1, e1]
    clear_value w δ f
    fin_cases i <;> simp_all
  have hn : (n 1, n 2, n 3) = _ := insertNth_apply i 1 (-2) 1
  rw [hf', hn]
  have key : (-1) ^ (i : ℕ) * det3 (δ 1, δ 2, δ 3)
      ((![(1, -2, 1), (0, -2, 1), (-2, 0, 1), (-2, 1, 0)] : Fin 4 → ℝ × ℝ × ℝ) i)
      ((-4 - 5 * w m)⁻¹ • (![(-1, 0, 1), (0, 0, 1), (0, 0, 1), (0, 1, 0)] : Fin 4 → ℝ × ℝ × ℝ) i) =
        2 * (-4 - 5 * w m)⁻¹ * δ i := by
    clear_value w δ f
    fin_cases i <;> simp [det3] <;>
      first | ring1 | linear_combination (-2 * (-4 - 5 * w m)⁻¹) * hsum
  rw [key]
  exact mul_neg_of_pos_of_neg (by positivity) hi

/-- Where the half of a curve leaves its square, the front of the square agrees with the side of
its triangle. -/
theorem det3_cornerVelocity_leg_zero (i : Fin 4) :
    let δ := cornerVelocity m (leg m (m.succAbove i) 0) (legVelocity m (m.succAbove i) 0)
    let n : Fin 4 → ℝ := i.insertNth 0 ![1, -2, 1]
    (-1) ^ (i : ℕ) * det3 (δ 1, δ 2, δ 3) (n 1, n 2, n 3) (-1, 1, 1) < 0 := by
  intro δ n
  have h : m ≠ m.succAbove i := (Fin.succAbove_ne m i).symm
  have hδ : ∀ k, δ k = -(1597 / 25600) * start m (m.succAbove i) (m.succAbove k) := fun k => by
    refine (cornerVelocity_leg (m := m) i (by norm_num) (sum_legVelocity m (m.succAbove i) 0)
      k).trans ?_
    have h1 : leg m (m.succAbove i) 0 m = -4 := by
      rw [leg_self h]
      norm_num
    rw [legVelocity_zero h, legVelocity_zero h, h1, (by decide : ∀ m o, start m o m = 0) m]
    push_cast
    ring
  have e2 := (by decide : ∀ m i, (start m (m.succAbove i) (m.succAbove 1),
    start m (m.succAbove i) (m.succAbove 2), start m (m.succAbove i) (m.succAbove 3)) =
      (![(-2, 0, 0), (2, 0, 0), (0, 2, -2), (0, -2, 2)] : Fin 4 → ℤ × ℤ × ℤ) i) m i
  have hn : (n 1, n 2, n 3) = _ := insertNth_apply i 1 (-2) 1
  rw [hn, hδ, hδ, hδ]
  clear hδ hn
  clear_value δ
  fin_cases i <;> simp at e2 ⊢ <;> simp [e2, det3] <;> norm_num

theorem neg_one_pow_ends {r : Fin 10} {e : Bool} {i : Fin 4}
    (hi : (ends r e).succAbove i = ends r (!e)) :
    (-1 : ℝ) ^ (ends r e : ℕ) * (-1) ^ (i : ℕ) = outward e := by
  have h := upSign_ends r e
  rw [← hi, upSign_succAbove] at h
  have h' : (-1 : ℤ) ^ (ends r e : ℕ) * (-1) ^ (i : ℕ) = if e then 1 else -1 := by
    rw [← h]
    fin_cases i <;> rfl
  have h'' : (-1 : ℝ) ^ (ends r e : ℕ) * (-1) ^ (i : ℕ) = if e then 1 else -1 := by
    exact_mod_cast h'
  rw [h'', outward]

/-- The ribbons are framed by their triangles, and by the front of their coupons. -/
theorem det3_curve {r : Fin 10} {e : Bool} {i : Fin 4} (hi : (ends r e).succAbove i = ends r (!e))
    {s : ℝ} (hs : s ∈ part e) (hpos : 0 < corner (ends r e) (draw (curve r s)) i) :
    let d := fun (v : ℝ × ℝ × ℝ) (k : Fin 4) =>
      fderiv ℝ (fun p => corner (ends r e) p k) (draw (curve r s)) v
    let δ := d (deriv (fun s => draw (curve r s)) s)
    let f := d (fderiv ℝ draw (curve r s) fun j => tilt (ends r false) (ends r true) j)
    let n : Fin 4 → ℝ := i.insertNth 0 ![1, -2, 1]
    0 < (-1) ^ (ends r e : ℕ) * det3 (δ 1, δ 2, δ 3) (n 1, n 2, n 3) (f 1, f 2, f 3) ∧
      ((∃ c, draw (curve r s) ∈ (fun q => draw (square c q)) '' unitSquare) →
        0 < (-1) ^ (ends r e : ℕ) * det3 (δ 1, δ 2, δ 3) (n 1, n 2, n 3) (-1, 1, 1)) := by
  intro d δ f n
  obtain ⟨v, hv, -, hc, hl⟩ := exists_of_mem_part r hs
  have hne := ends_ne r e
  have hv' : v ∈ Ico (0 : ℝ) (1 / 2) := by
    refine ⟨hv.1, hv.2.lt_of_ne fun h => hpos.ne' ?_⟩
    rw [corner, hi, hc, h]
    exact (coord_leg_other hne (by norm_num)).trans (share_half hne)
  have ht : (fun j => (tilt (ends r false) (ends r true) j : ℝ)) =
      fun j => (tilt (ends r e) (ends r (!e)) j : ℝ) := by
    cases e
    · rfl
    · rw [tilt_comm (ends r false)]
      rfl
  rw [← hi] at hc hl ht
  have hδ : ∀ k, δ k = -outward e * cornerVelocity (ends r e)
      (leg (ends r e) ((ends r e).succAbove i) v)
        (legVelocity (ends r e) ((ends r e).succAbove i) v) k := fun k => by
    simp only [δ, d]
    rw [deriv_draw_curve, hl, hc, map_smul, map_smul, smul_eq_mul]
    rfl
  have hf : ∀ k, f k = cornerVelocity (ends r e) (leg (ends r e) ((ends r e).succAbove i) v)
      (fun j => tilt (ends r e) ((ends r e).succAbove i) j) k := fun k => by
    simp only [f, d]
    rw [ht, hc]
    rfl
  have hs := neg_one_pow_ends hi
  have ho : outward e * outward e = 1 := by cases e <;> simp [outward]
  have hi2 : (-1 : ℝ) ^ (i : ℕ) * (-1) ^ (i : ℕ) = 1 := by
    rw [← mul_pow]
    norm_num
  have key : ∀ (x y : ℝ × ℝ × ℝ) (a b c : ℝ), (-1) ^ (i : ℕ) * det3 (a, b, c) x y < 0 →
      0 < (-1) ^ (ends r e : ℕ) * det3 (-outward e * a, -outward e * b, -outward e * c) x y := by
    intro x y a b c h
    have e1 : det3 (-outward e * a, -outward e * b, -outward e * c) x y =
        -outward e * det3 (a, b, c) x y := by
      simp only [det3]
      ring
    have e2 : (-1) ^ (ends r e : ℕ) * (-outward e * det3 (a, b, c) x y) =
        -(outward e * outward e * ((-1) ^ (i : ℕ) * det3 (a, b, c) x y)) := by
      rw [← hs]
      linear_combination ((-1 : ℝ) ^ (ends r e : ℕ)) ^ 2 * (-1) ^ (i : ℕ) * det3 (a, b, c) x y * hi2
    rw [e1, e2, ho]
    linarith
  refine ⟨?_, fun ⟨c, q, hq, hcq⟩ => ?_⟩
  · rw [hδ, hδ, hδ, hf, hf, hf]
    exact key _ _ _ _ _ (det3_cornerVelocity_leg i hv')
  · rw [hδ, hδ, hδ]
    refine key _ _ _ _ _ ?_
    have h0 : v = 0 := (eq_of_draw_leg_eq_square (Fin.succAbove_ne _ _).symm hv hq
      ((congrArg draw hc).symm.trans hcq.symm)).2.1
    subst h0
    exact det3_cornerVelocity_leg_zero i

end FurtherTheory.DualSphere

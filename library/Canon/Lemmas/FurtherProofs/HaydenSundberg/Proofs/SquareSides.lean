/-
Roundings of the polygon of the knot of Hayden and Sundberg show the face of the bands as a square.
-/
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.KnotPolygon
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.SquareFace
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RoundingHomeomorph
import Canon.Lemmas.FurtherProofs.HaydenSundberg.RoundedDrawing

/-!
# The square face of a rounding

The polygon of the knot `J` draws the face of its two bands as a square.  A rounding with short
corners is the link of a frame that shows this square: it runs along the sides, and elsewhere it
stays in small boxes, which are compared with the square in integers.

## Main results

* `FurtherProofs.HaydenSundberg.hasSquareFace_of_isRounding`
-/

noncomputable section

open Set Knot Diagram Diagram.IntPolygons Knot.HaydenSundberg FurtherProofs.DiscPair
open scoped Manifold

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ### The first crossing on a straight run -/

/-- A point reached from one end by moving towards the other is between them. -/
theorem mem_segment_of_smul {F : Type*} [AddCommGroup F] [Module ℝ F] {x y z e : F} {c c' : ℝ}
    (hc : 0 ≤ c) (hc' : 0 ≤ c') (h : y - x = c • e) (h' : z - y = c' • e) : y ∈ segment ℝ x z := by
  rcases (add_nonneg hc hc').eq_or_lt with h0 | h0
  · have : c = 0 := by linarith
    rw [this, zero_smul, sub_eq_zero] at h
    exact h ▸ left_mem_segment ℝ y z
  · refine mem_segment_iff_sameRay.2 ?_
    rw [h, h']
    exact (SameRay.refl e).nonneg_smul_left hc |>.nonneg_smul_right hc'

/-- On a curve that runs straight to a crossing the points before the first crossing form a
segment. -/
theorem setOf_first_eq_segment {γ : ℝ → E2} {C : Set E2} {T : ℝ} {e : E2} (hT : 0 < T) (he : e ≠ 0)
    (hγ : Continuous γ) (hC : γ T ∈ C) (hfree : ∀ t ∈ Ioo 0 T, γ t ∉ C)
    (hdir : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ∃ c ≥ (0 : ℝ), γ t - γ s = c • e) :
    {x | ∃ θ ≥ (0 : ℝ), x = γ θ ∧ ∀ θ' ∈ Ioo 0 θ, γ θ' ∉ C} = segment ℝ (γ 0) (γ T) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have h1 : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  ext x
  constructor
  · rintro ⟨θ, hθ, rfl, hθ'⟩
    have hle : θ ≤ T := le_of_not_gt fun h => hθ' T ⟨hT, h⟩ hC
    obtain ⟨c, hc, h2⟩ := hdir 0 h0 θ ⟨hθ, hle⟩ hθ
    obtain ⟨c', hc', h3⟩ := hdir θ ⟨hθ, hle⟩ T h1 hle
    exact mem_segment_of_smul hc hc' h2 h3
  · rw [segment_eq_image_lineMap]
    rintro ⟨s, hs, rfl⟩
    obtain ⟨c, hc, h2⟩ := hdir 0 h0 T h1 hT.le
    obtain ⟨y, hy, hys⟩ := exists_apply_eq_of_straight (g := γ)
      (f := fun t => AffineMap.lineMap (γ 0) (γ T) (t / T)) (e := e) (x := s * T) he hγ.continuousOn
      (by simp) (by simp [div_self hT.ne']) (fun s _ t _ hst => ⟨(t - s) / T * c, by
        have := sub_nonneg.2 hst
        positivity, by
          simp only [AffineMap.lineMap_apply_module', h2]
          module⟩) hdir ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    refine ⟨y, hy.1, ?_, fun θ' hθ' => hfree θ' ⟨hθ'.1, hθ'.2.trans_le hy.2⟩⟩
    rw [hys, mul_div_cancel_right₀ _ hT.ne']

/-! ### The polygon of the knot -/

/-- The coordinates of an integer point. -/
def coord (p : ℤ × ℤ × ℤ) (l : Fin 3) : ℤ := ![p.1, p.2.1, p.2.2] l

/-- The coordinates of the vertices. -/
theorem vertices_knotPoint (i : Fin 86) (l : Fin 3) :
    vertices 1 knotPoint 0 i l = coord (knotPoint 0 i) l := by
  fin_cases l <;> simp [vertices, IntPolygon.vertices, coord]

/-- The darts leave along the polygon where the orientation says so. -/
theorem out_knotCode_iff (d : knotPD.Dart) : knotCode.2.out d = true ↔
    direction knotPoint knotUnder knotOver knotSign d = 1 := by
  obtain ⟨c, l⟩ := d
  revert c l
  change ∀ (c : Fin 17) (l : ZMod 4), knotOut c l = true ↔
    direction knotPoint knotUnder knotOver knotSign (c, l) = 1
  decide +kernel

/-- Twice the bounds of the coordinates on an edge, and near a vertex. -/
def box (i : Fin 86) (b : Bool) (l : Fin 3) : ℤ × ℤ :=
  if b then (2 * min (coord (knotPoint 0 i) l) (coord (knotPoint 0 (i + 1)) l),
    2 * max (coord (knotPoint 0 i) l) (coord (knotPoint 0 (i + 1)) l))
  else if coord (knotPoint 0 (i - 1)) l = coord (knotPoint 0 i) l ∧
      coord (knotPoint 0 (i + 1)) l = coord (knotPoint 0 i) l then
    (2 * coord (knotPoint 0 i) l, 2 * coord (knotPoint 0 i) l)
  else (2 * coord (knotPoint 0 i) l - 1, 2 * coord (knotPoint 0 i) l + 1)

variable {L : Link 𝓘(ℝ, E3) E3 1} {P : PlaneDiagram 1} {r ρ η Λ : ℝ}

/-- Every point of a close rounding is in a box. -/
theorem exists_mem_box (hL : IsRounding (vertices 1 knotPoint) L r)
    (hnear : IsNear (fun j => polygonLoop (vertices 1 knotPoint j)) ρ η L)
    (hρ : ρ * ((85 : ℕ) + 1) / (2 * Real.pi) ≤ 1 / 4)
    (hΛ : ∀ i, ‖vertices 1 knotPoint 0 (i + 1) - vertices 1 knotPoint 0 i‖ ≤ Λ)
    (hr : Λ * r + η ≤ 1 / 2) (θ : ℝ) :
    ∃ i b, ∀ l, ((box i b l).1 : ℝ) ≤ 2 * L 0 θ l ∧ 2 * L 0 θ l ≤ (box i b l).2 := by
  obtain ⟨i, ⟨τ, hτ, h⟩ | h⟩ := exists_edge_or_vertex draws_knotPD hL hnear 0 hρ hΛ hr θ
  · refine ⟨i, true, fun l => ?_⟩
    have e : L 0 θ l = (1 - τ) * coord (knotPoint 0 i) l + τ * coord (knotPoint 0 (i + 1)) l := by
      rw [h, AffineMap.lineMap_apply_module, ← vertices_knotPoint, ← vertices_knotPoint]
      rfl
    simp only [box, if_true]
    push_cast
    rw [e]
    generalize (coord (knotPoint 0 i) l : ℝ) = a
    generalize (coord (knotPoint 0 (i + 1)) l : ℝ) = c
    have h1 := mul_nonneg (sub_nonneg.2 hτ.2) (sub_nonneg.2 (min_le_left a c))
    have h2 := mul_nonneg hτ.1 (sub_nonneg.2 (min_le_right a c))
    have h3 := mul_nonneg (sub_nonneg.2 hτ.2) (sub_nonneg.2 (le_max_left a c))
    have h4 := mul_nonneg hτ.1 (sub_nonneg.2 (le_max_right a c))
    constructor <;> nlinarith
  · refine ⟨i, false, fun l => ?_⟩
    obtain ⟨h1, h2⟩ := h l
    simp only [vertices_knotPoint, Int.cast_inj] at h1 h2
    simp only [box, Bool.false_eq_true, if_false]
    split_ifs with hc
    · rw [h2 hc.1 hc.2]
      push_cast
      exact ⟨le_rfl, le_rfl⟩
    · push_cast
      obtain ⟨h3, h4⟩ := abs_le.1 h1
      constructor <;> linarith

/-- Twice the middle of an edge. -/
def midSum (i : Fin 86) (l : Fin 3) : ℤ :=
  coord (knotPoint 0 i) l + coord (knotPoint 0 (i + 1)) l

/-- The middles of the edges are on the rounding. -/
theorem two_mul_apply_mid (hL : IsRounding (vertices 1 knotPoint) L r) (i : Fin 86) (l : Fin 3) :
    2 * L 0 (polygonAngle 85 ((i : ℕ) + 1 / 2)) l = midSum i l := by
  have hr := hL.lt
  have hfr : Int.fract (((i : ℕ) : ℝ) + 1 / 2) = 1 / 2 := by
    rw [Int.fract_natCast_add, Int.fract_eq_self]
    norm_num
  have h1 := hL.apply_eq 0 (((i : ℕ) : ℝ) + 1 / 2) (by rw [hfr]; constructor <;> linarith)
  rw [polygonLoop_polygonAngle, polygonRun_eq, hfr, polygonEdgeAt_natCast_add i (by norm_num),
    AffineMap.lineMap_apply_module] at h1
  rw [midSum, Int.cast_add, ← vertices_knotPoint, ← vertices_knotPoint]
  refine (congrArg (fun x : E3 => 2 * x l) h1).trans ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The crossings are in the middles of the lower edges. -/
theorem mem_crossings_iff (hL : IsRounding (vertices 1 knotPoint) L r) (hP : P.IsProjectionOf L)
    (hm : knotPD.IsMarking knotCode.2 P (fun d => (passage knotUnder knotOver d).1)
      fun d => polygonAngle 85 (((passage knotUnder knotOver d).2 : ℕ) + 1 / 2)) {x : E2} :
    x ∈ P.crossings ↔ ∃ c : Fin 17, 2 * x 0 = midSum (knotUnder c).2 0 ∧
      2 * x 1 = midSum (knotUnder c).2 1 := by
  obtain ⟨-, -, -, -, hbij, -, -⟩ := hm
  have key : ∀ c : Fin 17, P 0 (polygonAngle 85 (((knotUnder c).2 : ℕ) + 1 / 2)) = x ↔
      2 * x 0 = midSum (knotUnder c).2 0 ∧ 2 * x 1 = midSum (knotUnder c).2 1 := fun c => by
    rw [hP.1, ← two_mul_apply_mid hL, ← two_mul_apply_mid hL]
    constructor
    · rintro rfl
      simp [vertProj]
    · rintro ⟨h0, h1⟩
      ext l
      fin_cases l
      · simpa [vertProj] using h0.symm
      · simpa [vertProj] using h1.symm
  rw [← hbij.image_eq, image_univ]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, (key c).1 hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, (key c).2 hc⟩

/-- Three successive edges have the direction `E`, and the middles of the outer two are successive
crossings. -/
structure IsSide (i : Fin 86) (E : Fin 3 → ℤ) : Prop where
  /-- The edges have the direction `E`. -/
  edge : ∀ j ∈ [i, i + 1, i + 2], ∃ c ∈ [(2 : ℤ), 10],
    ∀ l, coord (knotPoint 0 (j + 1)) l - coord (knotPoint 0 j) l = c * E l
  /-- The direction is not vertical. -/
  ne_zero : E 0 ≠ 0 ∨ E 1 ≠ 0
  /-- The first middle is a crossing. -/
  first : ∃ c, ∀ l ≠ 2, midSum i l = midSum (knotUnder c).2 l
  /-- The last middle is a crossing. -/
  last : ∃ c, ∀ l ≠ 2, midSum (i + 2) l = midSum (knotUnder c).2 l
  /-- No crossing is between them. -/
  free : ∀ c, ∃ l ≠ 2, (E l = 0 ∧ midSum (knotUnder c).2 l ≠ midSum i l) ∨
    E l ≠ 0 ∧ ((midSum (knotUnder c).2 l - midSum i l) * E l ≤ 0 ∨
      (midSum (i + 2) l - midSum (knotUnder c).2 l) * E l ≤ 0)

/-- The sides of the face of the two bands. -/
theorem isSide_right : IsSide 0 ![0, 1, 0] := by constructor <;> decide +kernel
theorem isSide_left : IsSide 40 ![0, -1, 0] := by constructor <;> decide +kernel
theorem isSide_bottom : IsSide 61 ![1, 0, 0] := by constructor <;> decide +kernel
theorem isSide_top : IsSide 19 ![-1, 0, 0] := by constructor <;> decide +kernel

/-- The rounding runs straight along three such edges. -/
theorem exists_smul_of_isSide (hnear : IsNear (fun j => polygonLoop (vertices 1 knotPoint j)) ρ η L)
    (hρ : ρ * ((85 : ℕ) + 1) / (2 * Real.pi) ≤ 1 / 4) (hP : P.IsProjectionOf L) {i : Fin 86}
    {E : Fin 3 → ℤ} (hE : IsSide i E) {s t : ℝ} (hs : (i : ℕ) + 1 / 2 ≤ s)
    (hst : s < t) (ht : t ≤ (i : ℕ) + 5 / 2) :
    ∃ c : ℝ, 0 < c ∧
      P 0 (polygonAngle 85 t) - P 0 (polygonAngle 85 s) = c • !₂[(E 0 : ℝ), (E 1 : ℝ)] := by
  have he : WithLp.toLp 2 (fun l => (E l : ℝ)) ≠ (0 : E3) := fun h => by
    have h0 : ∀ l, E l = 0 := fun l => Int.cast_eq_zero.1 (congrFun (congrArg WithLp.ofLp h) l)
    exact hE.ne_zero.elim (· (h0 0)) (· (h0 1))
  have hedge : ∀ j ∈ [i, i + 1, i + 2], ∃ c : ℝ, 0 < c ∧
      FarFloer.HaydenSundberg.edgeVector knotPoint ⟨0, j⟩ =
        c • (WithLp.toLp 2 fun l => (E l : ℝ) : E3) := fun j hj => by
    obtain ⟨c, hc, h⟩ := hE.edge j hj
    refine ⟨c, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> norm_num
    · ext l
      have := congrArg (Int.cast (R := ℝ)) (h l)
      push_cast at this
      rw [← vertices_knotPoint, ← vertices_knotPoint] at this
      exact this
  have hz : polygonEdgeAt 85 ((i : ℕ) : ℝ) = i := by
    have := polygonEdgeAt_natCast_add i (s := 0) (by norm_num)
    rwa [add_zero] at this
  obtain ⟨c, hc, h⟩ := exists_smul_of_straight hnear 0 hρ he (a := (i : ℕ) + 1) (b := (i : ℕ) + 2)
    (by omega) (fun z h1 h2 => by
      obtain rfl | rfl | rfl : z = (i : ℕ) ∨ z = (i : ℕ) + 1 ∨ z = (i : ℕ) + 1 + 1 := by omega
      · rw [Int.cast_natCast, hz]
        exact hedge _ (by simp)
      · rw [Int.cast_add, Int.cast_one, Int.cast_natCast, polygonEdgeAt_add_one, hz]
        exact hedge _ (by simp)
      · rw [Int.cast_add, Int.cast_add, Int.cast_one, Int.cast_natCast, polygonEdgeAt_add_one,
          polygonEdgeAt_add_one, hz, add_assoc]
        exact hedge _ (by simp))
    (s := s) (t := t) (by push_cast; linarith) hst (by push_cast; linarith)
  refine ⟨c, hc, ?_⟩
  rw [hP.1, hP.1, vertProj_sub]
  refine (congrArg vertProj h).trans ?_
  ext l
  fin_cases l <;> simp [vertProj]

/-- The angle of a sum of times. -/
theorem polygonAngle_add_time (n : ℕ) (s t : ℝ) :
    polygonAngle n (s + t) = polygonAngle n s + polygonAngle n t := by
  unfold polygonAngle
  ring

section Sides

variable (hL : IsRounding (vertices 1 knotPoint) L r)
  (hnear : IsNear (fun j => polygonLoop (vertices 1 knotPoint j)) ρ η L)
  (hρ : ρ * ((85 : ℕ) + 1) / (2 * Real.pi) ≤ 1 / 4) (hP : P.IsProjectionOf L)
  (hm : knotPD.IsMarking knotCode.2 P (fun d => (passage knotUnder knotOver d).1)
    fun d => polygonAngle 85 (((passage knotUnder knotOver d).2 : ℕ) + 1 / 2))
  {i : Fin 86} {E : Fin 3 → ℤ} (hE : IsSide i E) (hi : (i : ℕ) + 2 < 86)

include hi in
/-- The index of the last edge of a side. -/
theorem coe_add_two : ((i + 2 : Fin 86) : ℕ) = (i : ℕ) + 2 := by
  rw [Fin.val_add]
  exact Nat.mod_eq_of_lt hi

include hL hnear hρ hP hm hE hi

/-- There is no crossing inside a side. -/
theorem notMem_crossings_of_isSide {t : ℝ} (ht : t ∈ Ioo ((i : ℕ) + 1 / 2 : ℝ) ((i : ℕ) + 5 / 2)) :
    P 0 (polygonAngle 85 t) ∉ P.crossings := by
  intro h
  obtain ⟨c, hc0, hc1⟩ := (mem_crossings_iff hL hP hm).1 h
  obtain ⟨a, ha, h1⟩ := exists_smul_of_isSide hnear hρ hP hE le_rfl ht.1 ht.2.le
  obtain ⟨b, hb, h2⟩ := exists_smul_of_isSide hnear hρ hP hE ht.1.le ht.2 le_rfl
  have hmid : ∀ j : Fin 86, 2 * P 0 (polygonAngle 85 ((j : ℕ) + 1 / 2)) 0 = midSum j 0 ∧
      2 * P 0 (polygonAngle 85 ((j : ℕ) + 1 / 2)) 1 = midSum j 1 := fun j => by
    rw [hP.1, ← two_mul_apply_mid hL, ← two_mul_apply_mid hL]
    exact ⟨rfl, rfl⟩
  have hmid2 := hmid (i + 2)
  rw [coe_add_two hi] at hmid2
  push_cast at hmid2
  rw [show ((i : ℕ) : ℝ) + 2 + 1 / 2 = (i : ℕ) + 5 / 2 by ring] at hmid2
  have e1 := congrArg (fun x : E2 => x 0) h1
  have e2 := congrArg (fun x : E2 => x 1) h1
  have e3 := congrArg (fun x : E2 => x 0) h2
  have e4 := congrArg (fun x : E2 => x 1) h2
  simp only [PiLp.sub_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul] at e1 e2 e3 e4
  have key : ∀ l ≠ 2, (midSum (knotUnder c).2 l : ℝ) - midSum i l = 2 * a * E l ∧
      (midSum (i + 2) l : ℝ) - midSum (knotUnder c).2 l = 2 * b * E l := fun l hl => by
    obtain rfl | rfl : l = 0 ∨ l = 1 := by
      revert l
      decide
    · exact ⟨by linarith [(hmid i).1], by linarith [hmid2.1]⟩
    · exact ⟨by linarith [(hmid i).2], by linarith [hmid2.2]⟩
  obtain ⟨l, hl, ⟨h3, h4⟩ | ⟨h3, h4 | h4⟩⟩ := hE.free c
  · have := (key l hl).1
    rw [h3, Int.cast_zero, mul_zero, sub_eq_zero, Int.cast_inj] at this
    exact h4 this
  · have h5 : ((midSum (knotUnder c).2 l : ℝ) - midSum i l) * E l ≤ 0 := by exact_mod_cast h4
    rw [(key l hl).1, mul_assoc] at h5
    exact (mul_pos (mul_pos two_pos ha) (mul_self_pos.2 (Int.cast_ne_zero.2 h3))).not_ge h5
  · have h5 : ((midSum (i + 2) l : ℝ) - midSum (knotUnder c).2 l) * E l ≤ 0 := by exact_mod_cast h4
    rw [(key l hl).2, mul_assoc] at h5
    exact (mul_pos (mul_pos two_pos hb) (mul_self_pos.2 (Int.cast_ne_zero.2 h3))).not_ge h5

omit hnear hρ hE hi in
/-- A middle that is a crossing. -/
theorem mid_mem_crossings {j : Fin 86} (h : ∃ c, ∀ l ≠ 2, midSum j l = midSum (knotUnder c).2 l) :
    P 0 (polygonAngle 85 ((j : ℕ) + 1 / 2)) ∈ P.crossings := by
  obtain ⟨c, hc⟩ := h
  refine (mem_crossings_iff hL hP hm).2 ⟨c, ?_, ?_⟩
  · rw [← hc 0 (by decide), ← two_mul_apply_mid hL, hP.1]
    rfl
  · rw [← hc 1 (by decide), ← two_mul_apply_mid hL, hP.1]
    rfl

/-- The strands between the two crossings of a side: the one that leaves the first crossing
forwards, and the one that leaves the last crossing backwards. -/
theorem setOf_first_eq_side :
    {x | ∃ θ ≥ (0 : ℝ), x = P 0 (polygonAngle 85 ((i : ℕ) + 1 / 2) + θ) ∧
        ∀ θ' ∈ Ioo 0 θ, P 0 (polygonAngle 85 ((i : ℕ) + 1 / 2) + θ') ∉ P.crossings} =
      segment ℝ (P 0 (polygonAngle 85 ((i : ℕ) + 1 / 2)))
        (P 0 (polygonAngle 85 ((i + 2 : Fin 86) + 1 / 2))) ∧
    {x | ∃ θ ≥ (0 : ℝ), x = P 0 (polygonAngle 85 ((i + 2 : Fin 86) + 1 / 2) + -θ) ∧
        ∀ θ' ∈ Ioo 0 θ, P 0 (polygonAngle 85 ((i + 2 : Fin 86) + 1 / 2) + -θ') ∉ P.crossings} =
      segment ℝ (P 0 (polygonAngle 85 ((i + 2 : Fin 86) + 1 / 2)))
        (P 0 (polygonAngle 85 ((i : ℕ) + 1 / 2))) := by
  have hmono : ∀ {x y}, polygonAngle 85 x ≤ polygonAngle 85 y ↔ x ≤ y :=
    (polygonAngle_strictMono _).le_iff_le
  have hlt : ∀ {x y}, polygonAngle 85 x < polygonAngle 85 y ↔ x < y :=
    (polygonAngle_strictMono _).lt_iff_lt
  have h0 : polygonAngle 85 0 = 0 := by simp [polygonAngle]
  have hend : polygonAngle 85 ((i : ℕ) + 1 / 2) + polygonAngle 85 2 =
      polygonAngle 85 ((i + 2 : Fin 86) + 1 / 2) := by
    rw [← polygonAngle_add_time, coe_add_two hi]
    congr 1
    push_cast
    ring
  have he : !₂[(E 0 : ℝ), (E 1 : ℝ)] ≠ 0 := fun h => hE.ne_zero.elim
    (· (Int.cast_eq_zero.1 (congrFun (congrArg WithLp.ofLp h) 0)))
    (· (Int.cast_eq_zero.1 (congrFun (congrArg WithLp.ofLp h) 1)))
  have hT : 0 < polygonAngle 85 2 := h0 ▸ hlt.2 two_pos
  have hc : Continuous (P 0) := by
    have : P 0 = fun t => vertProjL (L 0 t) := funext (hP.1 0)
    rw [this]
    exact vertProjL.continuous.comp (L.contDiff 0).continuous
  -- the run, with the time counted from its beginning
  have hrun : ∀ s t, 0 ≤ s → s ≤ t → t ≤ polygonAngle 85 2 → ∃ c ≥ (0 : ℝ),
      P 0 (polygonAngle 85 ((i : ℕ) + 1 / 2) + t) - P 0 (polygonAngle 85 ((i : ℕ) + 1 / 2) + s) =
        c • !₂[(E 0 : ℝ), (E 1 : ℝ)] := fun s t hs hst ht => by
    rcases hst.eq_or_lt with rfl | hst
    · exact ⟨0, le_rfl, by rw [sub_self, zero_smul]⟩
    obtain ⟨s, rfl⟩ : ∃ x, polygonAngle 85 x = s := ⟨_, polygonAngle_mul_div 85 s⟩
    obtain ⟨t, rfl⟩ : ∃ x, polygonAngle 85 x = t := ⟨_, polygonAngle_mul_div 85 t⟩
    rw [← h0, hmono] at hs
    rw [hmono] at ht
    rw [hlt] at hst
    obtain ⟨c, hc, h⟩ := exists_smul_of_isSide hnear hρ hP hE (s := (i : ℕ) + 1 / 2 + s)
      (t := (i : ℕ) + 1 / 2 + t) (by linarith) (by linarith) (by linarith)
    exact ⟨c, hc.le, by rw [← polygonAngle_add_time, ← polygonAngle_add_time, h]⟩
  have hfree : ∀ t ∈ Ioo 0 (polygonAngle 85 2),
      P 0 (polygonAngle 85 ((i : ℕ) + 1 / 2) + t) ∉ P.crossings := fun t ht => by
    obtain ⟨t, rfl⟩ : ∃ x, polygonAngle 85 x = t := ⟨_, polygonAngle_mul_div 85 t⟩
    rw [← h0, mem_Ioo, hlt, hlt] at ht
    rw [← polygonAngle_add_time]
    exact notMem_crossings_of_isSide hL hnear hρ hP hm hE hi
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  constructor
  · have key := setOf_first_eq_segment (C := P.crossings) (T := polygonAngle 85 2)
      (γ := fun θ => P 0 (polygonAngle 85 ((i : ℕ) + 1 / 2) + θ)) hT he
      (hc.comp (continuous_const.add continuous_id))
      (by simpa only [hend] using mid_mem_crossings hL hP hm hE.last) hfree
      fun s hs t ht hst => hrun s t hs.1 hst ht.2
    simpa only [add_zero, hend] using key
  · have hback : ∀ t, polygonAngle 85 ((i + 2 : Fin 86) + 1 / 2) + -t =
        polygonAngle 85 ((i : ℕ) + 1 / 2) + (polygonAngle 85 2 - t) := fun t => by
      rw [← hend]
      ring
    have key := setOf_first_eq_segment (C := P.crossings) (T := polygonAngle 85 2)
      (γ := fun θ => P 0 (polygonAngle 85 ((i + 2 : Fin 86) + 1 / 2) + -θ)) hT (neg_ne_zero.2 he)
      (hc.comp (continuous_const.add continuous_neg))
      (by simpa only [hback, sub_self, add_zero] using mid_mem_crossings hL hP hm hE.first)
      (fun t ht => by
        simp only [hback]
        exact hfree _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      fun s hs t ht hst => by
        obtain ⟨c, hc, h⟩ := hrun (polygonAngle 85 2 - t) (polygonAngle 85 2 - s)
          (by linarith [ht.2]) (by linarith) (by linarith [hs.1])
        refine ⟨c, hc, ?_⟩
        simp only [hback]
        rw [smul_neg, ← h, neg_sub]
    simpa only [hback, sub_self, sub_zero, add_zero, hend] using key

variable (l : Fin knotPD.loops ≃ {i : Fin 1 // ∀ θ, P i θ ∉ P.crossings}) {d : knotPD.Dart}

/-- The strand of a dart that leaves the first crossing of a side along the knot. -/
theorem strand_eq_of_out (hd : passage knotUnder knotOver d = ⟨0, i⟩)
    (ho : knotCode.2.out d = true) :
    Frame.strand (X := knotCode) ⟨1, L, P, hP, _, _, hm, l⟩ d =
      segment ℝ (P 0 (polygonAngle 85 ((i : ℕ) + 1 / 2)))
        (P 0 (polygonAngle 85 ((i + 2 : Fin 86) + 1 / 2))) := by
  rw [← (setOf_first_eq_side hL hnear hρ hP hm hE hi).1]
  change {x | ∃ θ ≥ (0 : ℝ), x = P (passage knotUnder knotOver d).1
    (polygonAngle 85 (((passage knotUnder knotOver d).2 : ℕ) + 1 / 2) +
      if knotCode.2.out d = true then θ else -θ) ∧ ∀ θ' ∈ Ioo 0 θ,
        P (passage knotUnder knotOver d).1
          (polygonAngle 85 (((passage knotUnder knotOver d).2 : ℕ) + 1 / 2) +
            if knotCode.2.out d = true then θ' else -θ') ∉ P.crossings} = _
  rw [hd]
  simp only [ho, if_true]

/-- The strand of a dart that leaves the last crossing of a side against the knot. -/
theorem strand_eq_of_not_out (hd : passage knotUnder knotOver d = ⟨0, i + 2⟩)
    (ho : knotCode.2.out d = false) :
    Frame.strand (X := knotCode) ⟨1, L, P, hP, _, _, hm, l⟩ d =
      segment ℝ (P 0 (polygonAngle 85 ((i + 2 : Fin 86) + 1 / 2)))
        (P 0 (polygonAngle 85 ((i : ℕ) + 1 / 2))) := by
  rw [← (setOf_first_eq_side hL hnear hρ hP hm hE hi).2]
  change {x | ∃ θ ≥ (0 : ℝ), x = P (passage knotUnder knotOver d).1
    (polygonAngle 85 (((passage knotUnder knotOver d).2 : ℕ) + 1 / 2) +
      if knotCode.2.out d = true then θ else -θ) ∧ ∀ θ' ∈ Ioo 0 θ,
        P (passage knotUnder knotOver d).1
          (polygonAngle 85 (((passage knotUnder knotOver d).2 : ℕ) + 1 / 2) +
            if knotCode.2.out d = true then θ' else -θ') ∉ P.crossings} = _
  rw [hd]
  simp only [ho, Bool.false_eq_true, if_false]

end Sides

/-! ### The frame -/

/-- A segment along a coordinate. -/
theorem segment_eq_setOf {A B : E2} {i j : Fin 2} (hij : i ≠ j) (h : A i = B i) :
    segment ℝ A B = {x | x i = A i ∧ x j ∈ uIcc (A j) (B j)} := by
  have hl : ∀ l, l = i ∨ l = j := fun l => by omega
  ext x
  rw [← segment_eq_uIcc, segment_eq_image_lineMap, segment_eq_image_lineMap]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨?_, s, hs, ?_⟩
    · simp [AffineMap.lineMap_apply_module, h, ← add_mul]
    · simp [AffineMap.lineMap_apply_module]
  · rintro ⟨h1, s, hs, h2⟩
    refine ⟨s, hs, ?_⟩
    ext l
    rcases hl l with rfl | rfl
    · simp [AffineMap.lineMap_apply_module, h1, h, ← add_mul]
    · rw [← h2]
      simp [AffineMap.lineMap_apply_module]

/-- The boxes avoid the open square. -/
theorem box_notMem : ∀ i b, (box i b 0).2 ≤ 24 ∨ 48 ≤ (box i b 0).1 ∨ (box i b 1).2 ≤ 32 ∨
    56 ≤ (box i b 1).1 := by
  decide +kernel

/-- The boxes near the square are on the lines of its sides. -/
theorem box_near : ∀ i b, box i b 0 = (24, 24) ∨ box i b 0 = (48, 48) ∨ box i b 1 = (32, 32) ∨
    box i b 1 = (56, 56) ∨ (box i b 0).2 ≤ 22 ∨ 50 ≤ (box i b 0).1 ∨ (box i b 1).2 ≤ 30 ∨
    58 ≤ (box i b 1).1 := by
  decide +kernel

/-- The boxes over the upright sides are at height one. -/
theorem box_upright : ∀ i b, box i b 2 = (2, 2) ∨ (box i b 0).2 < 24 ∨ 48 < (box i b 0).1 ∨
    (24 < (box i b 0).1 ∧ (box i b 0).2 < 48) ∨ (box i b 1).2 ≤ 32 ∨ 56 ≤ (box i b 1).1 := by
  decide +kernel

/-- The boxes over the level sides are at height zero. -/
theorem box_level : ∀ i b, box i b 2 = (0, 0) ∨ (box i b 1).2 < 32 ∨ 56 < (box i b 1).1 ∨
    (32 < (box i b 1).1 ∧ (box i b 1).2 < 56) ∨ (box i b 0).2 ≤ 24 ∨ 48 ≤ (box i b 0).1 := by
  decide +kernel

/-- A close rounding of the polygon of `J` shows the square face. -/
theorem hasSquareFace_of_isRounding (hL : IsRounding (vertices 1 knotPoint) L r)
    (hnear : IsNear (fun j => polygonLoop (vertices 1 knotPoint j)) ρ η L)
    (hρ : ρ * ((85 : ℕ) + 1) / (2 * Real.pi) ≤ 1 / 4)
    (hΛ : ∀ i, ‖vertices 1 knotPoint 0 (i + 1) - vertices 1 knotPoint 0 i‖ ≤ Λ)
    (hr : Λ * r + η ≤ 1 / 2) (hP : P.IsProjectionOf L)
    (hm : knotPD.IsMarking knotCode.2 P (fun d => (passage knotUnder knotOver d).1)
      fun d => polygonAngle 85 (((passage knotUnder knotOver d).2 : ℕ) + 1 / 2))
    (l : Fin knotPD.loops ≃ {i : Fin 1 // ∀ θ, P i θ ∉ P.crossings}) :
    HasSquareFace ⟨1, L, P, hP, _, _, hm, l⟩ := by
  have hbox := exists_mem_box hL hnear hρ hΛ hr
  have hcoord : ∀ t, P 0 t 0 = L 0 t 0 ∧ P 0 t 1 = L 0 t 1 := fun t => by
    rw [hP.1]
    exact ⟨rfl, rfl⟩
  have hle : ∀ {a b : ℤ}, a ≤ b → (a : ℝ) ≤ b := fun h => Int.cast_le.2 h
  have hlt : ∀ {a b : ℤ}, a < b → (a : ℝ) < b := fun h => Int.cast_lt.2 h
  have hmid : ∀ (j : Fin 86) (a b : ℤ), midSum j 0 = 2 * a ∧ midSum j 1 = 2 * b →
      P 0 (polygonAngle 85 ((j : ℕ) + 1 / 2)) 0 = a ∧
        P 0 (polygonAngle 85 ((j : ℕ) + 1 / 2)) 1 = b := fun j a b h => by
    have h0 := two_mul_apply_mid hL j 0
    have h1 := two_mul_apply_mid hL j 1
    rw [h.1, ← (hcoord _).1] at h0
    rw [h.2, ← (hcoord _).2] at h1
    push_cast at h0 h1
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun i t => ?_, ?_, ?_, ?_, ?_, fun x hx hy => ?_, fun i t h0 h1 => ?_,
    fun i t h0 h1 => ?_, fun i t h0 h1 => ?_⟩
  · change P i t ∉ _
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rintro ⟨⟨h1, h2⟩, h3, h4⟩
    rw [(hcoord t).1] at h1 h2
    rw [(hcoord t).2] at h3 h4
    obtain ⟨i, b, h⟩ := hbox t
    obtain ⟨h5, h6⟩ := h 0
    obtain ⟨h7, h8⟩ := h 1
    rcases box_notMem i b with h | h | h | h <;> have := hle h <;> push_cast at this <;> linarith
  · obtain ⟨h0, h1⟩ := hmid 0 24 16 (by decide +kernel)
    obtain ⟨h2, h3⟩ := hmid (0 + 2) 24 28 (by decide +kernel)
    refine (strand_eq_of_out hL hnear hρ hP hm isSide_right (by decide) l (by decide +kernel)
      rfl).trans ?_
    rw [segment_eq_setOf zero_ne_one (h0.trans h2.symm), h0, h1, h3, uIcc_of_le (by norm_num)]
    norm_num
  · obtain ⟨h0, h1⟩ := hmid 40 12 28 (by decide +kernel)
    obtain ⟨h2, h3⟩ := hmid (40 + 2) 12 16 (by decide +kernel)
    refine (strand_eq_of_out hL hnear hρ hP hm isSide_left (by decide) l (by decide +kernel)
      rfl).trans ?_
    rw [segment_eq_setOf zero_ne_one (h0.trans h2.symm), h0, h1, h3, uIcc_of_ge (by norm_num)]
    norm_num
  · obtain ⟨h0, h1⟩ := hmid 61 12 16 (by decide +kernel)
    obtain ⟨h2, h3⟩ := hmid (61 + 2) 24 16 (by decide +kernel)
    refine (strand_eq_of_not_out hL hnear hρ hP hm isSide_bottom (by decide) l (by decide +kernel)
      rfl).trans ?_
    rw [segment_eq_setOf one_ne_zero (h3.trans h1.symm), h0, h2, h3, uIcc_of_ge (by norm_num)]
    norm_num
  · obtain ⟨h0, h1⟩ := hmid 19 24 28 (by decide +kernel)
    obtain ⟨h2, h3⟩ := hmid (19 + 2) 12 28 (by decide +kernel)
    refine (strand_eq_of_not_out hL hnear hρ hP hm isSide_top (by decide) l (by decide +kernel)
      rfl).trans ?_
    rw [segment_eq_setOf one_ne_zero (h3.trans h1.symm), h0, h2, h3, uIcc_of_le (by norm_num)]
    norm_num
  · refine (mem_crossings_iff hL hP hm).2 ?_
    have hc : ∀ c : Fin 17, ∀ a b : ℤ, midSum (knotUnder c).2 0 = 2 * a ∧
        midSum (knotUnder c).2 1 = 2 * b → x 0 = a → x 1 = b → ∃ c : Fin 17,
        2 * x 0 = midSum (knotUnder c).2 0 ∧ 2 * x 1 = midSum (knotUnder c).2 1 :=
      fun c a b h h0 h1 => ⟨c, by rw [h.1, h0]; push_cast; rfl, by rw [h.2, h1]; push_cast; rfl⟩
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hc 15 12 16 (by decide +kernel) (by exact_mod_cast hx) (by exact_mod_cast hy)
    · exact hc 11 12 28 (by decide +kernel) (by exact_mod_cast hx) (by exact_mod_cast hy)
    · exact hc 3 24 16 (by decide +kernel) (by exact_mod_cast hx) (by exact_mod_cast hy)
    · exact hc 7 24 28 (by decide +kernel) (by exact_mod_cast hx) (by exact_mod_cast hy)
  · change P i t 0 ∈ _ at h0
    change P i t 1 ∈ _ at h1
    change (P i t 0 = 12 ∨ P i t 0 = 24) ∨ P i t 1 = 16 ∨ P i t 1 = 28
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [(hcoord t).1] at h0 ⊢
    rw [(hcoord t).2] at h1 ⊢
    obtain ⟨i, b, h⟩ := hbox t
    obtain ⟨h5, h6⟩ := h 0
    obtain ⟨h7, h8⟩ := h 1
    rcases box_near i b with h | h | h | h | h | h | h | h
    · rw [h] at h5 h6
      exact .inl (.inl (by push_cast at h5 h6; linarith))
    · rw [h] at h5 h6
      exact .inl (.inr (by push_cast at h5 h6; linarith))
    · rw [h] at h7 h8
      exact .inr (.inl (by push_cast at h7 h8; linarith))
    · rw [h] at h7 h8
      exact .inr (.inr (by push_cast at h7 h8; linarith))
    all_goals
      have := hle h
      push_cast at this
      linarith [h0.1, h0.2, h1.1, h1.2]
  · change P i t 0 = 12 ∨ P i t 0 = 24 at h0
    change P i t 1 ∈ _ at h1
    change L i t 2 = 1
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [(hcoord t).1] at h0
    rw [(hcoord t).2] at h1
    obtain ⟨i, b, h⟩ := hbox t
    obtain ⟨h5, h6⟩ := h 0
    obtain ⟨h7, h8⟩ := h 1
    rcases box_upright i b with h' | h' | h' | h' | h' | h'
    · obtain ⟨h9, h10⟩ := h 2
      rw [h'] at h9 h10
      push_cast at h9 h10
      linarith
    · have := hlt h'
      push_cast at this
      rcases h0 with h0 | h0 <;> linarith
    · have := hlt h'
      push_cast at this
      rcases h0 with h0 | h0 <;> linarith
    · have h9 := hlt h'.1
      have h10 := hlt h'.2
      push_cast at h9 h10
      rcases h0 with h0 | h0 <;> linarith
    · have := hle h'
      push_cast at this
      linarith [h1.1]
    · have := hle h'
      push_cast at this
      linarith [h1.2]
  · change P i t 1 = 16 ∨ P i t 1 = 28 at h0
    change P i t 0 ∈ _ at h1
    change L i t 2 = 0
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [(hcoord t).2] at h0
    rw [(hcoord t).1] at h1
    obtain ⟨i, b, h⟩ := hbox t
    obtain ⟨h5, h6⟩ := h 0
    obtain ⟨h7, h8⟩ := h 1
    rcases box_level i b with h' | h' | h' | h' | h' | h'
    · obtain ⟨h9, h10⟩ := h 2
      rw [h'] at h9 h10
      push_cast at h9 h10
      linarith
    · have := hlt h'
      push_cast at this
      rcases h0 with h0 | h0 <;> linarith
    · have := hlt h'
      push_cast at this
      rcases h0 with h0 | h0 <;> linarith
    · have h9 := hlt h'.1
      have h10 := hlt h'.2
      push_cast at h9 h10
      rcases h0 with h0 | h0 <;> linarith
    · have := hle h'
      push_cast at this
      linarith [h1.1]
    · have := hle h'
      push_cast at this
      linarith [h1.2]

end FurtherProofs.HaydenSundberg

end

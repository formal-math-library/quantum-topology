/-
A run of polygons from the picture of `J` to the plumbing model.
-/
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.KnotPolygon
import Canon.Lemmas.FurtherProofs.HaydenSundberg.PackedPolygons
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.ModelPolygon
import Canon.Lemmas.FurtherProofs.HaydenSundberg.RunHomeomorph

/-!
# The knot `J` is the knot of the plumbing model

A checked run of polygons leads from the polygon that draws the diagram of `J` to the polygon of the
plumbing model.  Its triangles avoid the box over the square face that holds the two bands, so a
homeomorphism of space that fixes this box carries the one polygon to the other.

## Main results

* `FurtherProofs.HaydenSundberg.Plumbing.exists_homeomorph_knotPolygon`
-/

noncomputable section

open Set Knot.PolygonChain PolyLink
open FarFloer.HaydenSundberg (runSafe)
open FurtherProofs.DiscPair (knotVertices)

namespace FurtherProofs.HaydenSundberg.Plumbing

/-- The box over the square face of the two bands. -/
def bandBox : Set R3 := {x | x 0 ∈ Icc 12 24 ∧ x 1 ∈ Icc 16 28 ∧ x 2 ∈ Icc 0 1}

/-- The corners of the box, in the unit `1 / 8`. -/
def boxCorners : List Point := [(96, 128, 0), (96, 128, 8), (96, 224, 0), (96, 224, 8),
  (192, 128, 0), (192, 128, 8), (192, 224, 0), (192, 224, 8)]

/-- The functional `w` is smaller on the triangle than on the box, or larger. -/
def besideBox (A B C w : Point) : Bool :=
  (boxCorners.all fun q => ltB (dot w A) (dot w q) && ltB (dot w B) (dot w q) &&
    ltB (dot w C) (dot w q)) ||
  boxCorners.all fun q => ltB (dot w q) (dot w A) && ltB (dot w q) (dot w B) &&
    ltB (dot w q) (dot w C)

/-- One of the functionals of the separating axis test separates the triangle from the box. -/
def offBox (A B C : Point) : Bool :=
  [(1, 0, 0), (0, 1, 0), (0, 0, 1), vecProd (diff B A) (diff C A)].any (besideBox A B C) ||
    [diff B A, diff C A, diff C B].any fun v =>
      [(1, 0, 0), (0, 1, 0), (0, 0, 1)].any fun e => besideBox A B C (vecProd v e)

/-- A linear functional is smallest at a corner of the box. -/
private theorem exists_corner {y : R3} (hy : y ∈ bandBox) (u v t : ℝ) : ∃ q ∈ boxCorners,
    u * q.1 + v * q.2.1 + t * q.2.2 ≤ 8 * (u * y 0 + v * y 1 + t * y 2) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hy
  obtain ⟨a, ha, ha'⟩ : ∃ a : ℤ, (a = 96 ∨ a = 192) ∧ u * a ≤ 8 * (u * y 0) := by
    rcases le_total 0 u with h | h
    · exact ⟨96, .inl rfl, by push_cast; nlinarith⟩
    · exact ⟨192, .inr rfl, by push_cast; nlinarith⟩
  obtain ⟨b, hb, hb'⟩ : ∃ b : ℤ, (b = 128 ∨ b = 224) ∧ v * b ≤ 8 * (v * y 1) := by
    rcases le_total 0 v with h | h
    · exact ⟨128, .inl rfl, by push_cast; nlinarith⟩
    · exact ⟨224, .inr rfl, by push_cast; nlinarith⟩
  obtain ⟨c, hc, hc'⟩ : ∃ c : ℤ, (c = 0 ∨ c = 8) ∧ t * c ≤ 8 * (t * y 2) := by
    rcases le_total 0 t with h | h
    · exact ⟨0, .inl rfl, by push_cast; nlinarith⟩
    · exact ⟨8, .inr rfl, by push_cast; nlinarith⟩
  refine ⟨(a, b, c), ?_, by dsimp only; linarith⟩
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide

/-- A weighted mean of smaller numbers is smaller. -/
private theorem mean_lt {a b c x y z t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (habc : a + b + c = 1) (hx : x < t) (hy : y < t) (hz : z < t) : a * x + b * y + c * z < t := by
  refine lt_of_le_of_lt (b := a * max x (max y z) + b * max x (max y z) + c * max x (max y z)) ?_ ?_
  · gcongr
    exacts [le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)]
  · rw [← add_mul, ← add_mul, habc, one_mul]
    exact max_lt hx (max_lt hy hz)

/-- A triangle that passes the test does not meet the box. -/
theorem disjoint_bandBox {A B C : Point} (h : offBox A B C) :
    Disjoint (triangle (point (1 / 8) A) (point (1 / 8) B) (point (1 / 8) C)) bandBox := by
  obtain ⟨w, hw⟩ : ∃ w, besideBox A B C w = true := by
    simp only [offBox, Bool.or_eq_true, List.any_eq_true] at h
    obtain ⟨w, -, hw⟩ | ⟨v, -, e, -, hw⟩ := h
    exacts [⟨w, hw⟩, ⟨_, hw⟩]
  refine disjoint_left.2 ?_
  rintro y ⟨a, b, c, ha, hb, hc, habc, hy⟩ hyQ
  -- the value of the functional at the point
  have hval : 8 * ((w.1 : ℝ) * y 0 + w.2.1 * y 1 + w.2.2 * y 2) =
      a * (dot w A : ℤ) + b * (dot w B : ℤ) + c * (dot w C : ℤ) := by
    rw [hy]
    simp only [dot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, point_zero, point_one, point_two]
    push_cast
    ring
  simp only [besideBox, Bool.or_eq_true, List.all_eq_true, Bool.and_eq_true, ltB_eq_decide,
    decide_eq_true_eq] at hw
  have hcorner : ∀ q : Point, (w.1 : ℝ) * q.1 + w.2.1 * q.2.1 + w.2.2 * q.2.2 = (dot w q : ℤ) :=
    fun q => by
      simp only [dot]
      push_cast
      ring
  have hlt : ∀ {m n : ℤ}, m < n → (m : ℝ) < n := Int.cast_lt.2
  rcases hw with hw | hw
  · obtain ⟨q, hq, hle⟩ := exists_corner hyQ w.1 w.2.1 w.2.2
    obtain ⟨⟨h1, h2⟩, h3⟩ := hw q hq
    rw [hval, hcorner] at hle
    exact hle.not_gt (mean_lt ha hb hc habc (hlt h1) (hlt h2) (hlt h3))
  · obtain ⟨q, hq, hle⟩ := exists_corner hyQ (-w.1) (-w.2.1) (-w.2.2)
    obtain ⟨⟨h1, h2⟩, h3⟩ := hw q hq
    have h4 := mean_lt ha hb hc habc (neg_lt_neg (hlt h1)) (neg_lt_neg (hlt h2))
      (neg_lt_neg (hlt h3))
    linarith [hcorner q]

/-- The polygon of `J` in the unit `1 / 8`. -/
def fineVertices : List Point := knotVertices.map fun p => (8 * p.1, 8 * p.2.1, 8 * p.2.2)

/-- The steps from the polygon of `J` to that of the model. -/
def modelSteps : List Step :=
  [.delete 0 37, .delete 0 13, .delete 0 38, .delete 0 74, .delete 0 71, .delete 0 37,
    .delete 0 52, .delete 0 50, .delete 0 14, .delete 0 60, .delete 0 22, .delete 0 8,
    .delete 0 59, .delete 0 68, .delete 0 6, .delete 0 45, .delete 0 53, .delete 0 7,
    .delete 0 51, .delete 0 23, .delete 0 62, .delete 0 12, .delete 0 55, .delete 0 44,
    .delete 0 27, .delete 0 4, .delete 0 54, .delete 0 34, .delete 0 24, .delete 0 21,
    .delete 0 26, .delete 0 51, .delete 0 28, .delete 0 52, .delete 0 38, .delete 0 30,
    .delete 0 49, .delete 0 46, .delete 0 10, .delete 0 24, .delete 0 42, .delete 0 27,
    .delete 0 28, .delete 0 31, .delete 0 20, .delete 0 12, .delete 0 18, .delete 0 21,
    .delete 0 0, .delete 0 19, .delete 0 33, .delete 0 16, .insert 0 25 (24, -1, 25),
    .delete 0 1, .delete 0 0, .delete 0 0, .delete 0 14, .insert 0 2 (227, 272, 5), .delete 0 1,
    .delete 0 29, .delete 0 0, .delete 0 6, .insert 0 21 (302, 281, 14), .delete 0 1,
    .delete 0 26, .insert 0 2 (107, 115, -20), .delete 0 1, .delete 0 25,
    .insert 0 12 (271, 246, 6), .delete 0 1, .delete 0 0, .insert 0 0 (146, 236, 7),
    .insert 0 24 (140, 276, 58), .delete 0 1, .insert 0 8 (79, 213, -18), .delete 0 1,
    .insert 0 18 (93, 203, -32), .delete 0 1, .insert 0 12 (153, 130, -21), .delete 0 1,
    .insert 0 17 (250, 81, -3), .delete 0 1, .insert 0 13 (271, 192, 9), .delete 0 1,
    .insert 0 24 (193, 247, -18), .delete 0 1, .insert 0 13 (192, 272, -8), .delete 0 1,
    .insert 0 12 (268, 186, -6), .delete 0 1, .insert 0 5 (248, 209, -3), .delete 0 1,
    .insert 0 0 (84, 198, -51), .delete 0 1, .insert 0 4 (240, 113, -2), .delete 0 1,
    .insert 0 7 (156, 130, -25), .delete 0 1, .insert 0 11 (248, 198, -12), .delete 0 1,
    .insert 0 24 (132, 278, 50), .delete 0 1, .insert 0 20 (271, 185, -10), .delete 0 1,
    .insert 0 18 (276, 252, -5), .delete 0 1, .insert 0 0 (161, 132, -7), .delete 0 1,
    .insert 0 12 (86, 206, -34), .delete 0 1, .insert 0 18 (270, 180, -12), .delete 0 1,
    .insert 0 5 (254, 192, -11), .delete 0 1, .insert 0 24 (191, 307, 25), .delete 0 1,
    .insert 0 13 (279, 242, -7), .delete 0 1, .insert 0 5 (189, 247, -21), .delete 0 1,
    .insert 0 12 (243, 120, -4), .delete 0 1, .insert 0 6 (285, 224, -14), .delete 0 1,
    .insert 0 11 (248, 314, -10), .delete 0 1, .insert 0 0 (192, 80, -8), .delete 0 1,
    .insert 0 0 (94, 222, -6), .delete 0 1, .insert 0 6 (112, 190, -37), .delete 0 1,
    .insert 0 10 (193, 247, -18), .delete 0 1, .insert 0 7 (105, 224, -2), .delete 0 1,
    .insert 0 4 (240, 128, -7), .delete 0 1, .insert 0 1 (141, 190, -16), .delete 0 1,
    .insert 0 25 (128, 190, -9), .delete 0 1, .insert 0 18 (111, 223, -2), .delete 0 1,
    .insert 0 23 (252, 312, -13), .delete 0 1, .insert 0 1 (87, 247, 1), .delete 0 1,
    .insert 0 6 (131, 187, -3), .delete 0 1, .insert 0 16 (248, 314, -10), .delete 0 1,
    .delete 0 8, .insert 0 0 (28, 172, -39), .insert 0 12 (48, 224, -7), .delete 0 26,
    .insert 0 21 (152, 229, -8), .insert 0 0 (336, 128, -16), .delete 0 27,
    .insert 0 23 (48, 224, -9), .delete 0 27, .insert 0 25 (96, 80, -6),
    .insert 0 11 (192, 80, -6), .delete 0 28, .insert 0 12 (240, 224, -9),
    .insert 0 0 (96, 272, -10), .delete 0 29, .insert 0 23 (192, 272, -6),
    .insert 0 11 (96, 272, -6), .delete 0 30, .insert 0 23 (336, 224, 0),
    .insert 0 0 (240, 128, -9), .delete 0 31, .insert 0 23 (192, 80, -10),
    .insert 0 1 (96, 272, -8), .insert 0 2 (240, 224, -7), .delete 0 33,
    .insert 0 6 (192, 272, 8), .insert 0 9 (-48, 224, 0), .insert 0 13 (96, 80, -10),
    .insert 0 7 (48, 128, -9), .insert 0 35 (336, 128, 0), .insert 0 15 (192, 224, -16),
    .insert 0 20 (-48, 128, -16), .insert 0 27 (96, 272, -16), .insert 0 14 (96, 128, -16),
    .insert 0 21 (192, 272, -10), .insert 0 17 (96, 80, 8), .insert 0 28 (192, 272, -16),
    .insert 0 13 (96, 272, 8), .insert 0 19 (192, 128, -16), .insert 0 17 (336, 224, -16),
    .insert 0 23 (96, 80, -16), .insert 0 15 (192, 80, 8), .insert 0 23 (48, 128, -7),
    .insert 0 47 (-48, 224, -16), .insert 0 1 (96, 224, -16), .insert 0 21 (-48, 128, 0),
    .insert 0 21 (96, 80, -8), .insert 0 42 (192, 80, -16)]

/-- The polygon of `J` is embedded. -/
theorem isValid_fineVertices : IsValid [fineVertices] :=
  PackedPolygons.isValid_of_validB 1000 (by decide +kernel)

set_option maxRecDepth 100000 in
/-- The steps lead to the polygon of the model. -/
theorem modelSteps_eq : run modelSteps [fineVertices] = some [modelVertices.rotate 48] :=
  PackedPolygons.eq_some_of_runsB 1000 (by decide +kernel)

set_option maxRecDepth 100000 in
/-- The triangles of the run avoid the box. -/
theorem runSafe_modelSteps : runSafe offBox modelSteps [fineVertices] := by
  decide +kernel

private theorem isClosed_bandBox : IsClosed bandBox := by
  have h : ∀ i : Fin 3, Continuous fun x : R3 => x i := fun i => by fun_prop
  exact (isClosed_Icc.preimage (h 0)).inter
    ((isClosed_Icc.preimage (h 1)).inter (isClosed_Icc.preimage (h 2)))

/-- **The polygon of `J` and the polygon of the model**: a homeomorphism of space that fixes the box
of the two bands carries one to the other. -/
theorem exists_homeomorph_knotPolygon : ∃ H : R3 ≃ₜ R3,
    H '' (polyLink 1 1 [knotVertices]).carrier = (polyLink 1 (1 / 8) [modelVertices]).carrier ∧
      ∀ x ∈ bandBox, H x = x := by
  have h : polyLink 1 1 [knotVertices] = polyLink 1 (1 / 8) [fineVertices] := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    show knotVertices.map (point 1) = fineVertices.map (point (1 / 8))
    rw [fineVertices, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    ext k
    fin_cases k <;> simp [point]
  obtain ⟨H, hH, hHQ⟩ := exists_homeomorph_of_run (n := 1) (s := 1 / 8) (by norm_num)
    isClosed_bandBox (fun A B C => disjoint_bandBox) rfl
    (isValid_fineVertices.embedded (by norm_num) rfl) modelSteps_eq runSafe_modelSteps
  refine ⟨H, ?_, hHQ⟩
  rw [h, hH]
  refine carrier_eq_of_isRotated fun i => ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact ((List.IsRotated.forall modelVertices 48).symm.map (point (1 / 8))).symm

end FurtherProofs.HaydenSundberg.Plumbing

end

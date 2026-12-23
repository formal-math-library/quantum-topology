/-
The relations between the chord generators over the corners of a square.
-/
import Canon.Lemmas.LinkHomotopy.Relation.Planar
import Canon.Lemmas.Links.Proofs.LinkHomotopy.Counterclockwise
import Canon.Lemmas.Links.Proofs.LinkHomotopy.DisjointLoops
import Canon.Lemmas.Links.Proofs.LinkHomotopy.Winding

/-!
# The chord generators over the corners of a square

Over the corners of a square the last strand can run around the three others along a polygon that
does not meet the chords between these.  The polygon is the product of three triangles, one about
each corner.  So the product of the generators of the last strand commutes with the generators of
the others.

## Main results

* `gen_mul_gen_mul_gen_square`: the polygon represents the product of the generators.
* `commute_square`: this product commutes with the generators of the other strands.
-/

open Set Function Metric
open scoped unitInterval Real Topology
open DiscStringLink (openDisc centres)
open LinkHomotopy.Plane (straightArc_apply meridianCurve_mem)

noncomputable section

namespace Published.Links.LinkHomotopyRelations

open _root_.LinkHomotopy

/-- The angles of the corners of the square. -/
def squareAngle : Fin 4 → ℝ := ![-(π / 2), 0, π / 2, π]

/-- The angles increase within one turn. -/
theorem squareAngle_spec :
    StrictMono squareAngle ∧ ∀ i j, squareAngle i < squareAngle j + 2 * π := by
  have hπ := Real.pi_pos
  refine ⟨Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i j => ?_⟩
  · fin_cases i <;> simp [squareAngle, hπ]
  · fin_cases i <;> fin_cases j <;> simp [squareAngle] <;> linarith

/-- The corners of a square on the circle of radius one half. -/
def square : Fin 4 ↪ openDisc where
  toFun i := ⟨circleMap 0 (1 / 2) (squareAngle i), mem_ball_zero_iff.2 (by
    rw [norm_circleMap_zero]
    norm_num)⟩
  inj' i j e := squareAngle_spec.1.injective <|
    eq_of_circleMap_eq (c := 0) (R := 1 / 2) (by norm_num)
      (abs_lt.2 ⟨by linarith [squareAngle_spec.2 j i], by linarith [squareAngle_spec.2 i j]⟩)
      (congrArg Subtype.val e)

/-- The corners are in counterclockwise order. -/
theorem isCcw_square : IsCcw square :=
  ⟨squareAngle, squareAngle_spec.1, squareAngle_spec.2, fun _ => rfl⟩

/-- The coordinates of the corners. -/
theorem centres_square : centres square 0 = ⟨0, -1 / 2⟩ ∧ centres square 1 = ⟨1 / 2, 0⟩ ∧
    centres square 2 = ⟨0, 1 / 2⟩ ∧ centres square 3 = ⟨-1 / 2, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine (?_ : circleMap 0 (1 / 2) (squareAngle _) = _) <;>
    refine Complex.ext ?_ ?_ <;> simp [circleMap_zero_re, circleMap_zero_im, squareAngle] <;>
    norm_num

/-- A half plane, given by coefficients and a bound. -/
def halfPlane (α β r : ℝ) : Set ℂ := {z | α * z.re + β * z.im ≤ r}

/-- Half planes are convex. -/
theorem convex_halfPlane (α β r : ℝ) : Convex ℝ (halfPlane α β r) :=
  Relation.convex_halfPlane α β r

/-- Points off the boundary are inner points. -/
theorem halfPlane_mem_nhds {α β r : ℝ} {z : ℂ} (h : α * z.re + β * z.im < r) :
    halfPlane α β r ∈ 𝓝 z := by
  have ho : IsOpen {w : ℂ | α * w.re + β * w.im < r} := isOpen_lt (by fun_prop) continuous_const
  exact Filter.mem_of_superset (ho.mem_nhds h) fun w (hw : _ < r) =>
    (hw.le : α * w.re + β * w.im ≤ r)

/-- A part of the disc that holds no further corner. -/
theorem diff_subset_otherFree {K : Set ℂ} {k : Fin 4}
    (h : ∀ l, l ≠ 3 → l ≠ k → centres square l ∉ K) :
    (closedBall 0 1 ∩ K) \ {centres square k} ⊆ otherFree square 3 := by
  rintro z ⟨⟨hz, hzK⟩, hzk⟩
  refine ⟨hz, ?_⟩
  rintro ⟨l, hl, rfl⟩
  exact h l hl (fun e => hzk (e ▸ rfl)) hzK

/-- The vertices of the path of the last strand around the others. -/
def vertex (x y : ℝ) : ℂ := ⟨3 / 5 * x, 3 / 5 * y⟩

/-- The vertices lie in the disc. -/
theorem vertex_mem {x y : ℝ} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) :
    vertex x y ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
    Complex.normSq_apply, vertex]
  nlinarith

/-- A triangle of the last strand about one corner. -/
theorem gen_square {k : Fin 4} (hk : k ≠ 3) {x y x' y' : ℝ} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (hx' : x' ^ 2 = 1) (hy' : y' ^ 2 = 1) {K : Set ℂ} (hK : Convex ℝ K)
    (hc : K ∈ 𝓝 (centres square k)) (h : ∀ l, l ≠ 3 → l ≠ k → centres square l ∉ K)
    (hb : centres square 3 ∈ K) (hu : vertex x y ∈ K) (hv : vertex x' y' ∈ K)
    (h0 : IsLeft (centres square k) (centres square 3) (vertex x y))
    (h1 : IsLeft (centres square k) (vertex x y) (vertex x' y'))
    (h2 : IsLeft (centres square k) (vertex x' y') (centres square 3)) :
    ∃ h, gen square 3 k = loopConfigClass 3
      (poly (centres square 3) [vertex x y, vertex x' y'] (centres square 3)) h :=
  gen_eq_triangle isCcw_square.onCircle hk.symm ((convex_closedBall 0 1).inter hK)
    (diff_subset_otherFree h)
    (Filter.inter_mem (closedBall_mem_nhds_of_mem (centres_mem_ball square k)) hc)
    ⟨ball_subset_closedBall (centres_mem_ball square 3), hb⟩ ⟨vertex_mem hx hy, hu⟩
    ⟨vertex_mem hx' hy', hv⟩ h0 h1 h2

/-- **The last strand runs around the others, one after the other.** -/
theorem gen_mul_gen_mul_gen_square : ∃ h, gen square 3 0 * gen square 3 1 * gen square 3 2 =
    loopConfigClass 3 (poly (centres square 3)
      [vertex (-1) (-1), vertex 1 (-1), vertex 1 1, vertex (-1) 1] (centres square 3)) h := by
  obtain ⟨e0, e1, e2, e3⟩ := centres_square
  have c0 : ∀ l : Fin 4, l ≠ 3 → l ≠ 0 → l = 1 ∨ l = 2 := by decide
  have c1 : ∀ l : Fin 4, l ≠ 3 → l ≠ 1 → l = 0 ∨ l = 2 := by decide
  have c2 : ∀ l : Fin 4, l ≠ 3 → l ≠ 2 → l = 0 ∨ l = 1 := by decide
  obtain ⟨h0, g0⟩ := gen_square (k := 0) (x := -1) (y := -1) (x' := 1) (y' := -1) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (convex_halfPlane 6 11 (-3))
    (halfPlane_mem_nhds (by rw [e0]; norm_num))
    (fun l a b => by rcases c0 l a b with rfl | rfl <;> simp only [e1, e2] <;> norm_num [halfPlane])
    (by rw [e3]; norm_num [halfPlane]) (by norm_num [halfPlane, vertex])
    (by norm_num [halfPlane, vertex]) (by rw [e0, e3]; norm_num [IsLeft, vertex])
    (by rw [e0]; norm_num [IsLeft, vertex]) (by rw [e0, e3]; norm_num [IsLeft, vertex])
  obtain ⟨h1, g1⟩ := gen_square (k := 1) (x := 1) (y := -1) (x' := 1) (y' := 1) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((convex_halfPlane (-6) (-11) 3).inter (convex_halfPlane (-6) 11 3))
    (Filter.inter_mem (halfPlane_mem_nhds (by rw [e1]; norm_num))
      (halfPlane_mem_nhds (by rw [e1]; norm_num)))
    (fun l a b => by rcases c1 l a b with rfl | rfl <;> simp only [e0, e2] <;> norm_num [halfPlane])
    (by rw [e3]; norm_num [halfPlane]) (by norm_num [halfPlane, vertex])
    (by norm_num [halfPlane, vertex]) (by rw [e1, e3]; norm_num [IsLeft, vertex])
    (by rw [e1]; norm_num [IsLeft, vertex]) (by rw [e1, e3]; norm_num [IsLeft, vertex])
  obtain ⟨h2, g2⟩ := gen_square (k := 2) (x := 1) (y := 1) (x' := -1) (y' := 1) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (convex_halfPlane 6 (-11) (-3))
    (halfPlane_mem_nhds (by rw [e2]; norm_num))
    (fun l a b => by rcases c2 l a b with rfl | rfl <;> simp only [e0, e1] <;> norm_num [halfPlane])
    (by rw [e3]; norm_num [halfPlane]) (by norm_num [halfPlane, vertex])
    (by norm_num [halfPlane, vertex]) (by rw [e2, e3]; norm_num [IsLeft, vertex])
    (by rw [e2]; norm_num [IsLeft, vertex]) (by rw [e2, e3]; norm_num [IsLeft, vertex])
  have s1 := poly_split h1 h2
  have s0 := poly_split h0 s1.mem_left
  have s2 := s0.trans ((Path.HomotopicIn.refl h0).hcomp s1)
  refine ⟨s2.mem_left, ?_⟩
  rw [loopConfigClass_congr s2, loopConfigClass_trans h0 (Path.trans_mem h1 h2),
    loopConfigClass_trans h1 h2, g0, g1, g2, mul_assoc]

/-- The open box that the last strand encloses. -/
def box : Set ℂ := Ioo (-1 / 2) (3 / 5) ×ℂ Ioo (-3 / 5) (3 / 5)

/-- The box is convex. -/
theorem convex_box : Convex ℝ box :=
  ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)

/-- A segment in a half plane off the box. -/
theorem segment_subset_compl_box {α β r : ℝ} {x y : ℂ}
    (h : ∀ z ∈ box, r < α * z.re + β * z.im) (hx : x ∈ halfPlane α β r) (hy : y ∈ halfPlane α β r) :
    segment ℝ x y ⊆ boxᶜ := fun z hz hzb =>
  (h z hzb).not_ge ((convex_halfPlane α β r).segment_subset hx hy hz)

/-- The other corners lie in the box. -/
theorem box_mem_nhds {i : Fin 4} (hi : i ≠ 3) : box ∈ 𝓝 (centres square i) := by
  refine (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds ?_
  obtain ⟨e0, e1, e2, -⟩ := centres_square
  have c : ∀ l : Fin 4, l ≠ 3 → l = 0 ∨ l = 1 ∨ l = 2 := by decide
  rcases c i hi with rfl | rfl | rfl <;> simp only [e0, e1, e2] <;>
    norm_num [Complex.mem_reProdIm]

/-- **The path of the last strand around the others can be taken off every generator of these.** -/
theorem commute_square {i j : Fin 4} (hij : i ≠ j) (hi : i ≠ 3) (hj : j ≠ 3) :
    Commute (gen square 3 0 * gen square 3 1 * gen square 3 2) (gen square i j) := by
  obtain ⟨h, e⟩ := gen_mul_gen_mul_gen_square
  obtain ⟨τ, hτ, hτK⟩ := exists_isLassoAt_mem square hij (box_mem_nhds hj)
  rw [e, gen_eq isCcw_square.onCircle hτ]
  refine commute_loopConfigClass hi.symm h _ fun s t hst => ?_
  have h1 : lassoPath square i j τ t ∈ box := by
    refine meridianCurve_mem (fun r _ => ?_) (sphere_subset_closedBall.trans hτK) t.2
    rw [straightArc_apply]
    exact convex_box.add_smul_sub_mem (mem_of_mem_nhds (box_mem_nhds hi))
      (mem_of_mem_nhds (box_mem_nhds hj)) r.2
  have hz : ∀ z ∈ box, -1 / 2 < z.re ∧ z.re < 3 / 5 ∧ -3 / 5 < z.im ∧ z.im < 3 / 5 :=
    fun z hz => ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2⟩
  have e3 := centres_square.2.2.2
  have hP : Edges (fun x y => segment ℝ x y ⊆ boxᶜ) (centres square 3)
      [vertex (-1) (-1), vertex 1 (-1), vertex 1 1, vertex (-1) 1] (centres square 3) := by
    refine ⟨segment_subset_compl_box (α := 1) (β := 0) (r := -1 / 2) ?_ ?_ ?_,
      segment_subset_compl_box (α := 0) (β := 1) (r := -3 / 5) ?_ ?_ ?_,
      segment_subset_compl_box (α := -1) (β := 0) (r := -3 / 5) ?_ ?_ ?_,
      segment_subset_compl_box (α := 0) (β := -1) (r := -3 / 5) ?_ ?_ ?_,
      segment_subset_compl_box (α := 1) (β := 0) (r := -1 / 2) ?_ ?_ ?_⟩
    all_goals first
      | exact fun z h => by linarith [(hz z h).1, (hz z h).2.1, (hz z h).2.2.1, (hz z h).2.2.2]
      | (rw [e3]; norm_num [halfPlane])
      | norm_num [halfPlane, vertex]
  exact poly_mem hP s (hst ▸ h1)

end Published.Links.LinkHomotopyRelations

end

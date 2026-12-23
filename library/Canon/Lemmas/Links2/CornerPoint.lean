/-
The points of a tetrahedron, by their heights over its corners.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Interiors
import Canon.Lemmas.Topology.TetrahedralGluing.SpineEnd

/-!
# A tetrahedron as a product

A tetrahedron is swept out from its four vertices: the triangle that cuts off a vertex moves away
from it and grows, until it meets the triangles at the other vertices.  So every point of the
tetrahedron has a height over a point of a corner.  The point at the height `s` over the point `y`
of the corner `a` has a largest coordinate at `a`, which exceeds the next one by `1 - s`.  So the
height can be read off from the point, and below the height one the corner and its point too.

## Main definitions

* `Published2.CornerProduct.cornerPoint`: the point at a height over a point of a corner.

## Main results

* `Published2.CornerProduct.exists_cornerPoint_eq`: every point lies over a point of a corner.
* `Published2.CornerProduct.cornerPoint_one_eq_iff`: the points at the height one over two corners
  that coincide.
-/

noncomputable section

namespace Published2.CornerProduct

open Set TetrahedralGluing

/-- The face opposite a vertex. Its points stand for the directions at the vertex, and so for the
points of the corner, which is the triangle that a plane near the vertex cuts off. -/
abbrev Face (a : Fin 4) : Type := {y : stdSimplex ℝ (Fin 4) // y a = 0}

/-- The point of the tetrahedron at the height `s` over the point `y` of the corner at the vertex
`a`. On the segment from `a` to `y` the height increases linearly, from `0` at the vertex to `1` at
the last point where the coordinate `a` is the largest of the four. -/
def cornerPoint (a : Fin 4) (y : Face a) (s : unitInterval) : stdSimplex ℝ (Fin 4) :=
  ⟨AffineMap.lineMap (Pi.single a 1) (y.1 : Fin 4 → ℝ) (s / (1 + ⨆ i, y.1 i)),
    have h : 0 ≤ ⨆ i, y.1 i := Real.iSup_nonneg y.1.2.1
    (convex_stdSimplex ℝ (Fin 4)).lineMap_mem (single_mem_stdSimplex ℝ a) y.1.2
      ⟨div_nonneg s.2.1 (by linarith), div_le_one_of_le₀ (by linarith [s.2.2]) (by linarith)⟩⟩

/-- The coordinates of the point. -/
theorem exists_coord {a : Fin 4} (y : Face a) (s : unitInterval) :
    ∃ r : ℝ, ∃ b, b ≠ a ∧ 0 < y.1 b ∧ (∀ c, y.1 c ≤ y.1 b) ∧ r = s / (1 + ⨆ i, y.1 i) ∧
      r * (1 + y.1 b) = s ∧ 0 ≤ r ∧ cornerPoint a y s a = 1 - r ∧
      ∀ c, c ≠ a → cornerPoint a y s c = r * y.1 c := by
  obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := fun i => y.1 i)
  have hmax (c : Fin 4) : y.1 c ≤ y.1 b := by
    rw [hb]
    exact le_ciSup (Set.finite_range fun i => y.1 i).bddAbove c
  have hpos : 0 < y.1 b := by
    by_contra h
    have h1 := stdSimplex.sum_eq_one y.1
    linarith [Finset.sum_nonpos fun c (_ : c ∈ Finset.univ) => (hmax c).trans (not_lt.1 h)]
  refine ⟨_, b, fun h => hpos.ne' (h ▸ y.2), hpos, hmax, rfl, ?_, ?_, ?_, fun c hc => ?_⟩
  · rw [← hb]
    exact div_mul_cancel₀ _ (by linarith)
  · rw [← hb]
    exact div_nonneg s.2.1 (by linarith)
  · change AffineMap.lineMap (Pi.single a (1 : ℝ)) (y.1 : Fin 4 → ℝ) _ a = _
    rw [AffineMap.lineMap_apply_module]
    simp [y.2]
  · change AffineMap.lineMap (Pi.single a (1 : ℝ)) (y.1 : Fin 4 → ℝ) _ c = _
    rw [AffineMap.lineMap_apply_module]
    simp [hc]

variable {a b : Fin 4} {y : Face a} {z : Face b} {s s' : unitInterval}

/-- The largest coordinate exceeds the next one by one less the height. -/
theorem coordGap_cornerPoint (y : Face a) (s : unitInterval) :
    coordGap (cornerPoint a y s) = 1 - s := by
  obtain ⟨r, b, hb, -, hmax, -, hr, hr0, ha, hc⟩ := exists_coord y s
  have hle (c : Fin 4) : r * y.1 c ≤ r * y.1 b := mul_le_mul_of_nonneg_left (hmax c) hr0
  refine le_antisymm (coordGap_le_iff.2 fun d => ?_) (le_coordGap_iff.2 ⟨a, fun c hca => ?_⟩)
  · obtain rfl | hd := eq_or_ne d a
    · exact ⟨b, hb, by rw [ha, hc b hb]; linarith⟩
    · exact ⟨a, hd.symm, by rw [ha, hc d hd]; linarith [hle d, s.2.2]⟩
  · rw [ha, hc c hca]
    linarith [hle c]

/-- The coordinate at the corner is the largest one. -/
theorem cornerPoint_le (y : Face a) (s : unitInterval) (c : Fin 4) :
    cornerPoint a y s c ≤ cornerPoint a y s a := by
  obtain ⟨r, b, hb, -, hmax, -, hr, hr0, ha, hc⟩ := exists_coord y s
  obtain rfl | hca := eq_or_ne c a
  · exact le_rfl
  · rw [ha, hc c hca]
    linarith [mul_le_mul_of_nonneg_left (hmax c) hr0, s.2.2]

/-- The point determines the height. -/
theorem height_eq (h : cornerPoint a y s = cornerPoint b z s') : s = s' := by
  have h' := coordGap_cornerPoint y s
  rw [h, coordGap_cornerPoint] at h'
  exact Subtype.ext (by linarith)

/-- The points of height zero are the vertices. -/
theorem cornerPoint_zero (y : Face a) :
    cornerPoint a y 0 = ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩ :=
  Subtype.ext (by simp [cornerPoint])

/-- Below the height one the point determines the corner. -/
theorem corner_eq (hs : s ≠ 1) (h : cornerPoint a y s = cornerPoint b z s) : a = b := by
  obtain ⟨d, hd, -⟩ := exists_coordGap (cornerPoint a y s)
  have hlt : 0 < 1 - (s : ℝ) := sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 hs)
  rw [coordGap_cornerPoint] at hd
  have h1 : a = d := by
    by_contra hne
    linarith [hd a hne, cornerPoint_le y s d]
  have h2 : b = d := by
    by_contra hne
    have := hd b hne
    rw [h] at this
    linarith [cornerPoint_le z s d]
  exact h1.trans h2.symm

/-- Off the vertices the point determines the direction. -/
theorem direction_eq {z : Face a} (hs : s ≠ 0) (h : cornerPoint a y s = cornerPoint a z s) :
    y = z := by
  obtain ⟨r, b, -, -, -, -, hr, -, ha, hc⟩ := exists_coord y s
  obtain ⟨r', b', -, -, -, -, -, -, ha', hc'⟩ := exists_coord z s
  have hrr : r = r' := by
    rw [h, ha'] at ha
    linarith
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hs (Subtype.ext (by rw [← hr, zero_mul]; rfl))
  refine Subtype.ext (Subtype.ext (funext fun c => ?_))
  change y.1 c = z.1 c
  obtain rfl | hca := eq_or_ne c a
  · rw [y.2, z.2]
  · refine mul_left_cancel₀ hr0 ?_
    rw [← hc c hca, h, hc' c hca, hrr]

/-- The point does not depend on the names of the vertices. -/
theorem cornerPoint_perm (σ : Equiv.Perm (Fin 4)) {z : Face (σ a)} (h : ∀ c, z.1 (σ c) = y.1 c)
    (s : unitInterval) (c : Fin 4) : cornerPoint (σ a) z s (σ c) = cornerPoint a y s c := by
  have hsup : ⨆ i, z.1 i = ⨆ i, y.1 i := by
    rw [← σ.iSup_comp]
    exact iSup_congr h
  obtain ⟨r, -, -, -, -, hr, -, -, ha, hy⟩ := exists_coord y s
  obtain ⟨r', -, -, -, -, hr', -, -, ha', hz⟩ := exists_coord z s
  obtain rfl : r' = r := by rw [hr', hr, hsup]
  obtain rfl | hca := eq_or_ne c a
  · exact ha'.trans ha.symm
  · exact (hz _ (σ.injective.ne hca)).trans ((congrArg _ (h c)).trans (hy c hca).symm)

/-- The point depends continuously on the direction and the height. -/
theorem continuous_cornerPoint (a : Fin 4) :
    Continuous fun p : Face a × unitInterval => cornerPoint a p.1 p.2 := by
  have hy (i : Fin 4) : Continuous fun p : Face a × unitInterval => p.1.1 i :=
    (continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp
      continuous_fst))
  have hsup : Continuous fun p : Face a × unitInterval => ⨆ i, p.1.1 i := by
    simp only [← Finset.sup'_univ_eq_ciSup]
    exact Continuous.finset_sup'_apply _ fun i _ => hy i
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hr : Continuous fun p : Face a × unitInterval => (p.2 : ℝ) / (1 + ⨆ i, p.1.1 i) :=
    (continuous_subtype_val.comp continuous_snd).div (continuous_const.add hsup) fun p =>
      (add_pos_of_pos_of_nonneg one_pos (Real.iSup_nonneg p.1.1.2.1)).ne'
  exact ((continuous_const.sub hr).mul continuous_const).add (hr.mul (hy i))

/-- Every point of a tetrahedron lies at some height over a point of a corner. -/
theorem exists_cornerPoint_eq (x : stdSimplex ℝ (Fin 4)) : ∃ a y s, cornerPoint a y s = x := by
  obtain ⟨a, -, hmax, -⟩ := exists_coordGap x
  have hsum : x a + ∑ c ∈ Finset.univ.erase a, x c = 1 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ a)).trans (stdSimplex.sum_eq_one x)
  by_cases hx : x a = 1
  · obtain ⟨b, hb⟩ := exists_ne a
    refine ⟨a, ⟨⟨Pi.single b 1, single_mem_stdSimplex ℝ b⟩, Pi.single_eq_of_ne hb.symm 1⟩, 0, ?_⟩
    rw [cornerPoint_zero]
    refine Subtype.ext (funext fun c => ?_)
    change (Pi.single a 1 : Fin 4 → ℝ) c = x c
    obtain rfl | hca := eq_or_ne c a
    · rw [Pi.single_eq_same, hx]
    · rw [Pi.single_eq_of_ne hca, eq_comm]
      rw [hx, add_eq_left] at hsum
      exact (Finset.sum_eq_zero_iff_of_nonneg fun d _ => stdSimplex.zero_le x d).1 hsum c
        (Finset.mem_erase.2 ⟨hca, Finset.mem_univ c⟩)
  · have hr : 0 < 1 - x a := sub_pos.2 ((stdSimplex.le_one x a).lt_of_ne hx)
    let w : Fin 4 → ℝ := fun c => if c = a then 0 else x c / (1 - x a)
    have hw (c : Fin 4) (hc : c ≠ a) : w c = x c / (1 - x a) := if_neg hc
    have hwa : w a = 0 := if_pos rfl
    have hmem : w ∈ stdSimplex ℝ (Fin 4) := by
      refine ⟨fun c => ?_, ?_⟩
      · obtain rfl | hc := eq_or_ne c a
        · exact hwa.ge
        · rw [hw c hc]
          exact div_nonneg (stdSimplex.zero_le x c) hr.le
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hwa, zero_add,
          Finset.sum_congr rfl fun c hc => hw c (Finset.ne_of_mem_erase hc), ← Finset.sum_div,
          div_eq_one_iff_eq hr.ne']
        linarith
    let y : Face a := ⟨⟨w, hmem⟩, hwa⟩
    obtain ⟨-, b, hb, -, hmaxw, -⟩ := exists_coord y 0
    have hsup : ⨆ i, y.1 i = x b / (1 - x a) :=
      le_antisymm (ciSup_le fun c => (hmaxw c).trans (hw b hb).le)
        ((hw b hb).ge.trans (le_ciSup (Set.finite_range fun i => y.1 i).bddAbove b))
    have hs : (1 - x a) * (1 + x b / (1 - x a)) = 1 - x a + x b := by field_simp
    have hxb := stdSimplex.zero_le x b
    refine ⟨a, y, ⟨1 - x a + x b, by linarith, by linarith [hmax b]⟩, ?_⟩
    obtain ⟨r, -, -, -, -, hr', -, -, ha, hc⟩ :=
      exists_coord y ⟨1 - x a + x b, by linarith, by linarith [hmax b]⟩
    have hrr : r = 1 - x a := by
      rw [hr', hsup, div_eq_iff (by positivity)]
      exact hs.symm
    refine Subtype.ext (funext fun c => ?_)
    obtain rfl | hca := eq_or_ne c a
    · exact ha.trans (by rw [hrr, sub_sub_cancel]; rfl)
    · refine (hc c hca).trans ?_
      change r * w c = x c
      rw [hrr, hw c hca, mul_div_cancel₀ _ hr.ne']

/-- Points over different corners, of height one, at which the segments from the two vertices meet:
the directions differ by the exchange of the two vertices. -/
theorem cornerPoint_one_eq_iff (hab : a ≠ b) : cornerPoint a y 1 = cornerPoint b z 1 ↔
    (∀ c, y.1 c ≤ y.1 b) ∧ ∀ c, z.1 c = y.1 (Equiv.swap a b c) := by
  obtain ⟨r, i, -, -, hmax, hry, hr, hr0, ha, hy⟩ := exists_coord y 1
  obtain ⟨r', -, -, -, -, hrz, -, -, hb, hz⟩ := exists_coord z 1
  rw [Set.Icc.coe_one] at hr
  have hrpos : 0 < r := hr0.lt_of_ne (by
    rintro rfl
    rw [zero_mul] at hr
    exact zero_ne_one hr)
  constructor
  · intro h
    have hxab : 1 - r = r * y.1 b := by
      rw [← hy b hab.symm, ← ha]
      exact le_antisymm (h ▸ cornerPoint_le z 1 a) (cornerPoint_le y 1 b)
    have hyb (c : Fin 4) : y.1 c ≤ y.1 b := by
      refine (hmax c).trans (le_of_mul_le_mul_left ?_ hrpos)
      linarith
    rw [← h, hy b hab.symm, ← hxab] at hb
    have hrr : r = r' := by linarith
    refine ⟨hyb, fun c => mul_left_cancel₀ hrpos.ne' ?_⟩
    obtain rfl | hcb := eq_or_ne c b
    · rw [Equiv.swap_apply_right, z.2, y.2]
    · rw [hrr, ← hz c hcb, ← h]
      obtain rfl | hca := eq_or_ne c a
      · rw [Equiv.swap_apply_left, ha, hxab, hrr]
      · rw [Equiv.swap_apply_of_ne_of_ne hca hcb, hy c hca, hrr]
  · rintro ⟨hyb, h⟩
    have hsup : ⨆ i, z.1 i = ⨆ i, y.1 i := by
      rw [← (Equiv.swap a b).iSup_comp (g := fun i => y.1 i)]
      exact iSup_congr h
    have hrr : r = r' := by rw [hry, hrz, hsup]
    have hyi : y.1 i = y.1 b := le_antisymm (hyb i) (hmax b)
    refine Subtype.ext (funext fun c => ?_)
    change cornerPoint a y 1 c = cornerPoint b z 1 c
    obtain rfl | hca := eq_or_ne c a
    · rw [ha, hz c hab, h, Equiv.swap_apply_left, ← hrr, ← hyi]
      linarith
    · obtain rfl | hcb := eq_or_ne c b
      · rw [hb, hy c hca, ← hrr, ← hyi]
        linarith
      · rw [hy c hca, hz c hcb, h, Equiv.swap_apply_of_ne_of_ne hca hcb, hrr]

/-- A face pairing carries the points over a side of a corner to the points at the same heights over
a side of another corner. -/
theorem glued_cornerPoint {τ : Type*} {g : TetrahedralGluing τ} {t t' : τ} {j : Fin 4} (hja : j ≠ a)
    (hj : y.1 j = 0) (ht : (g.partner (t, j)).1 = t') (hb : g.vertexMap (t, j) a = b)
    (hz : ∀ i, z.1 (g.vertexMap (t, j) i) = y.1 i) (s : unitInterval) :
    g.Glued ⟨t, cornerPoint a y s⟩ ⟨t', cornerPoint b z s⟩ := by
  subst hb
  obtain ⟨r, -, -, -, -, -, -, -, -, hy⟩ := exists_coord y s
  exact ⟨j, (hy j hja).trans (by rw [hj, mul_zero]), ht, cornerPoint_perm _ hz s⟩

end Published2.CornerProduct

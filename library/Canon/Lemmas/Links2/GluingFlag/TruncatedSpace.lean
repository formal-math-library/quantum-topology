/-
The barycentric subdivision of a gluing of truncated tetrahedra has the same space.
-/
import Canon.Lemmas.Links2.GluingFlag.SubdivisionSpace

/-!
# The space of the barycentric subdivision of a gluing with ideal vertices

The small tetrahedra at an ideal vertex are truncated where they have the barycentric coordinate
`2 / 3` at this vertex, and this triangle lies in front of the truncation triangle of the large
tetrahedron.  Moving the points on the segments that end at the vertex carries one to the other.

## Main results

* `Published2.GluingFlag.truncatedHomeo`: the homeomorphism from the space of the barycentric
  subdivision of a gluing with ideal vertices to the space of the gluing.
* `Published2.GluingFlag.image_largePiece`: it carries the truncation triangles onto the truncation
  triangles.
-/

noncomputable section

namespace Published2.GluingFlag

open Equiv Topology

/-! ### Moving the points on the segments at a vertex -/

/-- The point with first coordinate `r` on the line through `x` and the first vertex. -/
def slide (r : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![r, x 1 * ((1 - r) / (1 - x 0)), x 2 * ((1 - r) / (1 - x 0)), x 3 * ((1 - r) / (1 - x 0))]

/-- A number that depends only on the line through `x` and the first vertex. -/
def tilt (x : Fin 4 → ℝ) : ℝ := (x 1 / 2 + 2 * x 2 / 3 + 3 * x 3 / 4) / (1 - x 0)

/-- The factor by which the first coordinate is changed. -/
def factor (x : Fin 4 → ℝ) : ℝ := (3 * tilt x - 1) / (2 * tilt x)

theorem tilt_mem {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (h : x 0 < 1) :
    1 / 2 ≤ tilt x ∧ tilt x ≤ 3 / 4 := by
  have hs := hx.2
  rw [Fin.sum_univ_four] at hs
  have h0 : 0 < 1 - x 0 := sub_pos.2 h
  have h1 := hx.1 1
  have h2 := hx.1 2
  have h3 := hx.1 3
  rw [tilt, le_div_iff₀ h0, div_le_iff₀ h0]
  constructor <;> linarith

theorem factor_pos {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (h : x 0 < 1) :
    0 < factor x ∧ factor x < 1 := by
  have ht := tilt_mem hx h
  have h0 : 0 < 2 * tilt x := by linarith
  rw [factor, lt_div_iff₀ h0, div_lt_iff₀ h0]
  constructor <;> linarith

theorem slide_mem {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (h : x 0 < 1) {r : ℝ}
    (h0 : 0 ≤ r) (h1 : r ≤ 1) : slide r x ∈ stdSimplex ℝ (Fin 4) := by
  have hs := hx.2
  rw [Fin.sum_univ_four] at hs
  have hc : 0 ≤ (1 - r) / (1 - x 0) := div_nonneg (by linarith) (by linarith)
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact h0
    · exact mul_nonneg (hx.1 1) hc
    · exact mul_nonneg (hx.1 2) hc
    · exact mul_nonneg (hx.1 3) hc
  · have hne : 1 - x 0 ≠ 0 := by linarith
    have hsum : x 1 + x 2 + x 3 = 1 - x 0 := by linarith
    simp only [Fin.sum_univ_four, slide, Matrix.cons_val]
    calc r + x 1 * ((1 - r) / (1 - x 0)) + x 2 * ((1 - r) / (1 - x 0)) +
          x 3 * ((1 - r) / (1 - x 0)) = r + (x 1 + x 2 + x 3) * ((1 - r) / (1 - x 0)) := by ring
      _ = 1 := by rw [hsum, mul_div_cancel₀ _ hne]; ring

theorem slide_self {x : Fin 4 → ℝ} (h : x 0 < 1) : slide (x 0) x = x := by
  have hne : 1 - x 0 ≠ 0 := by linarith
  funext i
  fin_cases i <;> simp [slide, div_self hne]

theorem slide_slide {x : Fin 4 → ℝ} {r s : ℝ} (hs : s < 1) : slide r (slide s x) = slide r x := by
  have hne : 1 - s ≠ 0 := by linarith
  funext i
  fin_cases i <;> simp [slide, mul_assoc, div_mul_div_cancel₀' hne]

theorem tilt_slide {x : Fin 4 → ℝ} (h : x 0 < 1) {r : ℝ} (hr : r < 1) :
    tilt (slide r x) = tilt x := by
  have h0 : 1 - x 0 ≠ 0 := by linarith
  have h1 : 1 - r ≠ 0 := by linarith
  simp only [tilt, slide, Matrix.cons_val]
  field_simp

theorem factor_slide {x : Fin 4 → ℝ} (h : x 0 < 1) {r : ℝ} (hr : r < 1) :
    factor (slide r x) = factor x := by
  rw [factor, tilt_slide h hr, factor]

theorem sortedPoint_slide {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (h : x 0 < 1) (r : ℝ) :
    sortedPoint (slide r x) 0 = 1 - tilt x + r * tilt x := by
  have hs := hx.2
  rw [Fin.sum_univ_four] at hs
  have h0 : 1 - x 0 ≠ 0 := by linarith
  have hsum : x 1 / 2 + x 2 / 3 + x 3 / 4 =
      (1 - x 0) - (x 1 / 2 + 2 * x 2 / 3 + 3 * x 3 / 4) := by linarith
  simp only [sortedPoint, slide, tilt, Matrix.cons_val]
  calc r + x 1 * ((1 - r) / (1 - x 0)) / 2 + x 2 * ((1 - r) / (1 - x 0)) / 3 +
        x 3 * ((1 - r) / (1 - x 0)) / 4
      = r + (x 1 / 2 + x 2 / 3 + x 3 / 4) * ((1 - r) / (1 - x 0)) := by ring
    _ = _ := by rw [hsum]; field_simp; ring

/-- The map of the truncated small tetrahedron to the part of it that remains when the large
tetrahedron is truncated. -/
def push (x : Fin 4 → ℝ) : Fin 4 → ℝ := slide (x 0 * factor x) x

/-- The points of the small tetrahedron that remain. -/
theorem push_mem {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (h : x 0 < 1) :
    push x ∈ stdSimplex ℝ (Fin 4) ∧ push x 0 < 1 := by
  have hf := factor_pos hx h
  have h1 : x 0 * factor x < 1 := by nlinarith [hx.1 0]
  exact ⟨slide_mem hx h (mul_nonneg (hx.1 0) hf.1.le) h1.le, h1⟩

theorem two_thirds_sub_push {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (h : x 0 < 1) :
    2 / 3 - sortedPoint (push x) 0 = (3 * tilt x - 1) / 2 * (2 / 3 - x 0) := by
  have ht := tilt_mem hx h
  have h0 : tilt x ≠ 0 := by linarith
  rw [push, sortedPoint_slide hx h, factor]
  field_simp
  ring

/-- The truncation triangles correspond. -/
theorem sortedPoint_push_le {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (h : x 0 < 1) :
    sortedPoint (push x) 0 ≤ 2 / 3 ↔ x 0 ≤ 2 / 3 := by
  have h1 := two_thirds_sub_push hx h
  have ht := tilt_mem hx h
  have h2 : 0 < (3 * tilt x - 1) / 2 := by linarith
  rw [← sub_nonneg, h1, mul_nonneg_iff_of_pos_left h2, sub_nonneg]

theorem sortedPoint_push_eq {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (h : x 0 < 1) :
    sortedPoint (push x) 0 = 2 / 3 ↔ x 0 = 2 / 3 := by
  have h1 := two_thirds_sub_push hx h
  have ht := tilt_mem hx h
  have h2 : (3 * tilt x - 1) / 2 ≠ 0 := by linarith
  rw [eq_comm, ← sub_eq_zero, h1, mul_eq_zero_iff_left h2, sub_eq_zero, eq_comm]

/-- The inverse map. -/
theorem slide_push {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (h : x 0 < 1) :
    slide (push x 0 / factor (push x)) (push x) = x := by
  have h1 : x 0 * factor x < 1 := (push_mem hx h).2
  have h2 : factor (push x) = factor x := factor_slide h h1
  rw [h2, push, slide_slide h1]
  change slide (x 0 * factor x / factor x) x = x
  rw [mul_div_cancel_right₀ _ (factor_pos hx h).1.ne', slide_self h]

theorem exists_push {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4)) (h : sortedPoint y 0 ≤ 2 / 3) :
    ∃ x ∈ stdSimplex ℝ (Fin 4), x 0 ≤ 2 / 3 ∧ push x = y := by
  have hy0 : y 0 < 1 := by
    have h1 := hy.1 1
    have h2 := hy.1 2
    have h3 := hy.1 3
    simp only [sortedPoint, Matrix.cons_val] at h
    linarith
  have hf := factor_pos hy hy0
  have ht := tilt_mem hy hy0
  have h1 : y 0 / factor y ≤ 2 / 3 := by
    rw [← slide_self hy0, sortedPoint_slide hy hy0] at h
    have h0 : 0 < 2 * tilt y := by linarith
    rw [div_le_iff₀ hf.1, factor, mul_div_assoc', le_div_iff₀ h0]
    linarith
  have h2 : y 0 / factor y < 1 := by linarith
  refine ⟨slide (y 0 / factor y) y, slide_mem hy hy0 (div_nonneg (hy.1 0) hf.1.le) h2.le, h1, ?_⟩
  rw [push, factor_slide hy0 h2, slide_slide h2]
  change slide (y 0 / factor y * factor y) y = y
  rw [div_mul_cancel₀ _ hf.1.ne', slide_self hy0]

theorem push_injOn : {x ∈ stdSimplex ℝ (Fin 4) | x 0 < 1}.InjOn push := fun x hx y hy h => by
  rw [← slide_push hx.1 hx.2, h, slide_push hy.1 hy.2]

/-- The map keeps the triangles of the small tetrahedron. -/
theorem push_apply_eq_zero {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (h : x 0 < 1)
    (i : Fin 4) : push x i = 0 ↔ x i = 0 := by
  have hf := factor_pos hx h
  have h1 : x 0 * factor x < 1 := (push_mem hx h).2
  have h2 : (1 - x 0 * factor x) / (1 - x 0) ≠ 0 := div_ne_zero (by linarith) (by linarith)
  fin_cases i
  · exact mul_eq_zero_iff_right hf.1.ne'
  · exact mul_eq_zero_iff_right h2
  · exact mul_eq_zero_iff_right h2
  · exact mul_eq_zero_iff_right h2

/-- The map fixes the triangle opposite the vertex. -/
theorem push_of_eq_zero {x : Fin 4 → ℝ} (h : x 0 = 0) : push x = x := by
  rw [push, h, zero_mul]
  conv_rhs => rw [← slide_self (x := x) (by rw [h]; exact one_pos), h]

theorem continuousOn_push : ContinuousOn push {x ∈ stdSimplex ℝ (Fin 4) | x 0 < 1} := by
  have h0 : ∀ x ∈ {x ∈ stdSimplex ℝ (Fin 4) | x 0 < 1}, 1 - x 0 ≠ 0 := fun x hx => by
    have := hx.2
    linarith
  have ht : ContinuousOn tilt {x ∈ stdSimplex ℝ (Fin 4) | x 0 < 1} :=
    ContinuousOn.div (by fun_prop) (by fun_prop) h0
  have hf : ContinuousOn factor {x ∈ stdSimplex ℝ (Fin 4) | x 0 < 1} :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => by
      have := tilt_mem hx.1 hx.2
      linarith
  have hc : ContinuousOn (fun x : Fin 4 → ℝ => (1 - x 0 * factor x) / (1 - x 0))
      {x ∈ stdSimplex ℝ (Fin 4) | x 0 < 1} :=
    ContinuousOn.div (by fun_prop) (by fun_prop) h0
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact ((continuous_apply (0 : Fin 4)).continuousOn).mul hf
  · exact ((continuous_apply (1 : Fin 4)).continuousOn).mul hc
  · exact ((continuous_apply (2 : Fin 4)).continuousOn).mul hc
  · exact ((continuous_apply (3 : Fin 4)).continuousOn).mul hc

/-! ### Identifications of the points of truncated tetrahedra -/

/-- Let a relation be carried into a symmetric one by an injective map, and let all the points
related to a point of the image be images of related points.  Then the classes correspond. -/
theorem quot_mk_eq_iff_of_injective {α β : Type*} {r : α → α → Prop} {r' : β → β → Prop} {φ : α → β}
    (hφ : Function.Injective φ) (h : ∀ a a', r a a' → r' (φ a) (φ a'))
    (hs : ∀ b b', r' b b' → r' b' b)
    (hr : ∀ a b, r' (φ a) b → ∃ a', r a a' ∧ φ a' = b) {a a' : α} :
    Quot.mk r a = Quot.mk r a' ↔ Quot.mk r' (φ a) = Quot.mk r' (φ a') := by
  refine ⟨fun e => congrArg (Quot.map φ h) e, fun e => ?_⟩
  have hsub : ∀ b b', r' b b' → {c | ∃ a, φ a = b ∧ Quot.mk r a = c} ⊆
      {c | ∃ a, φ a = b' ∧ Quot.mk r a = c} := by
    rintro _ b' hb c ⟨a, rfl, rfl⟩
    obtain ⟨a', ha, rfl⟩ := hr a b' hb
    exact ⟨a', rfl, (Quot.sound ha).symm⟩
  have := congrArg (Quot.lift (fun b => {c | ∃ a, φ a = b ∧ Quot.mk r a = c})
    fun b b' hb => (hsub b b' hb).antisymm (hsub b' b (hs b b' hb))) e
  obtain ⟨a'', h1, h2⟩ := this.subset ⟨a, rfl, rfl⟩
  rw [← h2, hφ h1]

variable {G : TruncatedTetrahedralGluing}

/-- A point of a truncated tetrahedron as a point of the tetrahedron. -/
def pieceInclusion (p : G.Pieces) : Σ _ : G.ι, stdSimplex ℝ (Fin 4) := ⟨p.1, p.2.1, p.2.2.1⟩

/-- The identifications of the truncated tetrahedra are those of the tetrahedra. -/
theorem piece_mk_eq_iff {p q : G.Pieces} : Quot.mk G.rel p = Quot.mk G.rel q ↔
    (Quot.mk _ (pieceInclusion p) : G.toTetrahedralGluing.space) =
      Quot.mk _ (pieceInclusion q) := by
  refine quot_mk_eq_iff_of_injective (r := G.rel) (r' := G.toTetrahedralGluing.Glued)
    (φ := pieceInclusion) (fun p q h => ?_) (fun p q h => h) (fun _ _ => glued_symm) ?_
  · obtain ⟨t, x, hx⟩ := p
    obtain ⟨t', y, hy⟩ := q
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    obtain rfl : x = y := congrArg Subtype.val (eq_of_heq h)
    rfl
  · rintro ⟨t, x, hx⟩ ⟨t', y, hy⟩ ⟨a, ha, rfl, h⟩
    refine ⟨⟨_, y, hy, fun k hk => ?_⟩, ⟨a, ha, rfl, h⟩, rfl⟩
    obtain ⟨k, rfl⟩ := (G.toTetrahedralGluing.vertexMap (t, a)).surjective k
    refine (h k).trans_le ?_
    by_cases hka : k = a
    · subst hka
      exact ha.trans_le (by norm_num)
    · exact hx.2 k ((G.truncated_glue (t, a) k hka).2 hk)

/-! ### The small truncated tetrahedra in the large ones -/

open Classical in
/-- The point of a small tetrahedron to which a point of the truncated small tetrahedron is moved.
-/
def pushValue (G : TruncatedTetrahedralGluing) (F : Flag G.ι) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  if G.truncated F.1 (F.2 0) then push x else x

theorem lt_one_of_mem {F : Flag G.ι} {x : Fin 4 → ℝ}
    (hx : x ∈ truncatedTetrahedron ((truncatedSubdivision G).truncated F))
    (h : G.truncated F.1 (F.2 0)) : x 0 < 1 :=
  (hx.2 0 ⟨rfl, h⟩).trans_lt (by norm_num)

theorem pushValue_mem {F : Flag G.ι} {x : Fin 4 → ℝ}
    (hx : x ∈ truncatedTetrahedron ((truncatedSubdivision G).truncated F)) :
    pushValue G F x ∈ stdSimplex ℝ (Fin 4) := by
  rw [pushValue]
  split_ifs with h
  · exact (push_mem hx.1 (lt_one_of_mem hx h)).1
  · exact hx.1

theorem pushValue_eq_zero {F : Flag G.ι} {x : Fin 4 → ℝ}
    (hx : x ∈ truncatedTetrahedron ((truncatedSubdivision G).truncated F)) (i : Fin 4) :
    pushValue G F x i = 0 ↔ x i = 0 := by
  rw [pushValue]
  split_ifs with h
  · exact push_apply_eq_zero hx.1 (lt_one_of_mem hx h) i
  · exact Iff.rfl

/-- Neighbouring small tetrahedra at the same ideal vertex are truncated in the same way. -/
theorem truncated_adjacent {F : Flag G.ι} {j : Fin 4} (hj : j ≠ 0) :
    G.truncated (adjacent G.toTetrahedralGluing j F).1 ((adjacent G.toTetrahedralGluing j F).2 0) ↔
      G.truncated F.1 (F.2 0) := by
  have h := (truncatedSubdivision G).truncated_glue (F, j) 0 hj.symm
  exact ⟨fun h' => (h.2 ⟨rfl, h'⟩).2, fun h' => (h.1 ⟨rfl, h'⟩).2⟩

/-- Points of a common triangle of two small tetrahedra are moved in the same way. -/
theorem pushValue_adjacent {F : Flag G.ι} {j : Fin 4} {x : Fin 4 → ℝ} (h : x j = 0) :
    pushValue G (adjacent G.toTetrahedralGluing j F) x = pushValue G F x := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp only [pushValue, push_of_eq_zero h, ite_self]
  · unfold pushValue
    congr 1
    exact propext (truncated_adjacent hj)

/-- The point to which a point of a truncated small tetrahedron is moved. -/
def pushPoint (p : (truncatedSubdivision G).Pieces) : Σ _ : Flag G.ι, stdSimplex ℝ (Fin 4) :=
  ⟨p.1, pushValue G p.1 p.2, pushValue_mem p.2.2⟩

theorem pushPoint_injective : Function.Injective (pushPoint (G := G)) := by
  rintro ⟨F, x, hx⟩ ⟨F', y, hy⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj h
  have h : pushValue G F x = pushValue G F y := congrArg Subtype.val (eq_of_heq h)
  unfold pushValue at h
  refine congrArg (Sigma.mk F) (Subtype.ext ?_)
  split_ifs at h with ht
  · exact push_injOn ⟨hx.1, lt_one_of_mem hx ht⟩ ⟨hy.1, lt_one_of_mem hy ht⟩ h
  · exact h

/-- The identifications of the truncated small tetrahedra are those of the small tetrahedra. -/
theorem pushPoint_mk_eq_iff {p q : (truncatedSubdivision G).Pieces} :
    Quot.mk (truncatedSubdivision G).rel p = Quot.mk (truncatedSubdivision G).rel q ↔
      (Quot.mk _ (pushPoint p) : (barycentricSubdivision G.toTetrahedralGluing).space) =
        Quot.mk _ (pushPoint q) := by
  refine quot_mk_eq_iff_of_injective (r := (truncatedSubdivision G).rel)
    (r' := (barycentricSubdivision G.toTetrahedralGluing).Glued) pushPoint_injective ?_
    (fun _ _ => glued_symm) ?_
  · rintro ⟨F, x, hx⟩ ⟨F', y, hy⟩ ⟨j, hj, h1, h⟩
    obtain rfl : adjacent G.toTetrahedralGluing j F = F' := h1
    obtain rfl : y = x := funext h
    exact ⟨j, (pushValue_eq_zero hx j).2 hj, rfl, congrFun (pushValue_adjacent hj)⟩
  · rintro ⟨F, x, hx⟩ ⟨F', y, hy⟩ ⟨j, hj, h1, h⟩
    obtain rfl : adjacent G.toTetrahedralGluing j F = F' := h1
    have hj : x j = 0 := (pushValue_eq_zero hx j).1 hj
    refine ⟨⟨adjacent G.toTetrahedralGluing j F, x, hx.1, ?_⟩, ⟨j, hj, rfl, fun _ => rfl⟩, ?_⟩
    · rintro k ⟨rfl, hk⟩
      rcases eq_or_ne j 0 with rfl | hj0
      · exact hj.trans_le (by norm_num)
      · exact hx.2 0 ⟨rfl, (truncated_adjacent hj0).1 hk⟩
    · exact congrArg (Sigma.mk _) (Subtype.ext ((pushValue_adjacent hj).trans (funext h).symm))

theorem sortedPoint_lt {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) {i : Fin 4} (hi : i ≠ 0) :
    sortedPoint x i < 2 / 3 := by
  have hs := hx.2
  rw [Fin.sum_univ_four] at hs
  have h0 := hx.1 0
  have h1 := hx.1 1
  have h2 := hx.1 2
  have h3 := hx.1 3
  fin_cases i
  · exact absurd rfl hi
  all_goals simp only [sortedPoint, Fin.reduceFinMk, Matrix.cons_val]; linarith

/-- The point of a truncated large tetrahedron that a point of a truncated small tetrahedron
becomes. -/
def largePiece (p : (truncatedSubdivision G).Pieces) : G.Pieces :=
  ⟨p.1.1, (pointOf p.1.2 (pushPoint p).2).1, (pointOf p.1.2 (pushPoint p).2).2, fun k hk => by
    obtain ⟨i, rfl⟩ := p.1.2.surjective k
    rw [pointOf_apply]
    rcases eq_or_ne i 0 with rfl | hi
    · rw [show (pushPoint p).2.1 = push p.2 from if_pos hk]
      exact (sortedPoint_push_le p.2.2.1 (lt_one_of_mem p.2.2 hk)).2 (p.2.2.2 0 ⟨rfl, hk⟩)
    · exact (sortedPoint_lt (pushPoint p).2.2 hi).le⟩

theorem largePiece_mk_eq_iff {p q : (truncatedSubdivision G).Pieces} :
    Quot.mk G.rel (largePiece p) = Quot.mk G.rel (largePiece q) ↔
      Quot.mk (truncatedSubdivision G).rel p = Quot.mk (truncatedSubdivision G).rel q :=
  piece_mk_eq_iff.trans <| ((subdivisionHomeo G.toTetrahedralGluing).injective.eq_iff
    (a := Quot.mk _ (pushPoint p)) (b := Quot.mk _ (pushPoint q))).trans pushPoint_mk_eq_iff.symm

theorem largePiece_surjective : Function.Surjective (largePiece (G := G)) := by
  rintro ⟨t, y, hy⟩
  obtain ⟨σ, x, hx⟩ := exists_pointOf ⟨y, hy.1⟩
  have hxy : ∀ i, sortedPoint x.1 i = y (σ i) := fun i => by rw [← pointOf_apply σ x i, hx]
  obtain ⟨x', hx', h⟩ : ∃ x', ∃ hx' : x' ∈ truncatedTetrahedron
      ((truncatedSubdivision G).truncated (t, σ)), pushValue G (t, σ) x' = x.1 := by
    by_cases ht : G.truncated t (σ 0)
    · obtain ⟨x', hx', h0, h⟩ := exists_push x.2 ((hxy 0).trans_le (hy.2 _ ht))
      exact ⟨x', ⟨hx', by rintro k ⟨rfl, -⟩; exact h0⟩, (if_pos ht).trans h⟩
    · exact ⟨x.1, ⟨x.2, fun k hk => absurd hk.2 ht⟩, if_neg ht⟩
  refine ⟨⟨(t, σ), x', hx'⟩, congrArg (Sigma.mk t) (Subtype.ext ?_)⟩
  have h' : (pushPoint (G := G) ⟨(t, σ), x', hx'⟩).2 = x := Subtype.ext h
  change (pointOf σ (pushPoint (G := G) ⟨(t, σ), x', hx'⟩).2).1 = y
  rw [h', hx]

theorem continuous_largePiece : Continuous (largePiece (G := G)) := by
  refine continuous_sigma fun F => ?_
  let f : truncatedTetrahedron ((truncatedSubdivision G).truncated F) →
    truncatedTetrahedron (G.truncated F.1) := fun x => (largePiece ⟨F, x⟩).2
  suffices Continuous f from
    continuous_sigmaMk (σ := fun t => truncatedTetrahedron (G.truncated t)).comp this
  have h : Continuous fun x : truncatedTetrahedron ((truncatedSubdivision G).truncated F) =>
      (⟨pushValue G F x, pushValue_mem x.2⟩ : stdSimplex ℝ (Fin 4)) := by
    refine Continuous.subtype_mk ?_ _
    unfold pushValue
    split_ifs with h
    · exact continuousOn_push.comp_continuous continuous_subtype_val fun x =>
        ⟨x.2.1, lt_one_of_mem x.2 h⟩
    · exact continuous_subtype_val
  have h' := (continuous_subtype_val (p := (· ∈ stdSimplex ℝ (Fin 4)))).comp
    ((continuous_pointOf F.2).comp h)
  exact continuous_induced_rng.2 h'

theorem isCompact_truncatedTetrahedron (T : Fin 4 → Prop) : IsCompact (truncatedTetrahedron T) := by
  refine (isCompact_stdSimplex ℝ (Fin 4)).of_isClosed_subset ?_ fun _ h => h.1
  simp only [truncatedTetrahedron, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_stdSimplex ℝ (Fin 4)).inter (isClosed_iInter fun k => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply k) continuous_const)

theorem isQuotientMap_largePiece : IsQuotientMap (largePiece (G := G)) := by
  have := (truncatedSubdivision G).finite
  have := fun F => isCompact_iff_compactSpace.1
    (isCompact_truncatedTetrahedron ((truncatedSubdivision G).truncated F))
  exact continuous_largePiece.isClosedMap.isQuotientMap continuous_largePiece largePiece_surjective

variable (G) in
/-- The homeomorphism from the space of the barycentric subdivision of a gluing with ideal vertices
to the space of the gluing. -/
def truncatedHomeo : (truncatedSubdivision G).Glued ≃ₜ G.Glued :=
  IsHomeomorph.homeomorph
    (Quot.lift (fun p => Quot.mk G.rel (largePiece p)) fun _ _ h =>
      largePiece_mk_eq_iff.2 (Quot.sound h)) <|
    isHomeomorph_iff_isQuotientMap_injective.2
      ⟨.of_comp_isQuotientMap isQuotientMap_quot_mk
        (isQuotientMap_quot_mk.comp isQuotientMap_largePiece),
      Quot.ind fun _ => Quot.ind fun _ => largePiece_mk_eq_iff.1⟩

/-- The truncation triangles of the small tetrahedra form the truncation triangles of the large
ones. -/
theorem image_largePiece :
    largePiece '' (truncatedSubdivision G).truncationTriangles = G.truncationTriangles := by
  ext q
  constructor
  · rintro ⟨⟨⟨t, σ⟩, x, hx⟩, ⟨_, ⟨rfl, ht⟩, h⟩, rfl⟩
    refine ⟨σ 0, ht, ?_⟩
    refine (pointOf_apply _ _ _).trans ?_
    rw [show (pushPoint (G := G) ⟨(t, σ), x, hx⟩).2.1 = push x from if_pos ht]
    exact (sortedPoint_push_eq hx.1 (lt_one_of_mem hx ht)).2 h
  · rintro ⟨k, hk, h⟩
    obtain ⟨⟨⟨t, σ⟩, x, hx⟩, rfl⟩ := largePiece_surjective q
    obtain ⟨i, rfl⟩ := σ.surjective k
    have h := (pointOf_apply σ (pushPoint (G := G) ⟨(t, σ), x, hx⟩).2 i).symm.trans h
    have hi : i = 0 := by
      by_contra hi
      exact (sortedPoint_lt (pushPoint (G := G) ⟨(t, σ), x, hx⟩).2.2 hi).ne h
    subst hi
    rw [show (pushPoint (G := G) ⟨(t, σ), x, hx⟩).2.1 = push x from if_pos hk] at h
    exact ⟨_, ⟨0, ⟨rfl, hk⟩, (sortedPoint_push_eq hx.1 (lt_one_of_mem hx hk)).1 h⟩, rfl⟩

end Published2.GluingFlag

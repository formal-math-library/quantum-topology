/-
A foam for the birth of a circle drawn as a square standing on a corner.
-/
import Canon.Lemmas.FoamCategories.Lasagna.DiamondWeb
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleFoams
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepStars
import Canon.LinkPoly.FoamEvaluation.Slab
import Mathlib.Analysis.Convex.Combination

/-!
# The birth foam of a diamond

The diamond has the corners `(±1, 0)` and `(0, ±1)`.  Its birth foam is a cone with apex over the
centre at height one half, opening up to the diamond at height three quarters, and the walls over
the diamond from there to height one.  Its level at every time is a scaled diamond, so it is the
foam of a flat birth.

## Main definitions

* `FoamCat.birthPoint`, `FoamCat.birthVertex`: the vertices and triangles of the foam.
* `FoamCat.birthBetween`: the foam from the empty web to a web along the sides of the diamond.
-/

open GlFoam GlFoam.Triangulation Set

namespace FoamCat

/-- The vertices in integers: twice the horizontal and eight times the vertical coordinates. -/
def birthGrid : Fin 13 → ℤ × ℤ × ℤ :=
  ![(2, 0, 8), (0, 2, 8), (-2, 0, 8), (0, -2, 8), (2, 0, 6), (0, 2, 6),
    (-2, 0, 6), (0, -2, 6), (1, 1, 7), (-1, 1, 7), (-1, -1, 7), (1, -1, 7), (0, 0, 4)]

/-- The vertices. -/
noncomputable def birthPoint (i : Fin 13) : (ℝ × ℝ) × ℝ :=
  (((birthGrid i).1 / 2, (birthGrid i).2.1 / 2), (birthGrid i).2.2 / 8)

/-- The triangles by numbers: sixteen in the walls, four in the cone. -/
def birthTriangle : Fin 20 → Fin 3 → Fin 13 :=
  ![![0, 1, 8], ![1, 5, 8], ![5, 4, 8], ![4, 0, 8], ![1, 2, 9], 
    ![2, 6, 9], ![6, 5, 9], ![5, 1, 9], ![2, 3, 10], ![3, 7, 10], 
    ![7, 6, 10], ![6, 2, 10], ![3, 0, 11], ![0, 4, 11], ![4, 7, 11], 
    ![7, 3, 11], ![4, 5, 12], ![5, 6, 12], ![6, 7, 12], ![7, 4, 12]]

/-- The triangles. -/
noncomputable def birthVertex (t : Fin 20) (k : Fin 3) : (ℝ × ℝ) × ℝ :=
  birthPoint (birthTriangle t k)

/-- A corner of the upper diamond. -/
def birthTop (j : Fin 4) : Fin 13 := ⟨j, by omega⟩

/-- A corner of the lower diamond. -/
def birthLow (j : Fin 4) : Fin 13 := ⟨j + 4, by omega⟩

/-- The centre of a wall. -/
def birthMiddle (j : Fin 4) : Fin 13 := ⟨j + 8, by omega⟩

/-- A triangle of a wall. -/
def birthWall (j i : Fin 4) : Fin 20 := ⟨4 * j + i, by omega⟩

/-- A triangle of the cone. -/
def birthCone (j : Fin 4) : Fin 20 := ⟨16 + j, by omega⟩

/-- The vertices are different. -/
theorem birthPoint_injective : Function.Injective birthPoint := fun i j h => by
  refine (by decide : Function.Injective birthGrid) ?_
  simp only [birthPoint, Prod.mk.injEq, div_left_inj' (two_ne_zero' ℝ),
    div_left_inj' (show (8 : ℝ) ≠ 0 by norm_num), Int.cast_inj] at h
  exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)

/-- The foam is the image of its numbered triangulation. -/
theorem isTransport_birth : IsTransport birthTriangle id birthVertex id id birthPoint :=
  ⟨Function.injective_id, birthPoint_injective, fun _ _ => rfl, fun _ => rfl⟩

/-- A triangle has three different vertices. -/
theorem birthVertex_injective (t : Fin 20) : Function.Injective (birthVertex t) :=
  birthPoint_injective.comp ((by decide +kernel : ∀ t, Function.Injective (birthTriangle t)) t)

/-- No two sides run from the same vertex to the same vertex. -/
theorem birth_side_injective : ∀ s s', tail birthTriangle s' = tail birthTriangle s →
    head birthTriangle s' = head birthTriangle s → s' = s := by
  decide +kernel

/-- Two sides along an edge are directed oppositely. -/
theorem birth_opposite {s s' : Fin 20 × Fin 3} (h : edge birthVertex s' = edge birthVertex s)
    (hne : s' ≠ s) : tail birthTriangle s' = head birthTriangle s ∧
      head birthTriangle s' = tail birthTriangle s := by
  rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact absurd (birth_side_injective s s' (birthPoint_injective h₁) (birthPoint_injective h₂)) hne
  · exact ⟨birthPoint_injective h₁, birthPoint_injective h₂⟩

/-- At most two sides lie along an edge. -/
theorem card_sidesAlong_birth (s : Fin 20 × Fin 3) : (sidesAlong birthVertex s).card ≤ 2 := by
  by_contra! h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 h
  simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  obtain ⟨h₁, h₂⟩ := birth_opposite (hb.trans ha.symm) hab.symm
  obtain ⟨h₃, h₄⟩ := birth_opposite (hc.trans ha.symm) hac.symm
  exact hbc (birth_side_injective c b (h₁.trans h₃.symm) (h₂.trans h₄.symm))

/-- No side is a binding. -/
theorem not_isBinding_birth (s : Fin 20 × Fin 3) : ¬ IsBinding birthVertex s := fun h => by
  have := card_sidesAlong_birth s
  rw [show (sidesAlong birthVertex s).card = 3 from h] at this
  omega

/-- The foam has no bindings to be ordered. -/
theorem isRightHanded_birth : IsRightHanded birthVertex id :=
  ⟨birthVertex_injective, fun s h => absurd h (not_isBinding_birth s),
    fun s h => absurd h (not_isBinding_birth s), fun s h => absurd h.1 (not_isBinding_birth s)⟩

/-- A chart of the star of a numbered vertex is one of the star of its point. -/
theorem isChartAt_birth {N A : Type} {C : LinkChart N A} (hC : Function.Surjective C.node)
    {v : Fin 13} {place : N → Fin 13} {tri : A → Fin 20}
    (h : (Function.Injective place ∧ ∀ n, place n ≠ v) ∧ Function.Injective tri ∧
      (∀ a, Finset.univ.image (birthTriangle (tri a)) =
        {v, place (C.node (a, true)), place (C.node (a, false))}) ∧
      ∀ t k, birthTriangle t k = v → ∃ a, tri a = t) :
    C.IsChartAt birthVertex (birthPoint v) (birthPoint ∘ place) tri := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ := h
  refine ⟨hC, birthPoint_injective.comp h₁, fun n e => h₂ n (birthPoint_injective e), h₃,
    fun a => ?_, fun t ⟨k, hk⟩ => h₅ t k (birthPoint_injective hk)⟩
  have := congrArg (fun S : Finset (Fin 13) => birthPoint '' S) (h₄ a)
  rw [show birthVertex (tri a) = birthPoint ∘ birthTriangle (tri a) from rfl, range_comp]
  simpa [image_insert_eq] using this

/-- The star of a corner of the upper diamond, the wall that starts there first. -/
theorem isChartAt_birthTop (j : Fin 4) :
    (planeChart 2).IsChartAt birthVertex (birthPoint (birthTop j))
      (birthPoint ∘ Sum.elim (fun _ => birthLow j) (Sum.elim ![birthMiddle j, birthMiddle (j - 1)]
        ![birthTop (j + 1), birthTop (j - 1)]))
      fun a => if a.2 then ![birthWall j 0, birthWall (j - 1) 0] a.1
        else ![birthWall j 3, birthWall (j - 1) 1] a.1 :=
  isChartAt_birth planeChart_laws.1.2.2.1 (by revert j; decide +kernel)

/-- The star of a corner of the lower diamond: two walls and two triangles of the cone. -/
theorem isChartAt_birthLow (j : Fin 4) :
    (circleChart 6).IsChartAt birthVertex (birthPoint (birthLow j))
      (birthPoint ∘ ![birthTop j, birthMiddle j, birthLow (j + 1), 12, birthLow (j - 1),
        birthMiddle (j - 1)])
      ![birthWall j 3, birthWall j 2, birthCone j, birthCone (j - 1), birthWall (j - 1) 2,
        birthWall (j - 1) 1] :=
  isChartAt_birth (circleChart_laws (by omega)).2.1.2.1 (by revert j; decide +kernel)

/-- The star of the centre of a wall. -/
theorem isChartAt_birthMiddle (j : Fin 4) :
    (circleChart 4).IsChartAt birthVertex (birthPoint (birthMiddle j))
      (birthPoint ∘ ![birthTop j, birthTop (j + 1), birthLow (j + 1), birthLow j])
      (birthWall j) :=
  isChartAt_birth (circleChart_laws (by omega)).2.1.2.1 (by revert j; decide +kernel)

/-- The star of the apex. -/
theorem isChartAt_birthApex :
    (circleChart 4).IsChartAt birthVertex (birthPoint 12) (birthPoint ∘ birthLow) birthCone :=
  isChartAt_birth (circleChart_laws (by omega)).2.1.2.1 (by decide +kernel)

/-- Every vertex has the link of a point of a surface. -/
theorem link_birth (i : Fin 13) :
    (IsInteriorLink (linkGraph birthVertex (birthPoint i)) ∨
      IsBoundaryLink (linkGraph birthVertex (birthPoint i))) ∧
        IsCompatibleAt birthVertex id (birthPoint i) := by
  have circle {n : ℕ} [NeZero n] (hn : 3 ≤ n) {i : Fin 13} {place : Fin n → Fin 13}
      {tri : Fin n → Fin 20}
      (h : (circleChart n).IsChartAt birthVertex (birthPoint i) (birthPoint ∘ place) tri) :
      (IsInteriorLink (linkGraph birthVertex (birthPoint i)) ∨
        IsBoundaryLink (linkGraph birthVertex (birthPoint i))) ∧
          IsCompatibleAt birthVertex id (birthPoint i) := by
    obtain ⟨h₁, h₂, h₃⟩ := circleChart_laws hn
    exact ⟨Or.inl (h.isInteriorLink birthVertex_injective h₁),
      h.isCompatibleAt isRightHanded_birth h₂.1 h₂.2.2 fun x hx => absurd hx (h₃ x)⟩
  have hi : (∃ j, i = birthTop j) ∨ (∃ j, i = birthLow j) ∨ (∃ j, i = birthMiddle j) ∨ i = 12 := by
    revert i
    decide
  rcases hi with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl
  · obtain ⟨h₁, h₂⟩ := planeChart_laws.1
    have h₃ : ∀ x, ((planeChart 2).endsWith x).card ≠ 3 := by decide +kernel
    exact ⟨Or.inr ((isChartAt_birthTop j).isBoundaryLink birthVertex_injective h₁),
      (isChartAt_birthTop j).isCompatibleAt isRightHanded_birth h₂.1 h₂.2.2
        fun x hx => absurd hx (h₃ x)⟩
  · exact circle (by omega) (isChartAt_birthLow j)
  · exact circle (by omega) (isChartAt_birthMiddle j)
  · exact circle (by omega) isChartAt_birthApex

/-- The undecorated foam of a birth. -/
noncomputable def birthFoam : Foam ((ℝ × ℝ) × ℝ) where
  numTriangles := 20
  vertex := birthVertex
  prev := id
  vertex_injective := birthVertex_injective
  triangle_injective t t' h :=
    (by decide +kernel : ∀ t t', (∀ k, ∃ l, birthTriangle t' l = birthTriangle t k) → t = t')
      t t' fun k => by
        have hk : birthVertex t k ∈ Finset.univ.image (birthVertex t') :=
          h.subset (Finset.mem_image_of_mem _ (Finset.mem_univ k))
        obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hk
        exact ⟨l, birthPoint_injective hl⟩
  sides_le s := (card_sidesAlong_birth s).trans (by omega)
  regular_opposite s s' hne he _ := congrArg birthPoint (birth_opposite he hne.symm).1
  prev_of_not_binding _ _ := rfl
  prev_of_binding s h := absurd h (not_isBinding_birth s)
  exists_thick s h := absurd h (not_isBinding_birth s)
  thickness _ := 1
  thickness_pos _ := one_pos
  flow s h := absurd h.1 (not_isBinding_birth s)
  link := by
    intro v hv
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact (link_birth (birthTriangle t k)).1
  compatible := by
    intro v hv
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact (link_birth (birthTriangle t k)).2

/-- The linear form with integer coefficients on grid coordinates. -/
def gridForm (c p : ℤ × ℤ × ℤ) : ℤ :=
  c.1 * p.1 + c.2.1 * p.2.1 + c.2.2 * p.2.2

/-- A plane separates the two triangles, touching the first only in common vertices. -/
def SeparatesBy (c : ℤ × ℤ × ℤ) (t t' : Fin 20) : Prop :=
  ∃ j, (∀ i, gridForm c (birthGrid (birthTriangle t i)) ≤
      gridForm c (birthGrid (birthTriangle t j))) ∧
    ∀ i', gridForm c (birthGrid (birthTriangle t j)) ≤ gridForm c (birthGrid (birthTriangle t' i'))
      ∧ (gridForm c (birthGrid (birthTriangle t j)) = gridForm c (birthGrid (birthTriangle t' i')) →
        ∀ i, gridForm c (birthGrid (birthTriangle t i)) =
            gridForm c (birthGrid (birthTriangle t j)) →
          ∃ l, birthTriangle t' l = birthTriangle t i)

instance (c : ℤ × ℤ × ℤ) (t t' : Fin 20) : Decidable (SeparatesBy c t t') := by
  unfold SeparatesBy; infer_instance

/-- Seven planes separate all pairs of triangles. -/
theorem birth_separated (t t' : Fin 20) : t = t' ∨
    ∃ c ∈ ([(-1, -1, -1), (-1, 1, -1), (1, 0, -1), (1, -2, -1), (1, 2, -1), (-1, -1, 0),
      (1, 1, 0)] : List (ℤ × ℤ × ℤ)), SeparatesBy c t t' ∨ SeparatesBy c t' t := by
  wlog h : t ≤ t' generalizing t t'
  · exact (this t' t (le_of_not_ge h)).imp Eq.symm fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩
  · refine h.eq_or_lt.imp_right ?_
    revert t t'
    decide +kernel

/-- Triangles separated by a plane meet in the hull of their common vertices. -/
theorem inter_subset_of_separatesBy {c : ℤ × ℤ × ℤ} {t t' : Fin 20} (h : SeparatesBy c t t') :
    convexHull ℝ (range (birthVertex t)) ∩ convexHull ℝ (range (birthVertex t')) ⊆
      convexHull ℝ (range (birthVertex t) ∩ range (birthVertex t')) := by
  obtain ⟨j, hle, hge⟩ := h
  let φ : (ℝ × ℝ) × ℝ → ℝ := fun p => 2 * c.1 * p.1.1 + 2 * c.2.1 * p.1.2 + 8 * c.2.2 * p.2
  have hφ : ∀ i, φ (birthPoint i) = gridForm c (birthGrid i) := fun i => by
    simp [φ, birthPoint, gridForm]
    ring
  set m : ℝ := ((gridForm c (birthGrid (birthTriangle t j)) : ℤ) : ℝ) with hm
  rintro x ⟨hx, hx'⟩
  rw [convexHull_range_eq_exists_affineCombination] at hx hx'
  obtain ⟨S, w, hw, hw1, hxw⟩ := hx
  obtain ⟨S', w', hw', hw1', hxw'⟩ := hx'
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hxw
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1'] at hxw'
  have hlin : ∀ (R : Finset (Fin 3)) (v : Fin 3 → ℝ) (f : Fin 3 → (ℝ × ℝ) × ℝ),
      φ (∑ i ∈ R, v i • f i) = ∑ i ∈ R, v i * φ (f i) := fun R v f => by
    simp only [φ, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hlow : m ≤ φ x := by
    rw [← hxw', hlin, ← one_mul m, ← hw1', Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw' i hi)
    rw [birthVertex, hφ, hm]
    exact_mod_cast (hge i).1
  have hsum : ∑ i ∈ S, w i * (φ (birthVertex t i) - m) = φ x - m := by
    rw [← hxw, hlin]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  have hterm : ∀ i ∈ S, w i * (φ (birthVertex t i) - m) ≤ 0 := fun i hi => by
    refine mul_nonpos_of_nonneg_of_nonpos (hw i hi) (sub_nonpos.2 ?_)
    rw [birthVertex, hφ, hm]
    exact_mod_cast hle i
  have hxm : φ x = m := le_antisymm
    (by linarith [hsum.symm.le.trans (Finset.sum_nonpos hterm)]) hlow
  -- some vertex of the second triangle with positive weight lies on the plane
  obtain ⟨i', hi', hpos⟩ : ∃ i ∈ S', 0 < w' i := by
    by_contra hc
    push Not at hc
    linarith [hw1'.symm.le.trans (Finset.sum_nonpos hc)]
  have hsum' : ∑ i ∈ S', w' i * (φ (birthVertex t' i) - m) = 0 := by
    rw [← sub_self m]
    conv_rhs => lhs; rw [← hxm, ← hxw', hlin]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1', one_mul]
  have hterm' : ∀ i ∈ S', 0 ≤ w' i * (φ (birthVertex t' i) - m) := fun i hi => by
    refine mul_nonneg (hw' i hi) (sub_nonneg.2 ?_)
    rw [birthVertex, hφ, hm]
    exact_mod_cast (hge i).1
  have heq' : gridForm c (birthGrid (birthTriangle t j)) =
      gridForm c (birthGrid (birthTriangle t' i')) := by
    have := (Finset.sum_eq_zero_iff_of_nonneg hterm').1 hsum' i' hi'
    rw [mul_eq_zero, or_iff_right hpos.ne', sub_eq_zero, birthVertex, hφ, hm] at this
    exact_mod_cast this.symm
  rw [← hxw]
  have hzero : ∀ i ∈ S, w i ≠ 0 → birthVertex t i ∈ range (birthVertex t') := fun i hi hne => by
    have h0 : ∑ i ∈ S, w i * (φ (birthVertex t i) - m) = 0 := by rw [hsum, hxm, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonpos hterm).1 h0 i hi
    rw [mul_eq_zero, or_iff_right hne, sub_eq_zero, birthVertex, hφ, hm] at this
    obtain ⟨l, hl⟩ := (hge i').2 heq' i (by exact_mod_cast this)
    exact ⟨l, congrArg birthPoint hl⟩
  rw [← Finset.sum_filter_of_ne (p := fun i => w i ≠ 0) fun i _ hi hw0 => hi (by simp [hw0])]
  refine (convex_convexHull ℝ _).sum_mem (fun i hi => hw i (Finset.mem_filter.1 hi).1) ?_
    fun i hi => subset_convexHull ℝ _ ⟨⟨i, rfl⟩, hzero i (Finset.mem_filter.1 hi).1
      (Finset.mem_filter.1 hi).2⟩
  rw [Finset.sum_filter_ne_zero, hw1]

/-- Two sides of a triangle are independent in some coordinate plane. -/
theorem birth_nondegenerate : ∀ t,
    let u := birthGrid (birthTriangle t 1) - birthGrid (birthTriangle t 0)
    let v := birthGrid (birthTriangle t 2) - birthGrid (birthTriangle t 0)
    u.1 * v.2.1 - u.2.1 * v.1 ≠ 0 ∨ u.1 * v.2.2 - u.2.2 * v.1 ≠ 0 ∨
      u.2.1 * v.2.2 - u.2.2 * v.2.1 ≠ 0 := by
  decide +kernel

/-- The triangles are not degenerate. -/
theorem affineIndependent_birth (t : Fin 20) : AffineIndependent ℝ (birthVertex t) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hs
  rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_three] at hs
  rw [Fin.sum_univ_three] at hw
  have hd := birth_nondegenerate t
  simp only [Prod.fst_sub, Prod.snd_sub] at hd
  simp only [birthVertex, birthPoint, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero] at hs
  obtain ⟨⟨hx, hy⟩, hz⟩ := hs
  generalize birthGrid (birthTriangle t 0) = a at hd hx hy hz
  generalize birthGrid (birthTriangle t 1) = b at hd hx hy hz
  generalize birthGrid (birthTriangle t 2) = e at hd hx hy hz
  have h12 : w 1 = 0 ∧ w 2 = 0 := by
    rcases hd with h | h | h <;> rw [← Int.cast_ne_zero (α := ℝ)] at h <;> push_cast at h <;>
      constructor <;> refine (mul_eq_zero.1 ?_).resolve_right h
    · linear_combination 2 * ((e.2.1 : ℝ) - a.2.1) * (hx - (a.1 / 2) * hw) -
        2 * ((e.1 : ℝ) - a.1) * (hy - (a.2.1 / 2) * hw)
    · linear_combination 2 * ((b.1 : ℝ) - a.1) * (hy - (a.2.1 / 2) * hw) -
        2 * ((b.2.1 : ℝ) - a.2.1) * (hx - (a.1 / 2) * hw)
    · linear_combination 2 * ((e.2.2 : ℝ) - a.2.2) * (hx - (a.1 / 2) * hw) -
        8 * ((e.1 : ℝ) - a.1) * (hz - (a.2.2 / 8) * hw)
    · linear_combination 8 * ((b.1 : ℝ) - a.1) * (hz - (a.2.2 / 8) * hw) -
        2 * ((b.2.2 : ℝ) - a.2.2) * (hx - (a.1 / 2) * hw)
    · linear_combination 2 * ((e.2.2 : ℝ) - a.2.2) * (hy - (a.2.1 / 2) * hw) -
        8 * ((e.2.1 : ℝ) - a.2.1) * (hz - (a.2.2 / 8) * hw)
    · linear_combination 8 * ((b.2.1 : ℝ) - a.2.1) * (hz - (a.2.2 / 8) * hw) -
        2 * ((b.2.2 : ℝ) - a.2.2) * (hy - (a.2.1 / 2) * hw)
  intro i
  fin_cases i
  · show w 0 = 0
    linarith [h12.1, h12.2]
  · exact h12.1
  · exact h12.2

/-- The boundary lies in the upper plane. -/
theorem birth_boundary (s : Fin 20 × Fin 3) (hs : (sidesAlong birthVertex s).card = 1) :
    (tail birthVertex s).2 = 1 ∧ (head birthVertex s).2 = 1 := by
  obtain ⟨⟨j, hj⟩, l, hl⟩ | ⟨s', h₁, h₂, hne⟩ := (by decide +kernel : ∀ s,
    ((∃ j, tail birthTriangle s = birthTop j) ∧ ∃ j, head birthTriangle s = birthTop j) ∨
      ∃ s', tail birthTriangle s' = head birthTriangle s ∧
        head birthTriangle s' = tail birthTriangle s ∧ s' ≠ s) s
  · have h : ∀ j, (birthPoint (birthTop j)).2 = 1 := fun j => by
      fin_cases j <;> norm_num [birthPoint, birthGrid, birthTop]
    exact ⟨(congrArg (fun i => (birthPoint i).2) hj).trans (h j),
      (congrArg (fun i => (birthPoint i).2) hl).trans (h l)⟩
  · refine absurd (Finset.card_le_one.1 hs.le s' ?_ s ?_) hne
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Sym2.eq_iff.2
        (Or.inr ⟨congrArg birthPoint h₁, congrArg birthPoint h₂⟩)⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩

/-- The sixteen wall triangles are the collar over the diamond. -/
theorem birthVertex_wall (j i : Fin 4) (k : Fin 3) :
    birthVertex ⟨4 * j + i, by omega⟩ k =
      collarFan (diamondCorner j) (diamondCorner (j + 1)) 1 (1 - 1 / 4) i k := by
  have hidx : birthTriangle ⟨4 * j + i, by omega⟩ k =
      ![![j.castLE (by omega), (j + 1).castLE (by omega), (⟨j + 8, by omega⟩ : Fin 13)],
        ![(j + 1).castLE (by omega), ⟨(j + 1 : Fin 4) + 4, by omega⟩, ⟨j + 8, by omega⟩],
        ![⟨(j + 1 : Fin 4) + 4, by omega⟩, ⟨j + 4, by omega⟩, ⟨j + 8, by omega⟩],
        ![⟨j + 4, by omega⟩, j.castLE (by omega), ⟨j + 8, by omega⟩]] i k := by
    revert j i k
    decide +kernel
  rw [birthVertex, hidx]
  fin_cases j <;> fin_cases i <;> fin_cases k <;>
    simp [birthPoint, Prod.ext_iff, collarFan, diamondCorner, birthGrid] <;> norm_num

/-- The birth of a diamond as a foam from the empty web. -/
noncomputable def birthBetween {Γ : PlaneWeb} (hΓ : IsDiamondWeb Γ) :
    FoamBetween PlaneWeb.empty Γ where
  toFoam := birthFoam
  decoration _ := 1
  embedded := by
    refine ⟨Function.injective_id.injOn, fun t => affineIndependent_birth t, fun t t' => ?_,
      fun s hs => absurd hs.1 (not_isBinding_birth s)⟩
    simp only [Function.id_comp, image_id]
    rcases birth_separated t t' with rfl | ⟨c, -, h | h⟩
    · rw [inter_self, inter_self]
    · exact inter_subset_of_separatesBy h
    · rw [inter_comm, inter_comm (range _)]
      exact inter_subset_of_separatesBy h
  mem_slab v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    show (birthPoint (birthTriangle t k)).2 ∈ Icc (0 : ℝ) 1
    generalize birthTriangle t k = i
    fin_cases i <;> norm_num [birthPoint, birthGrid]
  lower_collar := ⟨1 / 4, by norm_num, fun x => x.1.elim0, fun e => e.elim0, fun t k h => by
    refine absurd (show (birthPoint (birthTriangle t k)).2 = 0 from h) ?_
    generalize birthTriangle t k = i
    fin_cases i <;> norm_num [birthPoint, birthGrid]⟩
  upper_collar := by
    choose hth σ hσ using hΓ.1
    refine ⟨1 / 4, by norm_num, fun p => ⟨4 * σ p.1 + p.2, show _ < 20 by omega⟩, fun e j =>
      ⟨(hth e).symm, 0, fun k => ?_⟩, fun t k h => ?_⟩
    · rw [add_zero, (hσ e).1, (hσ e).2]
      exact birthVertex_wall _ _ _
    · have h4 : ((birthTriangle t k : Fin 13) : ℕ) < 4 := by
        replace h : (birthPoint (birthTriangle t k)).2 = 1 := h
        revert h
        generalize birthTriangle t k = i
        fin_cases i <;> norm_num [birthPoint, birthGrid]
      have ht : (t : ℕ) < 16 :=
        (by decide +kernel : ∀ t k, ((birthTriangle t k : Fin 13) : ℕ) < 4 → (t : ℕ) < 16) t k h4
      obtain ⟨e, he1, he2⟩ := hΓ.2 ⟨(t : ℕ) / 4, by omega⟩
      have hinj : ∀ a b, diamondCorner a = diamondCorner b → a = b := fun a b h => by
        fin_cases a <;> fin_cases b <;> simp [diamondCorner, Prod.ext_iff] at h ⊢ <;> norm_num at h
      refine ⟨(e, ⟨(t : ℕ) % 4, by omega⟩), Fin.ext ?_⟩
      show 4 * (σ e : ℕ) + (t : ℕ) % 4 = t
      rw [hinj (σ e) _ ((hσ e).1.symm.trans he1)]
      exact Nat.div_add_mod (t : ℕ) 4
  boundary_mem_planes s hs := Or.inr (birth_boundary s hs)

end FoamCat

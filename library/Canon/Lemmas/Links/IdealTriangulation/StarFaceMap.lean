/-
The faces of the star subdivision: they cover the surface without the new vertex and meet along
their common sides.
-/
import Canon.Published.IdealTriangulation.StarFaceMap

/-!
# Lemmas on the faces of the star subdivision

* `Published.IdealTriangulation.isQuotientMap_starFaceMap`: together, the characteristic maps form
  a quotient map onto the surface without the new vertex.
* `Published.IdealTriangulation.starFaceMap_eq_starFaceMap_iff`: two points of the faces have the
  same image exactly when they are equal or glued.
* `Published.IdealTriangulation.starSide_surjective`, `sideLeTwo_starSide`: every edge is a side
  once or twice.
-/

noncomputable section

open Topology

namespace Published.IdealTriangulation

open Surface

/-! ### Cones over the sides of the triangle -/

/-- The coordinate of a point of the cone over the side `k` at the vertex `k`. -/
theorem coneMap_apply_self (x : InteriorPoint) (k : Fin 3) (y : idealTriangle) :
    (coneMap x k y).1 k = y.1 0 + y.1 2 * x.1.1 k := by
  fin_cases k <;> simp [coneMap]

/-- The coordinate of a point of the cone over the side `k` at the vertex `k + 1`. -/
theorem coneMap_apply_add_one (x : InteriorPoint) (k : Fin 3) (y : idealTriangle) :
    (coneMap x k y).1 (k + 1) = y.1 1 + y.1 2 * x.1.1 (k + 1) := by
  fin_cases k <;> simp [coneMap]

/-- The coordinate of a point of the cone over the side `k` at the vertex opposite to that side. -/
theorem coneMap_apply_add_two (x : InteriorPoint) (k : Fin 3) (y : idealTriangle) :
    (coneMap x k y).1 (k + 2) = y.1 2 * x.1.1 (k + 2) := by
  fin_cases k <;> simp [coneMap]

/-- Two points of the ideal triangle are equal when their coordinates, read from the vertex `k`
on, are. -/
theorem idealTriangle_ext_cyclic {y z : idealTriangle} (k : Fin 3) (h0 : y.1 k = z.1 k)
    (h1 : y.1 (k + 1) = z.1 (k + 1)) (h2 : y.1 (k + 2) = z.1 (k + 2)) : y = z :=
  Subtype.ext (fin3_ext_cyclic k h0 h1 h2)

/-- The affine map inverse to the cone over the side `k`. -/
def coneInv (x : InteriorPoint) (k : Fin 3) (w : idealTriangle) : Fin 3 → ℝ :=
  ![w.1 k - w.1 (k + 2) / x.1.1 (k + 2) * x.1.1 k,
    w.1 (k + 1) - w.1 (k + 2) / x.1.1 (k + 2) * x.1.1 (k + 1), w.1 (k + 2) / x.1.1 (k + 2)]

/-- The inverse of the cone is continuous. -/
theorem continuous_coneInv (x : InteriorPoint) (k : Fin 3) : Continuous (coneInv x k) := by
  have h : ∀ i : Fin 3, Continuous fun w : idealTriangle => w.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (h _).sub (((h _).div_const _).mul_const _)
  · exact (h _).sub (((h _).div_const _).mul_const _)
  · exact (h _).div_const _

/-- The inverse of the cone is a left inverse. -/
theorem coneInv_coneMap (x : InteriorPoint) (k : Fin 3) (y : idealTriangle) :
    coneInv x k (coneMap x k y) = y.1 := by
  have h2 := (x.2 (k + 2)).ne'
  have e : (coneMap x k y).1 (k + 2) / x.1.1 (k + 2) = y.1 2 := by
    rw [coneMap_apply_add_two, mul_div_cancel_right₀ _ h2]
  funext i
  fin_cases i
  · show (coneMap x k y).1 k - (coneMap x k y).1 (k + 2) / x.1.1 (k + 2) * x.1.1 k = y.1 0
    rw [e, coneMap_apply_self, add_sub_cancel_right]
  · show (coneMap x k y).1 (k + 1) - (coneMap x k y).1 (k + 2) / x.1.1 (k + 2) * x.1.1 (k + 1) =
      y.1 1
    rw [e, coneMap_apply_add_one, add_sub_cancel_right]
  · exact e

/-- The cone over a side is an injective map. -/
theorem coneMap_injective (x : InteriorPoint) (k : Fin 3) : Function.Injective (coneMap x k) :=
  fun y z h => Subtype.ext <| by rw [← coneInv_coneMap x k y, h, coneInv_coneMap]

/-- A point other than `x` lies in the cone over the side `k` as soon as the first two coordinates
of its image under the inverse map are non-negative. -/
theorem exists_coneMap_eq (x : InteriorPoint) (k : Fin 3) {w : idealTriangle} (hw : w ≠ x.1)
    (h0 : 0 ≤ coneInv x k w 0) (h1 : 0 ≤ coneInv x k w 1) : ∃ y, coneMap x k y = w := by
  have hxk := x.2 (k + 2)
  have e0 : coneInv x k w 0 = w.1 k - w.1 (k + 2) / x.1.1 (k + 2) * x.1.1 k := rfl
  have e1 : coneInv x k w 1 = w.1 (k + 1) - w.1 (k + 2) / x.1.1 (k + 2) * x.1.1 (k + 1) := rfl
  have e2 : coneInv x k w 2 = w.1 (k + 2) / x.1.1 (k + 2) := rfl
  have hws := idealTriangle_sum w.2 k
  have hxs := idealTriangle_sum x.1.2 k
  have hmul : w.1 (k + 2) / x.1.1 (k + 2) * x.1.1 (k + 2) = w.1 (k + 2) :=
    div_mul_cancel₀ _ hxk.ne'
  have h2 : 0 ≤ w.1 (k + 2) / x.1.1 (k + 2) := div_nonneg (idealTriangle_nonneg w.2 _) hxk.le
  have hs : coneInv x k w 0 + coneInv x k w 1 + coneInv x k w 2 = 1 := by
    rw [e0, e1, e2]
    linear_combination hws - w.1 (k + 2) / x.1.1 (k + 2) * hxs + hmul
  have l0 : coneInv x k w 0 < 1 := by
    have := idealTriangle_lt_one w.2 k
    have := mul_nonneg h2 (x.2 k).le
    rw [e0]
    linarith
  have l1 : coneInv x k w 1 < 1 := by
    have := idealTriangle_lt_one w.2 (k + 1)
    have := mul_nonneg h2 (x.2 (k + 1)).le
    rw [e1]
    linarith
  have l2 : coneInv x k w 2 ≠ 1 := by
    intro h
    have z0 : coneInv x k w 0 = 0 := by linarith
    have z1 : coneInv x k w 1 = 0 := by linarith
    rw [e2] at h
    rw [e0, h] at z0
    rw [e1, h] at z1
    rw [h] at hmul
    exact hw (idealTriangle_ext_cyclic k (by linarith) (by linarith) (by linarith))
  have hmem : coneInv x k w ∈ idealTriangle := by
    rw [mem_idealTriangle_iff]
    refine ⟨fun i => ?_, hs, fun i => ?_⟩
    · fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · fin_cases i
      · exact l0.ne
      · exact l1.ne
      · exact l2
  refine ⟨⟨coneInv x k w, hmem⟩, idealTriangle_ext_cyclic k ?_ ?_ ?_⟩
  · exact (coneMap_apply_self x k ⟨coneInv x k w, hmem⟩).trans (sub_add_cancel _ _)
  · exact (coneMap_apply_add_one x k ⟨coneInv x k w, hmem⟩).trans (sub_add_cancel _ _)
  · exact (coneMap_apply_add_two x k ⟨coneInv x k w, hmem⟩).trans hmul

/-- Every point of the triangle satisfies the inequalities of the cone over one of the sides. -/
theorem exists_nonneg_coneInv (x : InteriorPoint) (w : idealTriangle) :
    ∃ k, 0 ≤ coneInv x k w 0 ∧ 0 ≤ coneInv x k w 1 := by
  obtain ⟨j, hj⟩ := Finite.exists_min fun j : Fin 3 => w.1 j / x.1.1 j
  have h i : w.1 j / x.1.1 j * x.1.1 i ≤ w.1 i := (le_div_iff₀ (x.2 i)).1 (hj i)
  refine ⟨j - 2, ?_, ?_⟩
  · show 0 ≤ w.1 (j - 2) - w.1 (j - 2 + 2) / x.1.1 (j - 2 + 2) * x.1.1 (j - 2)
    rw [sub_add_cancel]
    exact sub_nonneg.2 (h _)
  · show 0 ≤ w.1 (j - 2 + 1) - w.1 (j - 2 + 2) / x.1.1 (j - 2 + 2) * x.1.1 (j - 2 + 1)
    rw [sub_add_cancel]
    exact sub_nonneg.2 (h _)

/-- The cones over the three sides cover the triangle without the point `x`. -/
theorem exists_coneMap_eq_of_ne (x : InteriorPoint) {w : idealTriangle} (hw : w ≠ x.1) :
    ∃ k y, coneMap x k y = w := by
  obtain ⟨k, h0, h1⟩ := exists_nonneg_coneInv x w
  exact ⟨k, exists_coneMap_eq x k hw h0 h1⟩

/-- The cone over a side is a continuous map. -/
theorem continuous_coneMap (x : InteriorPoint) (k : Fin 3) : Continuous (coneMap x k) := by
  have h : ∀ i : Fin 3, Continuous fun y : idealTriangle => y.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  exact ((((h 0).smul continuous_const).add ((h 1).smul continuous_const)).add
    ((h 2).smul continuous_const)).subtype_mk _

/-- The apex of the cone over a side is not in its image. -/
theorem coneMap_ne (x : InteriorPoint) (k : Fin 3) (y : idealTriangle) : coneMap x k y ≠ x.1 := by
  intro h
  have h2 := coneMap_apply_add_two x k y
  rw [h] at h2
  exact y.2.2 2 (mul_right_cancel₀ (x.2 (k + 2)).ne' (h2.symm.trans (one_mul _).symm))

/-- A set of points of the triangle that does not contain `x` is open as soon as its traces on the
cones over the three sides are open. -/
theorem isOpen_of_coneMap (x : InteriorPoint) {W : Set idealTriangle} (hW : x.1 ∉ W)
    (h : ∀ k, IsOpen (coneMap x k ⁻¹' W)) : IsOpen W := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have hwx : w ≠ x.1 := fun h => hW (h ▸ hw)
  have hcont k i : Continuous fun w : idealTriangle => coneInv x k w i :=
    (continuous_apply i).comp (continuous_coneInv x k)
  have key : ∀ k, ∀ᶠ w' in 𝓝 w, w' ≠ x.1 → 0 ≤ coneInv x k w' 0 → 0 ≤ coneInv x k w' 1 →
      w' ∈ W := by
    intro k
    by_cases h0 : 0 ≤ coneInv x k w 0
    · by_cases h1 : 0 ≤ coneInv x k w 1
      · obtain ⟨y, rfl⟩ := exists_coneMap_eq x k hwx h0 h1
        obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.1 (h k)
        have hy : coneInv x k (coneMap x k y) ∈ O := by
          rw [coneInv_coneMap]
          exact (Set.ext_iff.1 hOW y).2 hw
        filter_upwards [(continuous_coneInv x k).continuousAt (hO.mem_nhds hy)]
          with w' hw' hne h0' h1'
        obtain ⟨y', rfl⟩ := exists_coneMap_eq x k hne h0' h1'
        rw [Set.mem_preimage, coneInv_coneMap] at hw'
        exact (Set.ext_iff.1 hOW y').1 hw'
      · filter_upwards [(hcont k 1).continuousAt.eventually_lt_const (not_le.1 h1)]
          with w' hw' _ _ h
        exact absurd h (not_le.2 hw')
    · filter_upwards [(hcont k 0).continuousAt.eventually_lt_const (not_le.1 h0)] with w' hw' _ h
      exact absurd h (not_le.2 hw')
  filter_upwards [Filter.eventually_all.2 key, isOpen_ne.mem_nhds hwx] with w' hw' hne
  obtain ⟨k, h0, h1⟩ := exists_nonneg_coneInv x w'
  exact hw' k hne h0 h1

/-- A point of the cone over the side `k` lies on the side `b` of the triangle exactly when
`b = k` and the point comes from the base of the cone. -/
theorem coneMap_apply_eq_zero_iff (x : InteriorPoint) (k b : Fin 3) (y : idealTriangle) :
    (coneMap x k y).1 (b + 2) = 0 ↔ b = k ∧ y.1 2 = 0 := by
  obtain ⟨h0, h1, h2, hs, l0, l1, l2⟩ := idealTriangle_facts y
  have p0 := mul_nonneg h2 (x.2 k).le
  have p1 := mul_nonneg h2 (x.2 (k + 1)).le
  have key : ∀ b k : Fin 3, b = k ∨ b + 2 = k ∨ b + 2 = k + 1 := by decide
  constructor
  · intro h
    rcases key b k with rfl | hb | hb
    · rw [coneMap_apply_add_two] at h
      exact ⟨rfl, (mul_eq_zero.1 h).resolve_right (x.2 _).ne'⟩
    · rw [hb, coneMap_apply_self] at h
      have := (mul_eq_zero.1 (show y.1 2 * x.1.1 k = 0 by linarith)).resolve_right (x.2 _).ne'
      linarith
    · rw [hb, coneMap_apply_add_one] at h
      have := (mul_eq_zero.1 (show y.1 2 * x.1.1 (k + 1) = 0 by linarith)).resolve_right
        (x.2 _).ne'
      linarith
  · rintro ⟨rfl, h⟩
    rw [coneMap_apply_add_two, h, zero_mul]

/-- A point of the cone over the side `k` is a point of the cone over the side `k + 1` exactly when
it lies on the common side of the two cones. -/
theorem coneMap_eq_coneMap_add_one_iff (x : InteriorPoint) (k : Fin 3) (y z : idealTriangle) :
    coneMap x k y = coneMap x (k + 1) z ↔
      y.1 0 = 0 ∧ z.1 1 = 0 ∧ z.1 2 = y.1 2 ∧ z.1 0 = y.1 1 := by
  obtain ⟨h0, h1, h2, hs, l0, l1, l2⟩ := idealTriangle_facts y
  obtain ⟨h0', h1', h2', hs', l0', l1', l2'⟩ := idealTriangle_facts z
  have a1 : k + 1 + 1 = k + 2 := by revert k; decide
  have a2 : k + 1 + 2 = k := by revert k; decide
  have e0 := coneMap_apply_self x k y
  have e1 := coneMap_apply_add_one x k y
  have e2 := coneMap_apply_add_two x k y
  have e0' := coneMap_apply_self x (k + 1) z
  have e1' := coneMap_apply_add_one x (k + 1) z
  have e2' := coneMap_apply_add_two x (k + 1) z
  rw [a1] at e1'
  rw [a2] at e2'
  constructor
  · intro h
    rw [h, e2'] at e0
    rw [h, e0'] at e1
    rw [h, e1'] at e2
    have x0 := x.2 k
    have x2 := x.2 (k + 2)
    have hz : z.1 2 = y.1 2 := by
      apply le_antisymm
      · by_contra hlt
        nlinarith [mul_pos (sub_pos.2 (not_le.1 hlt)) x2]
      · by_contra hlt
        nlinarith [mul_pos (sub_pos.2 (not_le.1 hlt)) x0]
    rw [hz] at e0 e1 e2
    exact ⟨by linarith, by linarith, hz, by linarith⟩
  · rintro ⟨y0, z1, hz2, hz0⟩
    refine idealTriangle_ext_cyclic k ?_ ?_ ?_
    · rw [e0, e2', y0, hz2, zero_add]
    · rw [e1, e0', hz2, hz0]
    · rw [e2, e1', hz2, z1, zero_add]

variable {S F E : Type*} [TopologicalSpace S]

/-- A point of a triangle is glued to a point of the cone over the side `l` of the triangle `f`
exactly when the latter lies on the base of the cone and the two points correspond there. -/
theorem sideGlued_coneMap_iff {side : F → Fin 3 → E} {f g : F} (x : InteriorPoint) (l : Fin 3)
    (y z : idealTriangle) : SideGlued side ⟨g, y⟩ ⟨f, coneMap x l z⟩ ↔
      ∃ a, (g, a) ≠ (f, l) ∧ side g a = side f l ∧ y.1 (a + 2) = 0 ∧ z.1 2 = 0 ∧
        z.1 0 = y.1 (a + 1) ∧ z.1 1 = y.1 a := by
  constructor
  · rintro ⟨a, b, hne, hs, hy, hw, h1, h2⟩
    obtain ⟨rfl, hz⟩ := (coneMap_apply_eq_zero_iff x l b z).1 hw
    refine ⟨a, hne, hs, hy, hz, ?_, ?_⟩
    · rw [← h1, coneMap_apply_self, hz, zero_mul, add_zero]
    · rw [← h2, coneMap_apply_add_one, hz, zero_mul, add_zero]
  · rintro ⟨a, hne, hs, hy, hz, h1, h2⟩
    refine ⟨a, l, hne, hs, hy, (coneMap_apply_eq_zero_iff x l l z).2 ⟨rfl, hz⟩, ?_, ?_⟩
    · rw [coneMap_apply_self, hz, zero_mul, add_zero, h1]
    · rw [coneMap_apply_add_one, hz, zero_mul, add_zero, h2]

/-! ### The characteristic maps -/

/-- The new vertex is not in the image of the characteristic maps. -/
theorem starFaceMap_ne (T : Surface.IdealTriangulation S F E) (f : F) (x : InteriorPoint)
    (g : {g // g ≠ f} ⊕ Fin 3) (y : idealTriangle) : starFaceMap T f x g y ≠ T.faceMap f x.1 := by
  intro h
  rcases g with g | k
  · exact g.2 (T.eq_of_faceMap_eq_of_pos x.2 h.symm).1.symm
  · exact coneMap_ne x k y (T.eq_of_faceMap_eq_of_pos x.2 h.symm).2.symm

/-- Together, the characteristic maps of the star subdivision form a quotient map onto the surface
without the new vertex. -/
theorem isQuotientMap_starFaceMap (T : Surface.IdealTriangulation S F E) (f : F)
    (x : InteriorPoint) :
    IsQuotientMap fun p : (_ : {g // g ≠ f} ⊕ Fin 3) × idealTriangle =>
      (⟨starFaceMap T f x p.1 p.2, starFaceMap_ne T f x p.1 p.2⟩ :
        {s // s ≠ T.faceMap f x.1}) := by
  have hcont : Continuous fun p : (_ : {g // g ≠ f} ⊕ Fin 3) × idealTriangle =>
      (⟨starFaceMap T f x p.1 p.2, starFaceMap_ne T f x p.1 p.2⟩ :
        {s // s ≠ T.faceMap f x.1}) := by
    refine Continuous.subtype_mk (continuous_sigma fun g => ?_) _
    rcases g with g | k
    · exact T.continuous_faceMap g
    · exact (T.continuous_faceMap f).comp (continuous_coneMap x k)
  have hopen : IsOpen {s | s ≠ T.faceMap f x.1} := by
    refine T.isOpen_iff_faceMap.2 fun g => ?_
    by_cases hg : g = f
    · subst hg
      convert (isOpen_ne : IsOpen {y | y ≠ x.1}) using 1
      ext y
      exact not_congr ⟨fun h => (T.eq_of_faceMap_eq_of_pos x.2 h.symm).2.symm, fun h => h ▸ rfl⟩
    · convert isOpen_univ using 1
      refine Set.eq_univ_of_forall fun y h => hg ?_
      exact (T.eq_of_faceMap_eq_of_pos x.2 h.symm).1.symm
  refine ⟨.of_isOpen_preimage_iff_isOpen fun U => ⟨fun h => ?_, fun h => h.preimage hcont⟩, ?_⟩
  · rw [hopen.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen, T.isOpen_iff_faceMap]
    rw [isOpen_sigma_iff] at h
    intro g
    by_cases hg : g = f
    · subst hg
      refine isOpen_of_coneMap x ?_ fun k => ?_
      · rintro ⟨s, -, hs⟩
        exact s.2 hs
      · convert h (.inr k) using 1
        ext y
        constructor
        · rintro ⟨s, hs, hsy⟩
          obtain rfl : s = ⟨T.faceMap g (coneMap x k y), starFaceMap_ne T g x (.inr k) y⟩ :=
            Subtype.ext hsy
          exact hs
        · exact fun hy => ⟨_, hy, rfl⟩
    · convert h (.inl ⟨g, hg⟩) using 1
      ext y
      constructor
      · rintro ⟨s, hs, hsy⟩
        obtain rfl : s = ⟨T.faceMap g y, starFaceMap_ne T f x (.inl ⟨g, hg⟩) y⟩ :=
          Subtype.ext hsy
        exact hs
      · exact fun hy => ⟨_, hy, rfl⟩
  · rintro ⟨s, hs⟩
    obtain ⟨g, y, rfl⟩ := T.exists_faceMap_eq s
    by_cases hg : g = f
    · subst hg
      obtain ⟨k, z, rfl⟩ := exists_coneMap_eq_of_ne x (w := y) fun h => hs (h ▸ rfl)
      exact ⟨⟨.inr k, z⟩, rfl⟩
    · exact ⟨⟨.inl ⟨g, hg⟩, y⟩, rfl⟩

/-- A point of an old face and a point of a new face have the same image exactly when they are
glued. -/
theorem faceMap_eq_faceMap_coneMap_iff (T : Surface.IdealTriangulation S F E) (f : F)
    (x : InteriorPoint) (g : {g // g ≠ f}) (l : Fin 3) (y z : idealTriangle) :
    T.faceMap g y = T.faceMap f (coneMap x l z) ↔
      SideGlued (starSide T.side f) ⟨.inl g, y⟩ ⟨.inr l, z⟩ := by
  rw [T.faceMap_eq_faceMap_iff, or_iff_right fun h => g.2 h.1, sideGlued_coneMap_iff]
  constructor
  · rintro ⟨a, hne, hs, hy, hz, h1, h2⟩
    exact ⟨a, 0, by simp, congrArg Sum.inl hs, hy, hz, h1, h2⟩
  · rintro ⟨a, b, -, hs, hy, hz, h1, h2⟩
    by_cases hb : b = 0
    · subst hb
      exact ⟨a, fun h => g.2 (congrArg Prod.fst h), Sum.inl_injective hs, hy, hz, h1, h2⟩
    · simp [starSide, hb] at hs

/-- Two points of new faces have the same image exactly when they are equal or glued. -/
theorem faceMap_coneMap_eq_faceMap_coneMap_iff (T : Surface.IdealTriangulation S F E) (f : F)
    (x : InteriorPoint) (k l : Fin 3) (y z : idealTriangle) :
    T.faceMap f (coneMap x k y) = T.faceMap f (coneMap x l z) ↔
      (k = l ∧ y = z) ∨ SideGlued (starSide T.side f) ⟨.inr k, y⟩ ⟨.inr l, z⟩ := by
  have hkl : ∀ k l : Fin 3, k = l ∨ l = k + 1 ∨ k = l + 1 := by decide
  have hlab : ∀ k : Fin 3, k - 1 = k + 1 - 2 := by decide
  rw [T.faceMap_eq_faceMap_iff, sideGlued_coneMap_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨a, hne, hs, hw, hz, h1, h2⟩)
    · rcases hkl k l with rfl | rfl | rfl
      · exact .inl ⟨rfl, coneMap_injective x k h⟩
      · obtain ⟨y0, z1, h2, h0⟩ := (coneMap_eq_coneMap_add_one_iff x k y z).1 h
        exact .inr ⟨1, 2, by simp, congrArg Sum.inr (hlab k), y0, z1, h2, h0⟩
      · obtain ⟨y0, z1, h2, h0⟩ := (coneMap_eq_coneMap_add_one_iff x l z y).1 h.symm
        exact .inr ⟨2, 1, by simp, congrArg Sum.inr (hlab l).symm, z1, y0, h0.symm, h2.symm⟩
    · obtain ⟨rfl, hy⟩ := (coneMap_apply_eq_zero_iff x k a y).1 hw
      rw [coneMap_apply_add_one, hy, zero_mul, add_zero] at h1
      rw [coneMap_apply_self, hy, zero_mul, add_zero] at h2
      exact .inr ⟨0, 0, fun h => hne (by simpa using h), congrArg Sum.inl hs, hy, hz, h1, h2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨a, b, hne, hs, hy, hz, h1, h2⟩)
    · exact .inl ⟨rfl, rfl⟩
    · have hk : ∀ a b k l : Fin 3, a ≠ 0 → b ≠ 0 → k - a = l - b →
          k = l ∧ a = b ∨ l = k + 1 ∧ a = 1 ∧ b = 2 ∨ k = l + 1 ∧ a = 2 ∧ b = 1 := by decide
      by_cases ha : a = 0 <;> by_cases hb : b = 0
      · subst ha hb
        have hy' : y.1 2 = 0 := hy
        refine .inr ⟨k, fun h => hne (by simpa using h), Sum.inl_injective hs,
          (coneMap_apply_eq_zero_iff x k k y).2 ⟨rfl, hy⟩, hz, ?_, ?_⟩
        · rw [coneMap_apply_add_one, hy', zero_mul, add_zero]
          exact h1
        · rw [coneMap_apply_self, hy', zero_mul, add_zero]
          exact h2
      · simp [starSide, ha, hb] at hs
      · simp [starSide, ha, hb] at hs
      · simp only [starSide, if_neg ha, if_neg hb, Sum.inr.injEq] at hs
        rcases hk a b k l ha hb hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact absurd rfl hne
        · exact .inl ⟨rfl, (coneMap_eq_coneMap_add_one_iff x k y z).2 ⟨hy, hz, h1, h2⟩⟩
        · exact .inl ⟨rfl, ((coneMap_eq_coneMap_add_one_iff x l z y).2
            ⟨hz, hy, h2.symm, h1.symm⟩).symm⟩

/-- Two points of the faces of the star subdivision have the same image exactly when they are equal
or glued. -/
theorem starFaceMap_eq_starFaceMap_iff (T : Surface.IdealTriangulation S F E) (f : F)
    (x : InteriorPoint) (p q : (_ : {g // g ≠ f} ⊕ Fin 3) × idealTriangle) :
    starFaceMap T f x p.1 p.2 = starFaceMap T f x q.1 q.2 ↔
      p = q ∨ SideGlued (starSide T.side f) p q := by
  obtain ⟨g | k, y⟩ := p <;> obtain ⟨h | l, z⟩ := q
  · refine T.faceMap_eq_faceMap_iff.trans (or_congr ⟨?_, fun e => ?_⟩ ?_)
    · rintro ⟨e, rfl⟩
      rw [Subtype.ext e]
    · rw [Sigma.mk.injEq, Sum.inl.injEq] at e
      exact ⟨congrArg Subtype.val e.1, eq_of_heq e.2⟩
    · refine exists_congr fun a => exists_congr fun b => and_congr ?_ (and_congr ?_ Iff.rfl)
      · simp [Prod.ext_iff, Subtype.ext_iff]
      · exact Sum.inl_injective.eq_iff.symm
  · exact (faceMap_eq_faceMap_coneMap_iff T f x g l y z).trans
      (or_iff_right fun e => by simp at e).symm
  · refine eq_comm.trans ((faceMap_eq_faceMap_coneMap_iff T f x h k z y).trans ?_)
    exact ⟨fun e => .inr e.symm, fun e => (e.resolve_left fun e => by simp at e).symm⟩
  · refine (faceMap_coneMap_eq_faceMap_coneMap_iff T f x k l y z).trans (or_congr_left ?_)
    simp

/-! ### The sides -/

open Classical in
/-- The side of the star subdivision that is the side `m.2` of the old face `m.1`. -/
def oldSide (f : F) (m : F × Fin 3) : ({g // g ≠ f} ⊕ Fin 3) × Fin 3 :=
  if h : m.1 = f then (.inr m.2, 0) else (.inl ⟨m.1, h⟩, m.2)

/-- A side of an old face keeps its edge. -/
theorem starSide_oldSide (side : F → Fin 3 → E) (f : F) (m : F × Fin 3) :
    starSide side f (oldSide f m).1 (oldSide f m).2 = .inl (side m.1 m.2) := by
  obtain ⟨g, i⟩ := m
  by_cases h : g = f
  · subst h
    simp [oldSide, starSide]
  · simp [oldSide, h, starSide]

/-- The sides on old edges are the sides of old faces. -/
theorem exists_oldSide_eq {side : F → Fin 3 → E} {f : F} {p : ({g // g ≠ f} ⊕ Fin 3) × Fin 3}
    {e : E} (h : starSide side f p.1 p.2 = .inl e) :
    ∃ m : F × Fin 3, side m.1 m.2 = e ∧ oldSide f m = p := by
  obtain ⟨g | k, i⟩ := p
  · exact ⟨(g, i), Sum.inl_injective h, by simp [oldSide, g.2]⟩
  · by_cases hi : i = 0
    · subst hi
      exact ⟨(f, k), Sum.inl_injective h, by simp [oldSide]⟩
    · simp [starSide, hi] at h

/-- The new edge `j` is a side of the new faces `j + 1` and `j + 2` only. -/
theorem starSide_eq_inr {side : F → Fin 3 → E} {f : F} {p : ({g // g ≠ f} ⊕ Fin 3) × Fin 3}
    {j : Fin 3} (h : starSide side f p.1 p.2 = .inr j) :
    p = (.inr (j + 1), 1) ∨ p = (.inr (j + 2), 2) := by
  obtain ⟨g | k, i⟩ := p
  · simp [starSide] at h
  · have key : ∀ i k j : Fin 3, i ≠ 0 → k - i = j → k = j + 1 ∧ i = 1 ∨ k = j + 2 ∧ i = 2 := by
      decide
    by_cases hi : i = 0
    · simp [starSide, hi] at h
    · simp only [starSide, if_neg hi, Sum.inr.injEq] at h
      rcases key i k j hi h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl rfl
      · exact .inr rfl

/-- Every edge of the star subdivision is a side of a face. -/
theorem starSide_surjective {side : F → Fin 3 → E} (h : ∀ e, ∃ f k, side f k = e) (f : F)
    (e : E ⊕ Fin 3) : ∃ g i, starSide side f g i = e := by
  rcases e with e | j
  · obtain ⟨g, k, rfl⟩ := h e
    exact ⟨_, _, starSide_oldSide side f (g, k)⟩
  · exact ⟨.inr (j + 1), 1, congrArg Sum.inr (add_sub_cancel_right j 1)⟩

/-- No edge of the star subdivision is a side three times. -/
theorem sideLeTwo_starSide {side : F → Fin 3 → E} (hs : SideLeTwo side) (f : F) :
    SideLeTwo (starSide side f) := by
  intro p q r hpq hqr
  rcases h : starSide side f r.1 r.2 with e | j
  · obtain ⟨r, rfl, rfl⟩ := exists_oldSide_eq h
    obtain ⟨q, hq, rfl⟩ := exists_oldSide_eq (hqr.trans h)
    obtain ⟨p, hp, rfl⟩ := exists_oldSide_eq (hpq.trans (hqr.trans h))
    rcases hs p q r (hp.trans hq.symm) hq with h | h | h
    · exact .inl (congrArg _ h)
    · exact .inr (.inl (congrArg _ h))
    · exact .inr (.inr (congrArg _ h))
  · rcases starSide_eq_inr h with h1 | h1 <;> rcases starSide_eq_inr (hqr.trans h) with h2 | h2 <;>
      rcases starSide_eq_inr (hpq.trans (hqr.trans h)) with h3 | h3 <;> simp [h1, h2, h3]

end Published.IdealTriangulation

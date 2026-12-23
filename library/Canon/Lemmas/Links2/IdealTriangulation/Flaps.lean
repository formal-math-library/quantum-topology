/-
The two triangles along an edge of an ideal triangulation, in coordinates.
-/
import Canon.Lemmas.Links2.IdealTriangulation.Points
import Canon.Published2.IdealTriangulation.Cells
import Mathlib.Topology.UnitInterval

/-!
# The two triangles along an edge

Two sides of triangles with the same label are glued.  Around the edge the surface is described by
two coordinates: the position along the edge and the height over the edge, positive in the first
triangle and negative in the second one.

* `flap k u h`: the point of the triangle at the height `h` over the point `u` of the side `k`.
* `flaps`: the map of the two coordinates to the surface.
* `disjoint_map_faceMap`: paths inside the triangles that tend to different points of the triangles
  are different near their ends.
-/

open Filter Set Surface Topology unitInterval

namespace Published2.IdealTriangulation

/-- The point of the closed triangle at the height `h` over the point `u` of the side `k`: it lies
on the segment from this point of the side to the opposite corner. -/
noncomputable def flap (k : Fin 3) (u h : I) : stdSimplex ℝ (Fin 3) :=
  ⟨fun i => if i = k + 2 then (h : ℝ) else if i = k then (1 - h) * (1 - u) else (1 - h) * u,
    fun i => by
      have := h.2.1; have := u.2.1
      have := sub_nonneg.2 h.2.2; have := sub_nonneg.2 u.2.2
      dsimp only
      split_ifs <;> positivity, by
    fin_cases k <;> simp [Fin.sum_univ_three] <;> ring⟩

/-- The coordinates of `flap k u h`. -/
theorem flap_apply (k : Fin 3) (u h : I) (i : Fin 3) :
    flap k u h i =
      if i = k + 2 then (h : ℝ) else if i = k then (1 - h) * (1 - u) else (1 - h) * u :=
  rfl

/-- The point `flap k u h` depends continuously on `u` and `h`. -/
theorem continuous_flap (k : Fin 3) : Continuous fun p : I × I => flap k p.1 p.2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  by_cases h1 : i = k + 2
  · simp only [if_pos h1]
    fun_prop
  by_cases h2 : i = k
  · simp only [if_neg h1, if_pos h2]
    fun_prop
  · simp only [if_neg h1, if_neg h2]
    fun_prop

/-- At a positive height, over an inner point of the side, the point is inside the triangle. -/
theorem flap_pos (k : Fin 3) {u h : I} (hu : u ∈ Ioo 0 1) (h0 : h ∈ Ioo 0 1) (i : Fin 3) :
    0 < flap k u h i := by
  have h1 : (0 : ℝ) < h := h0.1
  have h2 : (0 : ℝ) < 1 - h := sub_pos.2 h0.2
  have h3 : (0 : ℝ) < u := hu.1
  have h4 : (0 : ℝ) < 1 - u := sub_pos.2 hu.2
  rw [flap_apply]
  split_ifs <;> positivity

/-- At the height `0` the point lies on the side. -/
theorem flap_zero_eq_zero_iff (k : Fin 3) {u : I} (hu : u ∈ Ioo 0 1) (i : Fin 3) :
    flap k u 0 i = 0 ↔ i = k + 2 := by
  have h3 : (0 : ℝ) < u := hu.1
  have h4 : (0 : ℝ) < 1 - u := sub_pos.2 hu.2
  rw [flap_apply]
  split_ifs with h1 h2 <;> simp [h1, h3.ne', h4.ne']

variable {S : Type*} [TopologicalSpace S] {P : Set S} {F E : Type*}
  (T : PuncturedIdealTriangulation S P F E)

/-- The point of the surface with the position `u` along a common edge of two triangles and the
height `h` over the edge: for `0 ≤ h` it is a point of the triangle `p.1` over its side `p.2`, for
`h ≤ 0` a point of the triangle `q.1` over its side `q.2`, where the edge runs backwards. -/
noncomputable def flaps (p q : F × Fin 3) (u : I) (h : ℝ) : S :=
  open Classical in if 0 ≤ h then T.faceMap p.1 (flap p.2 u (projIcc 0 1 zero_le_one h))
  else T.faceMap q.1 (flap q.2 (σ u) (projIcc 0 1 zero_le_one (-h)))

/-- The edge runs backwards in the second triangle. -/
theorem faceMap_flap_zero {p q : F × Fin 3} (hpq : p ≠ q) (h : T.side p.1 p.2 = T.side q.1 q.2)
    (u : I) : T.faceMap p.1 (flap p.2 u 0) = T.faceMap q.1 (flap q.2 (σ u) 0) := by
  refine congrArg T.toHomeomorph (ClosedRealization.mk_eq_mk_of_glued ⟨p.2, q.2, hpq, h, ?_⟩)
  have ne : ∀ k : Fin 3, k ≠ k + 2 ∧ k + 1 ≠ k + 2 ∧ k + 1 ≠ k := by decide
  obtain ⟨h1, h2, h3⟩ := ne p.2
  obtain ⟨h4, h5, h6⟩ := ne q.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> change flap _ _ _ _ = _
  · simp [flap_apply]
  · simp [flap_apply]
  · change _ = flap _ _ _ _
    simp [flap_apply, h2, h3, h4]
  · change _ = flap _ _ _ _
    simp [flap_apply, h5, h6, h1]

/-- The map of the two coordinates to the surface is continuous. -/
theorem continuous_flaps {p q : F × Fin 3} (hpq : p ≠ q) (h : T.side p.1 p.2 = T.side q.1 q.2) :
    Continuous fun z : I × ℝ => flaps T p q z.1 z.2 := by
  refine Continuous.if_le ?_ ?_ continuous_const continuous_snd fun z hz => ?_
  · exact (T.continuous_faceMap _).comp ((continuous_flap _).comp
      (continuous_fst.prodMk ((continuous_projIcc (h := zero_le_one)).comp continuous_snd)))
  · exact (T.continuous_faceMap _).comp ((continuous_flap _).comp
      ((continuous_symm.comp continuous_fst).prodMk
        ((continuous_projIcc (h := zero_le_one)).comp continuous_snd.neg)))
  · rw [← hz, neg_zero, projIcc_left]
    exact faceMap_flap_zero T hpq h z.1

variable {T} in
/-- Points inside the triangles that tend to two different points of the triangles have different
images in the surface, near the ends. -/
theorem disjoint_map_faceMap {p q : F × stdSimplex ℝ (Fin 3)} (h : p ≠ q) :
    Disjoint (map (T.faceMap p.1) (𝓝[{x | ∀ i, 0 < x i}] p.2))
      (map (T.faceMap q.1) (𝓝[{x | ∀ i, 0 < x i}] q.2)) := by
  obtain ⟨f, x⟩ := p
  obtain ⟨g, y⟩ := q
  by_cases hfg : f = g
  · subst hfg
    obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation fun hxy : x = y => h (by rw [hxy])
    refine Filter.disjoint_iff.2 ⟨T.faceMap f '' (U ∩ {x | ∀ i, 0 < x i}), image_mem_map
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx)) self_mem_nhdsWithin),
      T.faceMap f '' (V ∩ {x | ∀ i, 0 < x i}), image_mem_map
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hy)) self_mem_nhdsWithin), ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨a, ⟨ha, ha0⟩, rfl⟩ ⟨b, ⟨hb, -⟩, hab⟩
    exact Set.disjoint_left.1 hUV ha ((eq_of_faceMap_eq ha0 hab.symm).2 ▸ hb)
  · refine Filter.disjoint_iff.2 ⟨T.faceMap f '' {x | ∀ i, 0 < x i}, image_mem_map
      self_mem_nhdsWithin, T.faceMap g '' {x | ∀ i, 0 < x i}, image_mem_map self_mem_nhdsWithin, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, -, hab⟩
    exact hfg (eq_of_faceMap_eq ha hab.symm).1

/-- The path with the position `u` along a common edge of two triangles and the height `h`. -/
noncomputable def flapsPath (T : PuncturedIdealTriangulation S P F E) {p q : F × Fin 3}
    (hpq : p ≠ q) (hs : T.side p.1 p.2 = T.side q.1 q.2) (u : C(I, I)) (h : C(I, ℝ)) : C(I, S) :=
  ⟨fun t => flaps T p q (u t) (h t),
    (continuous_flaps T hpq hs).comp (u.continuous.prodMk h.continuous)⟩

variable {T} {p q : F × Fin 3} (hpq : p ≠ q) (hs : T.side p.1 p.2 = T.side q.1 q.2)

/-- A point inside a triangle lies on no edge. -/
theorem notMem_openEdge {f : F} {x : stdSimplex ℝ (Fin 3)} (hx : ∀ i, 0 < x i) (e : E) :
    T.faceMap f x ∉ openEdge T e := by
  rintro ⟨g, k, -, y, hy, h⟩
  have := (eq_of_faceMap_eq hx h.symm).2
  exact (hx (k + 2)).ne' (this ▸ (hy _).2 rfl)

theorem symm_mem {u : I} (hu : u ∈ Ioo 0 1) : σ u ∈ Ioo 0 1 :=
  ⟨show (0 : ℝ) < 1 - u from sub_pos.2 hu.2, show (1 : ℝ) - u < 1 from sub_lt_self _ hu.1⟩

theorem projIcc_mem {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    projIcc (0 : ℝ) 1 zero_le_one h ∈ Ioo (0 : I) 1 := by
  rw [projIcc_of_mem _ ⟨h0.le, h1.le⟩]
  exact ⟨h0, h1⟩

/-- A point of the two triangles with a height less than `1` lies on an edge exactly when its height
is `0`. -/
theorem flaps_mem_iff {u : I} {h : ℝ} (hu : u ∈ Ioo 0 1) (hh : |h| < 1) :
    (∃ e, flaps T p q u h ∈ openEdge T e) ↔ h = 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hh
  constructor
  · rintro ⟨e, he⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h0 | h0
    · rw [flaps, if_neg h0.not_ge] at he
      exact notMem_openEdge (flap_pos _ (symm_mem hu)
        (projIcc_mem (neg_pos.2 h0) (by linarith))) e he
    · rw [flaps, if_pos h0.le] at he
      exact notMem_openEdge (flap_pos _ hu (projIcc_mem h0 h2)) e he
  · rintro rfl
    refine ⟨T.side p.1 p.2, p.1, p.2, rfl, flap p.2 u 0, flap_zero_eq_zero_iff _ hu, ?_⟩
    rw [flaps, if_pos le_rfl, projIcc_left]
    rfl

/-- Where the height tends to `0` from above, the path runs inside the first triangle. -/
theorem tendsto_flapsPath_pos {u : C(I, I)} {h : C(I, ℝ)} {t : I} (hu : u t ∈ Ioo 0 1)
    (h0 : h t = 0) {l : Filter I} (hl : l ≤ 𝓝 t) (hp : ∀ᶠ s in l, 0 < h s) :
    Tendsto (flapsPath T hpq hs u h) l
      (map (T.faceMap p.1) (𝓝[{x | ∀ i, 0 < x i}] flap p.2 (u t) 0)) := by
  have e1 : ∀ᶠ s in l, u s ∈ Ioo 0 1 :=
    hl (u.continuous.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hu))
  have e2 : ∀ᶠ s in l, h s < 1 :=
    hl (h.continuous.continuousAt.eventually_lt continuousAt_const (by rw [h0]; exact one_pos))
  have key : Tendsto (fun s => flap p.2 (u s) (projIcc 0 1 zero_le_one (h s))) l
      (𝓝[{x | ∀ i, 0 < x i}] flap p.2 (u t) 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun s => flap p.2 (u s) (projIcc 0 1 zero_le_one (h s)) :=
        (continuous_flap _).comp (u.continuous.prodMk
          ((continuous_projIcc (h := zero_le_one)).comp h.continuous))
      have h2 := (this.tendsto t).mono_left hl
      rwa [h0, projIcc_left] at h2
    · filter_upwards [e1, e2, hp] with s h1 h2 h3
      exact flap_pos _ h1 (projIcc_mem h3 h2)
  refine (tendsto_map.comp key).congr' ?_
  filter_upwards [hp] with s h3
  exact (if_pos h3.le).symm

/-- Where the height tends to `0` from below, the path runs inside the second triangle. -/
theorem tendsto_flapsPath_neg {u : C(I, I)} {h : C(I, ℝ)} {t : I} (hu : u t ∈ Ioo 0 1)
    (h0 : h t = 0) {l : Filter I} (hl : l ≤ 𝓝 t) (hp : ∀ᶠ s in l, h s < 0) :
    Tendsto (flapsPath T hpq hs u h) l
      (map (T.faceMap q.1) (𝓝[{x | ∀ i, 0 < x i}] flap q.2 (σ (u t)) 0)) := by
  refine (tendsto_flapsPath_pos hpq.symm hs.symm (u := ⟨fun s => σ (u s), by fun_prop⟩) (h := -h)
    (symm_mem hu) (by simp [h0]) hl (hp.mono fun s hs => neg_pos.2 hs)).congr' ?_
  filter_upwards [hp] with s h3
  change flaps T q p (σ (u s)) (-h s) = flaps T p q (u s) (h s)
  rw [flaps, if_pos (neg_pos.2 h3).le, flaps, if_neg h3.not_ge]

/-! ### A triangle with two sides glued -/

/-- The labels of the sides of a triangle with its sides `0` and `1` glued to each other. -/
def foldSide : Unit → Fin 3 → Fin 2 := fun _ => ![0, 0, 1]

/-- A triangle with two sides glued to each other: a disc with one marked point on its boundary and
one in its interior. -/
noncomputable def fold : PuncturedIdealTriangulation (ClosedRealization foldSide)
    (ClosedRealization.vertexSet foldSide) Unit (Fin 2) :=
  .ofSide foldSide (by decide) (by unfold SideLeTwo; decide)

/-- The middle of the unit interval. -/
noncomputable def half : I :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- The path over the midpoint of the fold with the height `h`. -/
noncomputable def foldPath (h : C(I, ℝ)) : C(I, ClosedRealization foldSide) :=
  flapsPath fold (p := ((), 0)) (q := ((), 1)) (by decide) rfl (.const I half) h

theorem half_mem : half ∈ Ioo 0 1 :=
  ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

/-- Where the height tends to `0` from above, the path runs to the midpoint of the side `0`. -/
theorem tendsto_foldPath {h : C(I, ℝ)} {t : I} (h0 : h t = 0) {l : Filter I} (hl : l ≤ 𝓝 t)
    (hp : ∀ᶠ s in l, 0 < h s) : Tendsto (foldPath h) l
      (map (fold.faceMap ()) (𝓝[{x | ∀ i, 0 < x i}] flap 0 half 0)) :=
  tendsto_flapsPath_pos _ _ half_mem h0 hl hp

theorem half_pos_le (t : I) : 0 ≤ (σ t : ℝ) / 2 :=
  div_nonneg (σ t).2.1 two_pos.le

theorem half_le (t : I) : (σ t : ℝ) / 2 ≤ 1 := by
  linarith [(σ t).2.2]

/-- The function `x sin (1 / x)` is continuous. -/
theorem continuous_mul_sin_inv : Continuous fun x : ℝ => x * Real.sin x⁻¹ := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, zero_mul]
    refine squeeze_zero_norm (fun x => ?_) tendsto_norm_zero
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
  · exact continuousAt_id.mul (Real.continuous_sin.continuousAt.comp (continuousAt_inv₀ hx))

/-- A path that swings to and fro over the fold on its way to a marked point. -/
noncomputable def swing : C(I, ClosedRealization foldSide) :=
  flapsPath fold (p := ((), 0)) (q := ((), 1)) (by decide) rfl
    ⟨fun t => ⟨(σ t : ℝ) / 2, half_pos_le _, half_le _⟩, by fun_prop⟩
    ⟨fun t => (σ t : ℝ) * Real.sin (σ t : ℝ)⁻¹ / 2, (continuous_mul_sin_inv.comp
      (continuous_subtype_val.comp continuous_symm)).div_const 2⟩

end Published2.IdealTriangulation

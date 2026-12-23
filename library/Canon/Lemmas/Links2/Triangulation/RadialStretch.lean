/-
Moving the points of a tetrahedron along the rays from its corners.
-/
import Canon.Lemmas.Links2.Triangulation.TruncatedGluing
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff

/-!
# Radial maps of a tetrahedron

The points near a corner of a tetrahedron are moved along the rays from this corner, so that the
truncation triangle at the corner shrinks to the corner. The other points are fixed. The face
pairings respect these maps.
-/

open Set

namespace Published2.Triangulation

open Classical in
/-- The map that moves a point near a corner `k` with `T k` on the ray from this corner: its
distance from the corner is multiplied by `ρ s`, where `s` is its barycentric coordinate at the
corner. -/
noncomputable def radial (ρ : ℝ → ℝ) (T : Fin 4 → Prop) (x : Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  (∏ k, if T k then ρ (x k) else 1) * x j + (1 - if T j then ρ (x j) else 1)

/-- The factor by which the distance from a truncated corner is multiplied when the truncation
triangle is shrunk to the corner. -/
noncomputable def stretchFactor (s : ℝ) : ℝ :=
  (2 - 3 * max s (1 / 2)) / (1 - max s (1 / 2))

/-- The factor of the inverse map. -/
noncomputable def shrinkFactor (s : ℝ) : ℝ :=
  (2 - max s (1 / 2)) / (3 * (1 - max s (1 / 2)))

theorem stretchFactor_of_le {s : ℝ} (h : s ≤ 1 / 2) : stretchFactor s = 1 := by
  rw [stretchFactor, max_eq_right h]
  norm_num

theorem shrinkFactor_of_le {s : ℝ} (h : s ≤ 1 / 2) : shrinkFactor s = 1 := by
  rw [shrinkFactor, max_eq_right h]
  norm_num

variable {ρ : ℝ → ℝ} {T : Fin 4 → Prop} {x : Fin 4 → ℝ}

/-- Points far from the corners are fixed. -/
theorem radial_of_le (hρ : ∀ s ≤ 1 / 2, ρ s = 1) (h : ∀ k, T k → x k ≤ 1 / 2) :
    radial ρ T x = x := by
  classical
  have h1 (k : Fin 4) : (if T k then ρ (x k) else 1) = 1 := by
    split_ifs with hk
    exacts [hρ _ (h k hk), rfl]
  funext j
  rw [radial, Finset.prod_congr rfl fun k _ => h1 k, h1, Finset.prod_const_one]
  ring

/-- In a simplex only one coordinate is greater than a half. -/
theorem le_half_of_mem_stdSimplex (hx : x ∈ stdSimplex ℝ (Fin 4)) {k i : Fin 4} (h : 1 / 2 ≤ x k)
    (hi : i ≠ k) : x i ≤ 1 / 2 := by
  have := Finset.add_le_sum (f := x) (fun j _ => hx.1 j) (Finset.mem_univ i) (Finset.mem_univ k) hi
  rw [hx.2] at this
  linarith

/-- Points near a corner move on the ray from this corner. -/
theorem radial_of_ge (hρ : ∀ s ≤ 1 / 2, ρ s = 1) (hx : x ∈ stdSimplex ℝ (Fin 4)) {k : Fin 4}
    (hk : T k) (h : 1 / 2 ≤ x k) (j : Fin 4) :
    radial ρ T x j = ρ (x k) * x j + if j = k then 1 - ρ (x k) else 0 := by
  classical
  have h1 (i : Fin 4) (hi : i ≠ k) : (if T i then ρ (x i) else 1) = 1 := by
    split_ifs
    exacts [hρ _ (le_half_of_mem_stdSimplex hx h hi), rfl]
  rw [radial, Finset.prod_eq_single k (fun i _ hi => h1 i hi) (by simp), if_pos hk]
  by_cases hj : j = k
  · rw [if_pos hj, hj, if_pos hk]
  · rw [if_neg hj, h1 j hj, sub_self]

/-- The image of a point of the simplex is in the simplex. -/
theorem radial_mem (hρ : ∀ s ≤ 1 / 2, ρ s = 1) (hx : x ∈ stdSimplex ℝ (Fin 4))
    (h : ∀ k, T k → 0 ≤ ρ (x k) ∧ ρ (x k) * (1 - x k) ≤ 1) :
    radial ρ T x ∈ stdSimplex ℝ (Fin 4) := by
  by_cases hb : ∃ k, T k ∧ 1 / 2 ≤ x k
  · obtain ⟨k, hk, hxk⟩ := hb
    obtain ⟨h0, h1⟩ := h k hk
    refine ⟨fun j => ?_, ?_⟩
    · rw [radial_of_ge hρ hx hk hxk]
      split_ifs with hj
      · rw [hj]
        linarith
      · exact add_nonneg (mul_nonneg h0 (hx.1 j)) le_rfl
    · simp only [radial_of_ge hρ hx hk hxk]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ k)]
      ring
  · push Not at hb
    rw [radial_of_le hρ fun k hk => (hb k hk).le]
    exact hx

/-- The radial maps keep the faces. -/
theorem radial_apply_of_eq_zero (hρ : ρ 0 = 1) {a : Fin 4} (ha : x a = 0) : radial ρ T x a = 0 := by
  rw [radial, ha, hρ]
  simp

/-- The face pairings respect the radial maps. -/
theorem radial_comp {T' : Fin 4 → Prop} {y : Fin 4 → ℝ} (hρ : ρ 0 = 1) (σ : Equiv.Perm (Fin 4))
    {a : Fin 4} (ha : x a = 0) (hT : ∀ k, k ≠ a → (T k ↔ T' (σ k))) (h : ∀ k, y (σ k) = x k)
    (k : Fin 4) : radial ρ T' y (σ k) = radial ρ T x k := by
  classical
  have h1 (i : Fin 4) : (if T' (σ i) then ρ (y (σ i)) else 1) = if T i then ρ (x i) else 1 := by
    rw [h]
    by_cases hi : i = a
    · rw [hi, ha, hρ]
      simp
    · exact if_congr (hT i hi).symm rfl rfl
  rw [radial, radial, h1, h, ← Equiv.prod_comp σ, Finset.prod_congr rfl fun i _ => h1 i]

theorem stretchFactor_of_ge {s : ℝ} (h : 1 / 2 ≤ s) : stretchFactor s = (2 - 3 * s) / (1 - s) := by
  rw [stretchFactor, max_eq_left h]

theorem shrinkFactor_of_ge {s : ℝ} (h : 1 / 2 ≤ s) :
    shrinkFactor s = (2 - s) / (3 * (1 - s)) := by
  rw [shrinkFactor, max_eq_left h]

/-- The stretched point is in the simplex. -/
theorem radial_stretchFactor_mem (hx : x ∈ truncatedTetrahedron T) :
    radial stretchFactor T x ∈ stdSimplex ℝ (Fin 4) := by
  refine radial_mem (fun _ => stretchFactor_of_le) hx.1 fun k hk => ?_
  have h0 := hx.1.1 k
  have h1 := hx.2 k hk
  rcases le_total (x k) (1 / 2) with h | h
  · rw [stretchFactor_of_le h]
    exact ⟨zero_le_one, by linarith⟩
  · have h2 : 0 < 1 - x k := by linarith
    rw [stretchFactor_of_ge h, div_mul_cancel₀ _ h2.ne']
    exact ⟨div_nonneg (by linarith) h2.le, by linarith⟩

/-- The shrunk point is in the simplex. -/
theorem radial_shrinkFactor_mem (hx : x ∈ stdSimplex ℝ (Fin 4)) (h : ∀ k, T k → x k < 1) :
    radial shrinkFactor T x ∈ stdSimplex ℝ (Fin 4) := by
  refine radial_mem (fun _ => shrinkFactor_of_le) hx fun k hk => ?_
  have h0 := hx.1 k
  have h1 := h k hk
  rcases le_total (x k) (1 / 2) with h | h
  · rw [shrinkFactor_of_le h]
    exact ⟨zero_le_one, by linarith⟩
  · have h2 : 0 < 1 - x k := by linarith
    rw [shrinkFactor_of_ge h, div_mul_eq_mul_div, div_le_one (by positivity)]
    exact ⟨div_nonneg (by linarith) (by positivity), by nlinarith⟩

/-- Shrinking and stretching back. -/
theorem stretch_shrink (hx : x ∈ stdSimplex ℝ (Fin 4)) (h : ∀ k, T k → x k < 1) :
    (∀ k, T k → radial shrinkFactor T x k < 2 / 3) ∧
      radial stretchFactor T (radial shrinkFactor T x) = x := by
  have hy := radial_shrinkFactor_mem hx h
  by_cases hb : ∃ k, T k ∧ 1 / 2 ≤ x k
  · obtain ⟨k, hk, hxk⟩ := hb
    have h1 := h k hk
    have h2 : 1 - x k ≠ 0 := by linarith
    have h3 : 2 - x k ≠ 0 := by linarith
    have hr := radial_of_ge (fun _ => shrinkFactor_of_le) hx hk hxk
    have hyk : radial shrinkFactor T x k = (1 + x k) / 3 := by
      rw [hr, if_pos rfl, shrinkFactor_of_ge hxk]
      field_simp
      ring
    have hyk2 : 1 / 2 ≤ radial shrinkFactor T x k := by rw [hyk]; linarith
    refine ⟨fun i _ => ?_, funext fun j => ?_⟩
    · by_cases hi : i = k
      · rw [hi, hyk]
        linarith
      · linarith [le_half_of_mem_stdSimplex hy hyk2 hi]
    · have hρ : stretchFactor ((1 + x k) / 3) * shrinkFactor (x k) = 1 := by
        rw [stretchFactor_of_ge (by linarith), shrinkFactor_of_ge hxk]
        rw [show 1 - (1 + x k) / 3 = (2 - x k) / 3 by ring]
        field_simp
        ring
      rw [radial_of_ge (fun _ => stretchFactor_of_le) hy hk hyk2, hyk, hr]
      split_ifs with hj
      · rw [hj]
        linear_combination (x k - 1) * hρ
      · linear_combination x j * hρ
  · push Not at hb
    rw [radial_of_le (fun _ => shrinkFactor_of_le) fun k hk => (hb k hk).le]
    exact ⟨fun k hk => by linarith [hb k hk],
      radial_of_le (fun _ => stretchFactor_of_le) fun k hk => (hb k hk).le⟩

/-- Stretching and shrinking back. -/
theorem shrink_stretch (hx : x ∈ truncatedTetrahedron T) (h : ∀ k, T k → x k < 2 / 3) :
    (∀ k, T k → radial stretchFactor T x k < 1) ∧
      radial shrinkFactor T (radial stretchFactor T x) = x := by
  have hy := radial_stretchFactor_mem hx
  by_cases hb : ∃ k, T k ∧ 1 / 2 ≤ x k
  · obtain ⟨k, hk, hxk⟩ := hb
    have h1 := h k hk
    have h2 : 1 - x k ≠ 0 := by linarith
    have h3 : 2 - 3 * x k ≠ 0 := by linarith
    have hr := radial_of_ge (fun _ => stretchFactor_of_le) hx.1 hk hxk
    have hyk : radial stretchFactor T x k = 3 * x k - 1 := by
      rw [hr, if_pos rfl, stretchFactor_of_ge hxk]
      field_simp
      ring
    have hyk2 : 1 / 2 ≤ radial stretchFactor T x k := by rw [hyk]; linarith
    refine ⟨fun i _ => ?_, funext fun j => ?_⟩
    · by_cases hi : i = k
      · rw [hi, hyk]
        linarith
      · linarith [le_half_of_mem_stdSimplex hy hyk2 hi]
    · have hρ : shrinkFactor (3 * x k - 1) * stretchFactor (x k) = 1 := by
        rw [shrinkFactor_of_ge (by linarith), stretchFactor_of_ge hxk]
        have h4 : 1 - (3 * x k - 1) ≠ 0 := by linarith
        field_simp
        ring
      rw [radial_of_ge (fun _ => shrinkFactor_of_le) hy hk hyk2, hyk, hr]
      split_ifs with hj
      · rw [hj]
        linear_combination (x k - 1) * hρ
      · linear_combination x j * hρ
  · push Not at hb
    rw [radial_of_le (fun _ => stretchFactor_of_le) fun k hk => (hb k hk).le]
    exact ⟨fun k hk => by linarith [hb k hk],
      radial_of_le (fun _ => shrinkFactor_of_le) fun k hk => (hb k hk).le⟩

/-- Stretching is continuous on the truncated tetrahedron. -/
theorem continuous_radial_stretchFactor :
    Continuous fun x : truncatedTetrahedron T => radial stretchFactor T x.1 := by
  classical
  have hx (k : Fin 4) : Continuous fun x : truncatedTetrahedron T => x.1 k :=
    (continuous_apply k).comp continuous_subtype_val
  have h (k : Fin 4) :
      Continuous fun x : truncatedTetrahedron T => if T k then stretchFactor (x.1 k) else 1 := by
    by_cases hk : T k
    · simp only [if_pos hk, stretchFactor]
      have hm := (hx k).max (continuous_const (y := (1 / 2 : ℝ)))
      refine (continuous_const.sub (continuous_const.mul hm)).div (continuous_const.sub hm)
        fun x => sub_ne_zero.2 (ne_of_gt ?_)
      exact max_lt ((x.2.2 k hk).trans_lt (by norm_num)) (by norm_num)
    · simpa only [if_neg hk] using continuous_const
  exact continuous_pi fun j =>
    ((continuous_finsetProd _ fun k _ => h k).mul (hx j)).add (continuous_const.sub (h j))

variable {G : TruncatedTetrahedralGluing}

/-- A point of the complex glued from whole tetrahedra is an ideal vertex exactly when it is a
truncated corner in one of the tetrahedra that contain it, and hence in all. -/
theorem isIdealVertex_mk_iff {x : Σ _ : G.ι, stdSimplex ℝ (Fin 4)} :
    IsIdealVertex G (Quot.mk _ x) ↔ ∃ k, G.truncated x.1 k ∧ (x.2 : Fin 4 → ℝ) k = 1 := by
  have hrel : ∀ x y : Σ _ : G.ι, stdSimplex ℝ (Fin 4), G.toTetrahedralGluing.Glued x y →
      (∃ k, G.truncated x.1 k ∧ (x.2 : Fin 4 → ℝ) k = 1) =
        ∃ k, G.truncated y.1 k ∧ (y.2 : Fin 4 → ℝ) k = 1 := by
    rintro ⟨t, x⟩ ⟨t', y⟩ ⟨a, ha, rfl, hxy⟩
    refine propext ⟨fun ⟨k, hk, hx⟩ => ?_, fun ⟨k, hk, hy⟩ => ?_⟩
    · have h : k ≠ a := fun h => by
        subst h
        exact zero_ne_one (ha.symm.trans hx)
      exact ⟨_, (G.truncated_glue (t, a) k h).1 hk, (hxy k).trans hx⟩
    · obtain ⟨k, rfl⟩ := (G.toTetrahedralGluing.vertexMap (t, a)).surjective k
      have hx := (hxy k).symm.trans hy
      have h : k ≠ a := fun h => by
        subst h
        exact zero_ne_one (ha.symm.trans hx)
      exact ⟨k, (G.truncated_glue (t, a) k h).2 hk, hx⟩
  constructor
  · rintro ⟨t, a, h, e⟩
    exact (iff_of_eq (congrArg (Quot.lift _ hrel) e)).1 ⟨a, h, Pi.single_eq_same a 1⟩
  · rintro ⟨k, hk, hx⟩
    refine ⟨x.1, k, hk, congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)))⟩
    funext j
    by_cases hj : j = k
    · subst hj
      exact (Pi.single_eq_same j 1).trans hx.symm
    · have h2 := Finset.add_le_sum (f := x.2.1) (fun i _ => x.2.2.1 i)
        (Finset.mem_univ j) (Finset.mem_univ k) hj
      rw [x.2.2.2, show x.2.1 k = 1 from hx] at h2
      exact (Pi.single_eq_of_ne hj 1).trans (le_antisymm (x.2.2.1 j) (by linarith))

variable (G) in
/-- The point of the whole tetrahedron to which a point of the truncated tetrahedron moves when the
truncation triangles are shrunk to the corners. -/
noncomputable def stretchPoint (p : G.Pieces) : Σ _ : G.ι, stdSimplex ℝ (Fin 4) :=
  ⟨p.1, radial stretchFactor (G.truncated p.1) p.2.1, radial_stretchFactor_mem p.2.2⟩

/-- The face pairings respect the stretching. -/
theorem glued_stretchPoint {p q : G.Pieces} (h : G.rel p q) :
    G.toTetrahedralGluing.Glued (stretchPoint G p) (stretchPoint G q) := by
  obtain ⟨t, x⟩ := p
  obtain ⟨t', y⟩ := q
  obtain ⟨a, ha, rfl, hxy⟩ := h
  exact ⟨a, radial_apply_of_eq_zero (stretchFactor_of_le (by norm_num)) ha, rfl,
    radial_comp (stretchFactor_of_le (by norm_num)) _ ha (G.truncated_glue (t, a)) hxy⟩

variable (G) in
/-- The map from the space glued from truncated tetrahedra onto the complex glued from whole ones
that shrinks the truncation triangles to the ideal vertices. -/
noncomputable def stretch : GluedSpace G → G.toTetrahedralGluing.space :=
  Quot.map (stretchPoint G) fun _ _ => glued_stretchPoint

variable (G) in
theorem continuous_stretch : Continuous (stretch G) :=
  (GluedSpace.isQuotientMap_mk G).continuous_iff.2 <| continuous_quot_mk.comp <|
    continuous_sigma fun _ => continuous_sigmaMk.comp (continuous_radial_stretchFactor.subtype_mk _)

/-- The stretching maps exactly the truncation triangles to ideal vertices. -/
theorem isIdealVertex_stretch_iff (x : GluedSpace G) :
    IsIdealVertex G (stretch G x) ↔ x ∈ truncationTriangles G := by
  obtain ⟨p, rfl⟩ := GluedSpace.mk_surjective G x
  rw [mk_mem_truncationTriangles_iff]
  refine isIdealVertex_mk_iff.trans ⟨fun ⟨k, hk, h⟩ => ?_, fun ⟨k, hk, h⟩ => ⟨k, hk, ?_⟩⟩
  · by_contra hp
    have h1 (i : Fin 4) (hi : G.truncated p.1 i) : p.2.1 i < 2 / 3 :=
      lt_of_le_of_ne (p.2.2.2 i hi) fun e => hp ⟨i, hi, e⟩
    exact ((shrink_stretch p.2.2 h1).1 k hk).ne h
  · refine (radial_of_ge (fun _ => stretchFactor_of_le) p.2.2.1 hk (by rw [h]; norm_num) k).trans ?_
    rw [h, if_pos rfl, stretchFactor_of_ge (by norm_num)]
    norm_num

/-- The point of the truncated tetrahedron that moves to a point of the whole one. -/
noncomputable def shrinkPoint (z : Σ _ : G.ι, stdSimplex ℝ (Fin 4))
    (h : ∀ k, G.truncated z.1 k → z.2.1 k < 1) : G.Pieces :=
  ⟨z.1, radial shrinkFactor (G.truncated z.1) z.2.1, radial_shrinkFactor_mem z.2.2 h,
    fun k hk => ((stretch_shrink z.2.2 h).1 k hk).le⟩

open Classical in
/-- The stretching maps the points outside the truncation triangles bijectively to the points of the
complex that are not ideal vertices. -/
theorem bijOn_stretch :
    BijOn (stretch G) (truncationTriangles G)ᶜ {x | ¬IsIdealVertex G x} := by
  refine ⟨fun x hx h => hx ((isIdealVertex_stretch_iff x).1 h), ?_, ?_⟩
  · let F (z : Σ _ : G.ι, stdSimplex ℝ (Fin 4)) : Option (GluedSpace G) :=
      if h : ∀ k, G.truncated z.1 k → z.2.1 k < 1 then some (GluedSpace.mk G (shrinkPoint z h))
      else none
    have hF (z w) (h : G.toTetrahedralGluing.Glued z w) : F z = F w := by
      obtain ⟨t, z⟩ := z
      obtain ⟨t', w⟩ := w
      obtain ⟨a, ha, rfl, hzw⟩ := h
      have hT := G.truncated_glue (t, a)
      have hiff : (∀ k, G.truncated t k → z.1 k < 1) ↔
          ∀ k, G.truncated (G.toTetrahedralGluing.partner (t, a)).1 k → w.1 k < 1 := by
        refine (forall_congr' fun k => ?_).trans
          (G.toTetrahedralGluing.vertexMap (t, a)).forall_congr_right
        rw [show w.1 (G.toTetrahedralGluing.vertexMap (t, a) k) = z.1 k from hzw k]
        by_cases hk : k = a
        · rw [hk, show z.1 a = 0 from ha]
          simp
        · exact imp_congr_left (hT k hk)
      by_cases h : ∀ k, G.truncated t k → z.1 k < 1
      · have h1 : F ⟨t, z⟩ = _ := dif_pos h
        have h2 : F ⟨_, w⟩ = _ := dif_pos (hiff.1 h)
        refine h1.trans (Eq.trans (congrArg some (GluedSpace.mk_eq_mk G ?_)) h2.symm)
        exact ⟨a, radial_apply_of_eq_zero (shrinkFactor_of_le (by norm_num)) ha, rfl,
            radial_comp (shrinkFactor_of_le (by norm_num)) _ ha hT hzw⟩
      · have h1 : F ⟨t, z⟩ = _ := dif_neg h
        have h2 : F ⟨_, w⟩ = _ := dif_neg (mt hiff.2 h)
        exact h1.trans h2.symm
    have hmk (p : G.Pieces) (hp : p ∉ G.truncationTriangles) :
        F (stretchPoint G p) = some (GluedSpace.mk G p) := by
      have h1 (i : Fin 4) (hi : G.truncated p.1 i) : p.2.1 i < 2 / 3 :=
        lt_of_le_of_ne (p.2.2.2 i hi) fun e => hp ⟨i, hi, e⟩
      have h2 := shrink_stretch p.2.2 h1
      refine (dif_pos h2.1).trans (congrArg (fun q => some (GluedSpace.mk G q))
        (Sigma.ext rfl (heq_of_eq (Subtype.ext h2.2))))
    intro x hx y hy e
    obtain ⟨p, rfl⟩ := GluedSpace.mk_surjective G x
    obtain ⟨q, rfl⟩ := GluedSpace.mk_surjective G y
    rw [mem_compl_iff, mk_mem_truncationTriangles_iff] at hx hy
    exact Option.some.inj ((hmk p hx).symm.trans ((congrArg (Quot.lift F hF) e).trans (hmk q hy)))
  · rintro ⟨z⟩ hz
    have h (k : Fin 4) (hk : G.truncated z.1 k) : z.2.1 k < 1 := by
      refine lt_of_le_of_ne (z.2.2.2 ▸ Finset.single_le_sum (fun i _ => z.2.2.1 i)
        (Finset.mem_univ k)) fun e => hz (isIdealVertex_mk_iff.2 ⟨k, hk, e⟩)
    have h1 := stretch_shrink z.2.2 h
    refine ⟨GluedSpace.mk G (shrinkPoint z h), fun ht => ?_, congrArg (Quot.mk _)
      (Sigma.ext rfl (heq_of_eq (Subtype.ext h1.2)))⟩
    obtain ⟨k, hk, e⟩ := mk_mem_truncationTriangles_iff.1 ht
    exact (h1.1 k hk).ne e

/-- The stretching is a closed map. -/
theorem isClosedMap_stretch : IsClosedMap (stretch G) := by
  have := G.finite
  have := G.toTetrahedralGluing.t2Space_space
  have (t : G.ι) : CompactSpace (truncatedTetrahedron (G.truncated t)) := by
    refine isCompact_iff_compactSpace.1
      ((isCompact_stdSimplex ℝ (Fin 4)).of_isClosed_subset ?_ fun _ h => h.1)
    simp only [truncatedTetrahedron, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_stdSimplex ℝ (Fin 4)).inter (isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply k) continuous_const)
  have : CompactSpace (GluedSpace G) := Quot.compactSpace
  exact (continuous_stretch G).isClosedMap

end Published2.Triangulation

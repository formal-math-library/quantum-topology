/-
The height behind the chain mail of a triangulation in the proofs is the official one.
-/
import Canon.Lemmas.Links2.ChainMail.Height
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Regions

/-!
# The height over the dual graph

The proofs describe the part of a triangulated 3-manifold below a height and the part above it by
inequalities between barycentric coordinates.  They are the parts below and above the official
height.  The rings round the edges are the official attaching curves and the rings in the triangles
are the official meridians.

## Main results

* `Published2.Links.ChainMail.mem_lowSet_iff`, `Published2.Links.ChainMail.mem_highSet_iff`
* `Published2.Links.ChainMail.edgeRing_eq`, `Published2.Links.ChainMail.triangleRing_eq`
-/

open Canon.ChainMail Published2.BarycentricSubdivision Published2.ChainMail Set

namespace Published2.Links.ChainMail

variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}
  {x : K.stdRealization} {c : Finset V →₀ ℝ}

/-- The coordinates of a point are greater at the vertices of a face of positive weight than at the
others. -/
theorem apply_lt_of_weight_ne_zero (h : IsCoordinates K.toPreAbstractSimplicialComplex
    (Finsupp.equivFunOnFinite.symm x.1) c) {s : Finset V} (hs : c s ≠ 0) {a b : V} (ha : a ∈ s)
    (hb : b ∉ s) : x.1 b < x.1 a := by
  have hpos : ∀ t : Finset V, 0 ≤ c t / t.card := fun t =>
    div_nonneg (h.nonneg t) (Nat.cast_nonneg _)
  have hb' := h.apply_eq b
  have ha' := h.apply_eq a
  rw [Finsupp.equivFunOnFinite_symm_apply_apply] at ha' hb'
  rw [ha', hb']
  refine Finset.sum_lt_sum_of_subset (i := s) (fun t ht => ?_) ?_ ?_ ?_ fun t _ _ => hpos t
  · obtain ⟨ht, hbt⟩ := Finset.mem_filter.1 ht
    refine Finset.mem_filter.2 ⟨ht, ?_⟩
    rcases h.support_mem.2.2.total ht (Finsupp.mem_support_iff.2 hs) with h1 | h1
    · exact absurd (h1 hbt) hb
    · exact h1 ha
  · exact Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hs, ha⟩
  · exact fun h' => hb (Finset.mem_filter.1 h').2
  · exact div_pos (lt_of_le_of_ne (h.nonneg s) hs.symm)
      (by exact_mod_cast Finset.card_pos.2 ⟨a, ha⟩)

/-- A combination of three coordinates of a point in terms of its weights. -/
theorem apply_add_sub_eq_sum (h : IsCoordinates K.toPreAbstractSimplicialComplex
    (Finsupp.equivFunOnFinite.symm x.1) c) (u v w : V) : x.1 v + x.1 w - 2 * x.1 u =
      ∑ s ∈ c.support, c s / s.card * ((if v ∈ s then 1 else 0) + (if w ∈ s then 1 else 0) -
        2 * if u ∈ s then 1 else 0) := by
  have key : ∀ a, x.1 a = ∑ s ∈ c.support, c s / s.card * if a ∈ s then 1 else 0 := fun a => by
    have ha := h.apply_eq a
    rw [Finsupp.equivFunOnFinite_symm_apply_apply] at ha
    rw [ha, Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
  rw [key u, key v, key w, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

omit [DecidableEq V] in
/-- The height as a sum over the faces with a weight. -/
theorem height_eq_sum (h : IsCoordinates K.toPreAbstractSimplicialComplex
    (Finsupp.equivFunOnFinite.symm x.1) c) :
    height K x = ∑ s ∈ c.support, if s.card ≤ 2 then c s else 0 := by
  rw [height_of_isCoordinates h, Finset.sum_filter]
  exact (Finset.sum_subset (Finset.subset_univ _) fun s _ hs => by
    simp [Finsupp.notMem_support_iff.1 hs]).symm

omit [Fintype V] in
/-- The share of a face inside the edge `{v, w}` is its whole weight. -/
theorem share_eq_of_subset {s : Finset V} {u v w : V} (hvw : v ≠ w) (hv : u ≠ v) (hw : u ≠ w)
    (hs : s ⊆ {v, w}) (hne : s.Nonempty) (a : ℝ) : a / s.card *
      ((if v ∈ s then 1 else 0) + (if w ∈ s then 1 else 0) - 2 * if u ∈ s then 1 else 0) = a := by
  have hu : u ∉ s := fun hu => by simpa [hv, hw] using hs hu
  have h1 : ((if v ∈ s then 1 else 0) + if w ∈ s then 1 else 0 : ℝ) = s.card := by
    have h2 : s = ({v, w} : Finset V).filter (· ∈ s) := by
      ext y
      simp only [Finset.mem_filter]
      exact ⟨fun hy => ⟨hs hy, hy⟩, fun hy => hy.2⟩
    conv_rhs => rw [h2, Finset.card_filter, Finset.sum_pair hvw]
    push_cast
    rfl
  rw [h1, if_neg hu, mul_zero, sub_zero, div_mul_cancel₀]
  exact_mod_cast hne.card_pos.ne'

/-- If every face with a weight contains the vertex `u` or lies in the edge `{v, w}`, then the
coordinates at `v` and `w` exceed twice that at `u` by the height at most. -/
theorem apply_add_le_height (h : IsCoordinates K.toPreAbstractSimplicialComplex
    (Finsupp.equivFunOnFinite.symm x.1) c) {u v w : V} (hvw : v ≠ w) (hv : u ≠ v) (hw : u ≠ w)
    (hc : ∀ s, c s ≠ 0 → s ⊆ {v, w} ∨ u ∈ s) : x.1 v + x.1 w ≤ height K x + 2 * x.1 u := by
  rw [← sub_le_iff_le_add, apply_add_sub_eq_sum h, height_eq_sum h]
  refine Finset.sum_le_sum fun s hs => ?_
  have hne : s.Nonempty := (K.isRelLowerSet_faces (h.support_mem.2.1 s hs)).1
  rcases hc s (Finsupp.mem_support_iff.1 hs) with h1 | h1
  · rw [share_eq_of_subset hvw hv hw h1 hne,
      if_pos ((Finset.card_le_card h1).trans Finset.card_le_two)]
  · refine (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (h.nonneg s) (Nat.cast_nonneg _))
      ?_).trans ?_
    · rw [if_pos h1]
      split_ifs <;> norm_num
    · split_ifs
      exacts [h.nonneg s, le_rfl]

/-- If every face with a weight contains the edge `{v, w}` or lies in it, then the coordinates at
`v` and `w` exceed twice that at any other vertex by the height at least. -/
theorem height_le_apply_add (h : IsCoordinates K.toPreAbstractSimplicialComplex
    (Finsupp.equivFunOnFinite.symm x.1) c) {u v w : V} (hvw : v ≠ w) (hv : u ≠ v) (hw : u ≠ w)
    (hc : ∀ s, c s ≠ 0 → s ⊆ {v, w} ∨ {v, w} ⊆ s) : height K x + 2 * x.1 u ≤ x.1 v + x.1 w := by
  rw [← le_sub_iff_add_le, apply_add_sub_eq_sum h, height_eq_sum h]
  refine Finset.sum_le_sum fun s hs => ?_
  have hne : s.Nonempty := (K.isRelLowerSet_faces (h.support_mem.2.1 s hs)).1
  by_cases h1 : s ⊆ {v, w}
  · rw [share_eq_of_subset hvw hv hw h1 hne,
      if_pos ((Finset.card_le_card h1).trans Finset.card_le_two)]
  · have h2 := (hc s (Finsupp.mem_support_iff.1 hs)).resolve_left h1
    have h3 : ¬ s.card ≤ 2 := fun h3 => h1 (Finset.eq_of_subset_of_card_le h2
      (h3.trans (Finset.card_pair hvw).ge)).ge
    rw [if_neg h3, if_pos (h2 (Finset.mem_insert_self v {w})),
      if_pos (h2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))]
    refine mul_nonneg (div_nonneg (h.nonneg s) (Nat.cast_nonneg _)) ?_
    split_ifs <;> norm_num

/-- Beside any two vertices there is a third one whose coordinate makes up for theirs up to the
height. -/
theorem exists_apply_add_le_height (x : K.stdRealization) {v w : V} (hvw : v ≠ w)
    (h3 : ({v, w}ᶜ : Finset V).Nonempty) :
    ∃ u, u ≠ v ∧ u ≠ w ∧ x.1 v + x.1 w ≤ height K x + 2 * x.1 u := by
  obtain ⟨c, h⟩ := exists_isCoordinates x
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image _ x.1 h3
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hu hmax
  refine ⟨u, hu.1, hu.2, apply_add_le_height h hvw hu.1 hu.2 fun s hs => ?_⟩
  by_contra hc
  obtain ⟨h1, h2⟩ := not_or.1 hc
  refine h1 fun a ha => ?_
  by_contra h3
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3
  exact (hmax a h3).not_gt (apply_lt_of_weight_ne_zero h hs ha h2)

/-- The two vertices with the greatest coordinates outweigh all others by the height. -/
theorem exists_height_le_apply_add [Nontrivial V] (x : K.stdRealization) :
    ∃ v w, v ≠ w ∧ ∀ u, u ≠ v → u ≠ w → height K x + 2 * x.1 u ≤ x.1 v + x.1 w := by
  obtain ⟨c, h⟩ := exists_isCoordinates x
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ x.1 Finset.univ_nonempty
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image (Finset.univ.erase v) x.1 <| by
    obtain ⟨w, hw⟩ := exists_ne v
    exact ⟨w, Finset.mem_erase.2 ⟨hw, Finset.mem_univ w⟩⟩
  have hvw : v ≠ w := (Finset.ne_of_mem_erase hw).symm
  refine ⟨v, w, hvw, fun u huv huw => height_le_apply_add h hvw huv huw fun s hs => ?_⟩
  have hne : s.Nonempty := (K.isRelLowerSet_faces
    (h.support_mem.2.1 s (Finsupp.mem_support_iff.2 hs))).1
  have hvs : v ∈ s := by
    by_contra hvs
    obtain ⟨a, ha⟩ := hne
    exact (hv a (Finset.mem_univ a)).not_gt (apply_lt_of_weight_ne_zero h hs ha hvs)
  by_cases hws : w ∈ s
  · exact Or.inr (Finset.insert_subset hvs (Finset.singleton_subset_iff.2 hws))
  · refine Or.inl fun a ha => ?_
    by_contra h3
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3
    exact (hmax a (Finset.mem_erase.2 ⟨h3.1, Finset.mem_univ a⟩)).not_gt
      (apply_lt_of_weight_ne_zero h hs ha hws)

omit [DecidableEq V] in
/-- The height is one at a point all of whose faces with a weight have at most two vertices. -/
theorem height_eq_one_of_card_le (h2 : Fintype.card V ≤ 2) (x : K.stdRealization) :
    height K x = 1 := by
  obtain ⟨c, h⟩ := exists_isCoordinates x
  rw [height_eq_sum h, ← h.sum_eq_one]
  exact Finset.sum_congr rfl fun s _ => if_pos ((Finset.card_le_univ s).trans h2)

variable {W : Type*} [DecidableEq W] [Fintype W] [Nontrivial W]
  {T : Canon.OrientedSingularManifold W}

/-- **The part below a height.**  In every triangulated singular 3-manifold with more than one
vertex the set of the points of height at most `c < 1` in the proofs is that of the official
height. -/
theorem mem_lowSet_iff {a : ℝ} (ha : a < 1) (x : Space T) :
    x ∈ lowSet T a ↔ height T.toAbstractSimplicialComplex x ≤ a := by
  constructor
  · intro hx
    obtain ⟨v, w, hvw, h⟩ := exists_height_le_apply_add (K := T.toAbstractSimplicialComplex) x
    obtain ⟨u, huv, huw, hu⟩ := hx v w hvw
    linarith [h u huv huw]
  · intro hx v w hvw
    have h3 : ({v, w}ᶜ : Finset W).Nonempty := by
      by_contra h3
      rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h3
      have h2 : Fintype.card W ≤ 2 := by
        rw [← Finset.card_univ, ← h3]
        exact Finset.card_le_two
      exact (hx.trans_lt ha).ne (height_eq_one_of_card_le h2 x)
    obtain ⟨u, huv, huw, hu⟩ := exists_apply_add_le_height (K := T.toAbstractSimplicialComplex) x
      hvw h3
    exact ⟨u, huv, huw, hu.trans (by linarith)⟩

/-- **The part above a height.**  In every triangulated singular 3-manifold with more than one
vertex the set of the points of height at least `c ≤ 1` in the proofs is that of the official
height. -/
theorem mem_highSet_iff {a : ℝ} (ha : a ≤ 1) (x : Space T) :
    x ∈ highSet T a ↔ a ≤ height T.toAbstractSimplicialComplex x := by
  constructor
  · rintro ⟨v, w, hvw, h⟩
    by_cases h3 : ({v, w}ᶜ : Finset W).Nonempty
    · obtain ⟨u, huv, huw, hu⟩ := exists_apply_add_le_height (K := T.toAbstractSimplicialComplex) x
        hvw h3
      linarith [h u huv huw]
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h3
      have h2 : Fintype.card W ≤ 2 := by
        rw [← Finset.card_univ, ← h3]
        exact Finset.card_le_two
      exact ha.trans (height_eq_one_of_card_le h2 x).ge
  · intro hx
    obtain ⟨v, w, hvw, h⟩ := exists_height_le_apply_add (K := T.toAbstractSimplicialComplex) x
    exact ⟨v, w, hvw, fun u huv huw => by linarith [h u huv huw]⟩

omit [Nontrivial W] in
/-- The vertices of an edge. -/
theorem vertices_eq_pair (e : T.Simplex 1) : e.vertices = {e 0, e 1} := by
  ext v
  simp [Canon.OrderedSimplicialComplex.Simplex.vertices, Fin.exists_fin_two, eq_comm]

omit [Nontrivial W] in
/-- **The rings round the edges.**  The ring round an edge in the proofs is the official attaching
curve of the 2-handle of that edge. -/
theorem edgeRing_eq (e : T.Simplex 1) :
    edgeRing T e = attachingCurve T.toAbstractSimplicialComplex e.vertices := by
  have hne : e 0 ≠ e 1 := fun h => zero_ne_one (e.injective h)
  have : Nontrivial W := nontrivial_of_ne _ _ hne
  rw [vertices_eq_pair]
  ext x
  obtain ⟨c, h⟩ := exists_isCoordinates (K := T.toAbstractSimplicialComplex) x
  have hlow := mem_lowSet_iff (T := T) (a := 1 / 2) (by norm_num) x
  have hhigh := mem_highSet_iff (T := T) (a := 1 / 2) (by norm_num) x
  constructor
  · intro hx
    have hlevel := edgeRing_subset_levelSet e hx
    refine ⟨fun s hs => ?_, le_antisymm (hlow.1 hlevel.1) (hhigh.1 hlevel.2)⟩
    rw [h.coordinate_eq]
    by_contra hcs
    have key : ∀ y, x.1 y ≤ x.1 (e 0) ∧ x.1 y ≤ x.1 (e 1) := fun y => by
      rcases eq_or_ne y (e 0) with rfl | h₀
      · exact ⟨le_rfl, hx.1.le⟩
      rcases eq_or_ne y (e 1) with rfl | h₁
      · exact ⟨hx.1.ge, le_rfl⟩
      constructor <;> linarith [hx.2.1 y h₀ h₁, hx.1]
    obtain ⟨a, ha⟩ : s.Nonempty := (T.isRelLowerSet_faces
      (h.support_mem.2.1 s (Finsupp.mem_support_iff.2 hcs))).1
    refine hs (Finset.insert_subset ?_ (Finset.singleton_subset_iff.2 ?_)) <;> by_contra hb
    · exact (key a).1.not_gt (apply_lt_of_weight_ne_zero h hcs ha hb)
    · exact (key a).2.not_gt (apply_lt_of_weight_ne_zero h hcs ha hb)
  · rintro ⟨hx, hheight⟩
    have hsub : ∀ s, c s ≠ 0 → {e 0, e 1} ⊆ s := fun s hs => by
      by_contra hc
      exact hs ((h.coordinate_eq s).symm.trans (hx s hc))
    have heq : x.1 (e 0) = x.1 (e 1) := by
      have h0 := h.apply_eq (e 0)
      have h1 := h.apply_eq (e 1)
      rw [Finsupp.equivFunOnFinite_symm_apply_apply] at h0 h1
      rw [h0, h1, Finset.filter_true_of_mem fun s hs => hsub s (Finsupp.mem_support_iff.1 hs)
        (Finset.mem_insert_self _ _), Finset.filter_true_of_mem fun s hs =>
        hsub s (Finsupp.mem_support_iff.1 hs) (by simp)]
    have hle : ∀ u, u ≠ e 0 → u ≠ e 1 → x.1 u + 1 / 4 ≤ x.1 (e 0) := fun u h₀ h₁ => by
      have := height_le_apply_add h hne h₀ h₁ fun s hs => Or.inr (hsub s hs)
      linarith
    obtain ⟨u, h₀, h₁, hu⟩ := hlow.2 hheight.le (e 0) (e 1) hne
    exact ⟨heq, hle, u, h₀, h₁, le_antisymm (hle u h₀ h₁) (by linarith)⟩

omit [Nontrivial W] in
/-- **The rings in the triangles.**  The ring in a triangle in the proofs is the official meridian
of the 1-handle of that triangle. -/
theorem triangleRing_eq (s : T.Simplex 2) :
    triangleRing T s = meridian T.toAbstractSimplicialComplex s.vertices := by
  have hmem : ∀ i, s i ∈ s.vertices := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have : Nonempty s.vertices := ⟨⟨s 0, hmem 0⟩⟩
  ext x
  have hx0 : x.1 ∈ stdSimplex ℝ W := ⟨coord_nonneg x, sum_coord x⟩
  have key : (∀ i, 2 / 15 ≤ x.1 (s i)) ∧ (∃ i, x.1 (s i) = 2 / 15) ↔
      ⨅ v : s.vertices, x.1 v = 2 / 15 := by
    constructor
    · rintro ⟨h1, i, hi⟩
      refine le_antisymm ((ciInf_le (Set.finite_range _).bddBelow ⟨s i, hmem i⟩).trans hi.le)
        (le_ciInf fun v => ?_)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 v.2
      exact hj ▸ h1 j
    · intro hinf
      refine ⟨fun i => hinf.ge.trans (ciInf_le (f := fun v : s.vertices => x.1 v)
        (Set.finite_range _).bddBelow ⟨s i, hmem i⟩), ?_⟩
      obtain ⟨v, hv⟩ := exists_eq_ciInf_of_finite (f := fun v : s.vertices => x.1 v)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 v.2
      exact ⟨j, (congrArg x.1 hj).trans (hv.trans hinf)⟩
  constructor
  · rintro ⟨h1, h2⟩
    have hface : x.1 ∈ AbstractSimplicialComplex.closedFace s.vertices := ⟨hx0, h1⟩
    refine ⟨hface, ?_⟩
    rw [height_of_mem_closedFace s.card_vertices hface, key.1 h2]
    norm_num
  · rintro ⟨hface, hh⟩
    refine ⟨hface.2, key.2 ?_⟩
    rw [height_of_mem_closedFace s.card_vertices hface] at hh
    linarith

end Published2.Links.ChainMail

/-
The surface of the fat graph dual to an ideal triangulation is the triangulated surface.
-/
import Canon.Lemmas.Links2.Graph.Realization
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Published2.FatGraph.Triangulation
import Canon.Published2.GraphRealization.Thickening

/-!
# A homeomorphism from the surface of the dual fat graph

The surface of the fat graph dual to an ideal triangulation is glued from one half-infinite strip
for each side of a triangle.  The strips are put into the triangles as follows.  The three arms from
the centre of a triangle to the middles of its sides form the graph, and the rest of the triangle is
cut into six chambers by the order of the barycentric coordinates.  Each chamber is half a strip: it
lies between an arm and an ideal vertex.

* `Published2.FatGraph.DualHomeomorph.toRealization`, `fromRealization`: the two maps.
* `Published2.FatGraph.DualHomeomorph.dualHomeomorph T hT`: the homeomorphism onto the surface.
* `Published2.FatGraph.DualHomeomorph.dualHomeomorph_edgePoint_mem_iff`: the edges of the graph
  cross the edges dual to them.
-/

open Set Topology unitInterval NNReal

namespace Published2.FatGraph.DualHomeomorph

/-- Barycentric coordinates in the chamber of the triangle where the coordinate `v` is the largest
and the coordinate `w` is the second. -/
noncomputable def coords (v w : Fin 3) (τ s : ℝ) (i : Fin 3) : ℝ :=
  if i = v then (6 * s + 3 - τ) / (6 * (1 + s))
  else if i = w then (3 - τ) / (6 * (1 + s)) else τ / (3 * (1 + s))

/-- The coordinates are those of a point of the ideal triangle. -/
theorem coords_mem {v w : Fin 3} (h : v ≠ w) {τ s : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hs : 0 ≤ s) :
    coords v w τ s ∈ Surface.idealTriangle := by
  obtain ⟨h0, h1⟩ := hτ
  have hs' : (0 : ℝ) < 1 + s := by linarith
  have ha : 0 ≤ (6 * s + 3 - τ) / (6 * (1 + s)) := div_nonneg (by linarith) (by linarith)
  have hb : 0 ≤ (3 - τ) / (6 * (1 + s)) := div_nonneg (by linarith) (by linarith)
  have hc : 0 ≤ τ / (3 * (1 + s)) := div_nonneg h0 (by linarith)
  have ha' : (6 * s + 3 - τ) / (6 * (1 + s)) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq (by linarith)]
    linarith
  have hb' : (3 - τ) / (6 * (1 + s)) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq (by linarith)]
    linarith
  have hc' : τ / (3 * (1 + s)) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq (by linarith)]
    linarith
  refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · unfold coords
    split_ifs <;> assumption
  · have : (6 * s + 3 - τ) / (6 * (1 + s)) + (3 - τ) / (6 * (1 + s)) + τ / (3 * (1 + s)) = 1 := by
      field_simp
      ring
    rw [Fin.sum_univ_three]
    fin_cases v <;> fin_cases w <;> simp [coords] at h ⊢ <;> linarith
  · unfold coords
    split_ifs <;> assumption

/-- The coordinates depend continuously on the distance and on the height. -/
theorem continuous_coords {X : Type*} [TopologicalSpace X] (v w i : Fin 3) {τ s : X → ℝ}
    (hτ : Continuous τ) (hs : Continuous s) (h : ∀ x, 0 ≤ s x) :
    Continuous fun x => coords v w (τ x) (s x) i := by
  have h' : ∀ x, 1 + s x ≠ 0 := fun x => by linarith [h x]
  unfold coords
  split_ifs
  · exact Continuous.div (by fun_prop) (by fun_prop) fun x => by simpa using h' x
  · exact Continuous.div (by fun_prop) (by fun_prop) fun x => by simpa using h' x
  · exact Continuous.div (by fun_prop) (by fun_prop) fun x => by simpa using h' x

/-- The largest two coordinates agree on the arm of the dual graph. -/
theorem coords_zero (v w : Fin 3) (τ : ℝ) : coords v w τ 0 = coords w v τ 0 := by
  funext i
  unfold coords
  split_ifs with h1 h2 <;> simp_all

/-- The smallest two coordinates agree between the halves of a corner. -/
theorem coords_one (v : Fin 3) {s : ℝ} (hs : 0 ≤ s) :
    coords v (v + 1) 1 s = coords v (v + 2) 1 s := by
  have : (1 + s) ≠ 0 := by linarith
  have e : (3 - 1) / (6 * (1 + s)) = 1 / (3 * (1 + s)) := by
    field_simp
    norm_num
  funext i
  fin_cases v <;> fin_cases i <;> simp [coords, e]

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : Surface.IdealTriangulation S F E)
  (hT : ∀ e, ¬ T.IsBoundaryEdge e)

/-- The distance from the middle of an edge, from `0` to `1`. -/
def depth (t : I) : ℝ := |2 * (t : ℝ) - 1|

/-- The distance from the middle of an edge lies between `0` and `1`. -/
theorem depth_mem (t : I) : depth t ∈ Icc (0 : ℝ) 1 :=
  ⟨abs_nonneg _, abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩

/-- The distance from the middle of an edge is continuous. -/
theorem continuous_depth : Continuous depth := by
  unfold depth
  fun_prop

/-- Half of a strip in the triangle `f`. -/
noncomputable def halfStrip (f : F) {v w : Fin 3} (h : v ≠ w) (t : I) (s : ℝ≥0) :
    Surface.IdealRealization T.side :=
  .mk T.side f ⟨coords v w (depth t) s, coords_mem h (depth_mem t) s.2⟩

/-- Half of a strip is a continuous map. -/
theorem continuous_halfStrip (f : F) {v w : Fin 3} (h : v ≠ w) :
    Continuous fun p : I × ℝ≥0 => halfStrip T f h p.1 p.2 := by
  refine continuous_quot_mk.comp (continuous_sigmaMk.comp (Continuous.subtype_mk ?_ _))
  exact continuous_pi fun i => continuous_coords v w i (continuous_depth.comp continuous_fst)
    (NNReal.continuous_coe.comp continuous_snd) fun p => p.2.2

/-- The strip of an edge. -/
noncomputable def stripMap (p : F × Fin 3) (x : I × ℝ≥0) : Surface.IdealRealization T.side :=
  if (1 / 2 : ℝ) ≤ x.1 then halfStrip T p.1 (v := p.2) (w := p.2 + 1) (by simp) x.1 x.2
  else halfStrip T ((ofTriangulation T hT).reverse p).1
    (v := ((ofTriangulation T hT).reverse p).2 + 1) (w := ((ofTriangulation T hT).reverse p).2)
    (by simp) x.1 x.2

/-- The reverse of a side is the side to which it is glued. -/
theorem reverse_spec (p : F × Fin 3) : (ofTriangulation T hT).reverse p ≠ p ∧
    T.side ((ofTriangulation T hT).reverse p).1 ((ofTriangulation T hT).reverse p).2 =
      T.side p.1 p.2 :=
  (existsUnique_side T hT p).choose_spec.1

/-- A side glued to another one is its reverse. -/
theorem eq_reverse {p q : F × Fin 3} (h : q ≠ p) (h' : T.side q.1 q.2 = T.side p.1 p.2) :
    q = (ofTriangulation T hT).reverse p :=
  (existsUnique_side T hT p).unique ⟨h, h'⟩ (reverse_spec T hT p)

/-- The two halves of a strip agree on the side between them. -/
theorem halfStrip_eq (p : F × Fin 3) {t : I} (ht : (t : ℝ) = 1 / 2) (s : ℝ≥0) :
    halfStrip T p.1 (v := p.2) (w := p.2 + 1) (by simp) t s =
      halfStrip T ((ofTriangulation T hT).reverse p).1
        (v := ((ofTriangulation T hT).reverse p).2 + 1)
        (w := ((ofTriangulation T hT).reverse p).2) (by simp) t s := by
  have h := reverse_spec T hT p
  generalize (ofTriangulation T hT).reverse p = q at h
  have h0 : depth t = 0 := by simp [depth, ht]
  refine Quot.sound ⟨p.2, q.2, h.1.symm, h.2.symm, ?_, ?_, ?_, ?_⟩
  · change coords p.2 (p.2 + 1) (depth t) s (p.2 + 2) = 0
    simp [h0, coords]
  · change coords (q.2 + 1) q.2 (depth t) s (q.2 + 2) = 0
    simp [h0, coords]
  · change coords (q.2 + 1) q.2 (depth t) s q.2 = coords p.2 (p.2 + 1) (depth t) s (p.2 + 1)
    simp [coords]
  · change coords (q.2 + 1) q.2 (depth t) s (q.2 + 1) = coords p.2 (p.2 + 1) (depth t) s p.2
    simp [coords]

/-- The strips are mapped continuously. -/
theorem continuous_stripMap (p : F × Fin 3) : Continuous (stripMap T hT p) :=
  Continuous.if_le (continuous_halfStrip _ _ _) (continuous_halfStrip _ _ _) continuous_const
    (continuous_subtype_val.comp continuous_fst) fun x hx => halfStrip_eq T hT p hx.symm x.2

variable {T hT}

/-- The second half of a strip. -/
theorem stripMap_of_le {p : F × Fin 3} {t : I} (ht : (1 / 2 : ℝ) ≤ t) (s : ℝ≥0) :
    stripMap T hT p (t, s) = halfStrip T p.1 (v := p.2) (w := p.2 + 1) (by simp) t s :=
  if_pos ht

/-- The first half of a strip. -/
theorem stripMap_of_ge {p q : F × Fin 3} (hq : (ofTriangulation T hT).reverse p = q) {t : I}
    (ht : (t : ℝ) ≤ 1 / 2) (s : ℝ≥0) :
    stripMap T hT p (t, s) = halfStrip T q.1 (v := q.2 + 1) (w := q.2) (by simp) t s := by
  subst hq
  rcases ht.lt_or_eq with h | h
  · exact if_neg (not_le.2 h)
  · exact (if_pos h.ge).trans (halfStrip_eq T hT p h s)

/-- The distance from the middle is the same for the reverse edge. -/
theorem depth_symm (t : I) : depth (σ t) = depth t := by
  rw [depth, depth, coe_symm_eq, ← abs_neg]
  congr 1
  ring

/-- Points of a triangle with the same coordinates are equal. -/
theorem halfStrip_congr (f : F) {v w v' w' : Fin 3} (h : v ≠ w) (h' : v' ≠ w') {t t' : I}
    {s s' : ℝ≥0} (e : coords v w (depth t) s = coords v' w' (depth t') s') :
    halfStrip T f h t s = halfStrip T f h' t' s' :=
  congrArg (Surface.IdealRealization.mk T.side f) (Subtype.ext e)

/-- An edge of the graph is run backwards by its reverse. -/
theorem stripMap_symm (p : F × Fin 3) (t : I) :
    stripMap T hT ((ofTriangulation T hT).reverse p) (σ t, 0) = stripMap T hT p (t, 0) := by
  rcases le_total (1 / 2 : ℝ) t with h | h
  · have h' : ((σ t : I) : ℝ) ≤ 1 / 2 := by rw [coe_symm_eq]; linarith
    rw [stripMap_of_le h, stripMap_of_ge ((ofTriangulation T hT).reverse_reverse p) h']
    exact halfStrip_congr _ _ _ (by rw [depth_symm, NNReal.coe_zero, coords_zero])
  · have h' : (1 / 2 : ℝ) ≤ (σ t : I) := by rw [coe_symm_eq]; linarith
    rw [stripMap_of_le h', stripMap_of_ge rfl h]
    exact halfStrip_congr _ _ _ (by rw [depth_symm, NNReal.coe_zero, coords_zero])

/-- The centre of the triangle. -/
noncomputable def centre : Surface.idealTriangle :=
  ⟨coords 0 1 1 0, coords_mem (by decide) (by simp) le_rfl⟩

/-- The coordinates of the centre. -/
theorem coords_one_zero (v w : Fin 3) : coords v w 1 0 = fun _ => 1 / 3 := by
  funext i
  unfold coords
  split_ifs <;> norm_num

/-- An edge of the graph starts at the centre of a triangle. -/
theorem stripMap_zero_zero (p : F × Fin 3) :
    stripMap T hT p (0, 0) =
      .mk T.side ((ofTriangulation T hT).source p) centre := by
  rw [stripMap_of_ge rfl (by simp)]
  refine congrArg (Surface.IdealRealization.mk T.side _) (Subtype.ext ?_)
  have h0 : depth 0 = 1 := by simp [depth]
  change coords _ _ (depth 0) _ = coords _ _ _ _
  rw [h0, NNReal.coe_zero, coords_one_zero, coords_one_zero]

variable (T hT) in
/-- The dual graph in the glued triangles. -/
noncomputable def graphMap : Graph.Realization (ofTriangulation T hT).toLinkGraph →
    Surface.IdealRealization T.side :=
  Quot.lift (Sum.elim (fun f => .mk T.side f centre) fun p => stripMap T hT p.1 (p.2, 0)) <| by
    rintro _ _ (⟨p, rfl, rfl⟩ | ⟨p, t, rfl, rfl⟩)
    · exact stripMap_zero_zero p
    · exact (stripMap_symm p t).symm

/-- The dual graph is mapped continuously. -/
theorem continuous_graphMap : Continuous (graphMap T hT) := by
  let : TopologicalSpace F := ⊥
  have : DiscreteTopology F := ⟨rfl⟩
  refine continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_of_discreteTopology, ?_⟩)
  exact continuous_sigma fun p => (continuous_stripMap T hT p).comp (by fun_prop)

/-- A strip ends where the next one begins. -/
theorem stripMap_one (p : F × Fin 3) (s : ℝ≥0) :
    stripMap T hT p (1, s) = stripMap T hT ((ofTriangulation T hT).facePerm p) (0, s) := by
  have h1 : depth 1 = 1 := by norm_num [depth]
  have h0 : depth 0 = 1 := by simp [depth]
  have hq : (ofTriangulation T hT).reverse ((ofTriangulation T hT).facePerm p) = (p.1, p.2 - 1) :=
    (ofTriangulation T hT).reverse_reverse _
  rw [stripMap_of_le (by norm_num), stripMap_of_ge hq (by simp)]
  refine halfStrip_congr _ _ _ ?_
  rw [h0, h1]
  refine (coords_one p.2 s.coe_nonneg).trans ?_
  change coords p.2 (p.2 + 2) 1 s = coords (p.2 - 1 + 1) (p.2 - 1) 1 s
  rw [sub_add_cancel, sub_eq_add_neg]
  rfl

variable (T hT) in
/-- The map from the surface of the dual graph to the glued triangles. -/
noncomputable def toRealization : Thickening (ofTriangulation T hT) →
    Surface.IdealRealization T.side :=
  Quot.lift (Sum.elim (graphMap T hT) (Sum.elim (fun p => stripMap T hT p.1 p.2) fun p =>
    (p.1.2 (p.1.1, 0) rfl).elim)) <| by
    rintro _ _ (⟨p, t, rfl, rfl⟩ | ⟨p, s, rfl, rfl⟩ | ⟨v, -, -⟩)
    · rfl
    · exact stripMap_one p s
    · exact (v.2 (v.1, 0) rfl).elim

/-- The surface of the dual graph is mapped continuously. -/
theorem continuous_toRealization : Continuous (toRealization T hT) := by
  refine continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_graphMap,
    continuous_sum_dom.2 ⟨continuous_sigma fun p => continuous_stripMap T hT p, ?_⟩⟩)
  exact continuous_sigma fun p => (p.2 (p.1, 0) rfl).elim

/-! ### The inverse -/

/-- The height above the dual graph, in the chamber where the coordinate `v` is the largest and the
coordinate `w` is the second. -/
noncomputable def heightAt (v w : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  (x v - x w) / (1 - (x v - x w))

/-- The distance from the side, in the chamber where the coordinate `v` is the largest, the
coordinate `w` is the second and the coordinate `u` is the smallest. -/
noncomputable def depthAt (v w u : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  3 * x u / (1 - (x v - x w))

/-- In the ideal triangle two coordinates differ by less than one. -/
theorem gap_lt_one {x : Fin 3 → ℝ} (hx : x ∈ Surface.idealTriangle) (v w : Fin 3) :
    0 < 1 - (x v - x w) := by
  have h1 : x v ≤ 1 :=
    (Finset.single_le_sum (fun i _ => hx.1.1 i) (Finset.mem_univ v)).trans_eq hx.1.2
  have h2 := lt_of_le_of_ne h1 (hx.2 v)
  linarith [hx.1.1 w]

variable (T hT) in
/-- The point of the strip of the edge `p` at the time `t` and the height `s`. -/
noncomputable def strip (p : F × Fin 3) (t s : ℝ) : Thickening (ofTriangulation T hT) :=
  Quot.mk _ (.inr (.inl ⟨p, projIcc 0 1 zero_le_one t, s.toNNReal⟩))

/-- A point of a strip depends continuously on the time and on the height. -/
theorem continuous_strip {X : Type*} [TopologicalSpace X] (p : F × Fin 3) {t s : X → ℝ}
    (ht : Continuous t) (hs : Continuous s) : Continuous fun x => strip T hT p (t x) (s x) := by
  refine continuous_quot_mk.comp (continuous_inr.comp (continuous_inl.comp
    (continuous_sigmaMk.comp (Continuous.prodMk (continuous_projIcc.comp ht)
      (continuous_real_toNNReal.comp hs)))))

/-- The bottom of a strip is its edge. -/
theorem strip_eq_spine (p : F × Fin 3) (t : ℝ) :
    strip T hT p t 0 = spine (ofTriangulation T hT)
      (Graph.Realization.edgePoint _ p (projIcc 0 1 zero_le_one t)) :=
  Quot.sound (.inl ⟨p, _, by rw [Real.toNNReal_zero], rfl⟩)

/-- The bottoms of the strips of an edge and of its reverse agree. -/
theorem strip_zero (p : F × Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    strip T hT ((ofTriangulation T hT).reverse p) (1 - t) 0 = strip T hT p t 0 := by
  rw [strip_eq_spine, strip_eq_spine]
  refine congrArg (spine _) (Eq.symm (Quot.sound (.inr ⟨p, _, rfl, ?_⟩)))
  have h : projIcc 0 1 zero_le_one (1 - t) = σ (projIcc 0 1 zero_le_one t) := by
    refine Subtype.ext ?_
    rw [coe_symm_eq, projIcc_of_mem _ ht, projIcc_of_mem _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  rw [h]

/-- The end of a strip is the beginning of the next one. -/
theorem strip_one (p : F × Fin 3) (s : ℝ) :
    strip T hT p 1 s = strip T hT ((ofTriangulation T hT).facePerm p) 0 s :=
  Quot.sound (.inr (.inl ⟨p, s.toNNReal, by rw [projIcc_right]; rfl, by rw [projIcc_left]; rfl⟩))

variable (T hT) in
/-- The inverse map on the chamber of the triangle `f` where the coordinate `v` is the largest and
the next one, in the direction `b`, is the second. -/
noncomputable def cell (f : F) (v : Fin 3) (b : Bool) (x : Surface.idealTriangle) :
    Thickening (ofTriangulation T hT) :=
  bif b then strip T hT (f, v) ((1 + depthAt v (v + 1) (v + 2) x) / 2) (heightAt v (v + 1) x)
  else strip T hT ((ofTriangulation T hT).reverse (f, v + 2))
    ((1 - depthAt v (v + 2) (v + 1) x) / 2) (heightAt v (v + 2) x)

/-- The chambers of the triangle. -/
def chamber (v : Fin 3) (b : Bool) : Set Surface.idealTriangle :=
  bif b then {x | x.1 (v + 2) ≤ x.1 (v + 1) ∧ x.1 (v + 1) ≤ x.1 v}
  else {x | x.1 (v + 1) ≤ x.1 (v + 2) ∧ x.1 (v + 2) ≤ x.1 v}

/-- The coordinates of the ideal triangle are continuous. -/
theorem continuous_coe_apply (i : Fin 3) : Continuous fun x : Surface.idealTriangle => x.1 i :=
  (continuous_apply i).comp continuous_subtype_val

/-- The inverse map is continuous on each chamber. -/
theorem continuous_cell (f : F) (v : Fin 3) (b : Bool) : Continuous (cell T hT f v b) := by
  have h := continuous_coe_apply
  have h0 : ∀ w, Continuous fun x : Surface.idealTriangle => 1 - (x.1 v - x.1 w) := fun w =>
    continuous_const.sub ((h v).sub (h w))
  have h1 : ∀ w, Continuous fun x : Surface.idealTriangle => heightAt v w x := fun w =>
    ((h v).sub (h w)).div (h0 w) fun x => (gap_lt_one x.2 v w).ne'
  have h2 : ∀ w u, Continuous fun x : Surface.idealTriangle => depthAt v w u x := fun w u =>
    (continuous_const.mul (h u)).div (h0 w) fun x => (gap_lt_one x.2 v w).ne'
  cases b
  · exact continuous_strip _ ((continuous_const.sub (h2 _ _)).div_const _) (h1 _)
  · exact continuous_strip _ ((continuous_const.add (h2 _ _)).div_const _) (h1 _)

/-- The chambers are closed. -/
theorem isClosed_chamber (v : Fin 3) (b : Bool) : IsClosed (chamber v b) := by
  have h := continuous_coe_apply
  cases b
  · exact (isClosed_le (h _) (h _)).inter (isClosed_le (h _) (h _))
  · exact (isClosed_le (h _) (h _)).inter (isClosed_le (h _) (h _))

/-- The chambers cover the triangle. -/
theorem exists_mem_chamber (x : Surface.idealTriangle) :
    ∃ p : Fin 3 × Bool, x ∈ chamber p.1 p.2 := by
  have key : ∀ v : Fin 3, x.1 (v + 1) ≤ x.1 v → x.1 (v + 2) ≤ x.1 v →
      ∃ p : Fin 3 × Bool, x ∈ chamber p.1 p.2 := fun v h1 h2 => by
    rcases le_total (x.1 (v + 2)) (x.1 (v + 1)) with h | h
    · exact ⟨(v, true), h, h1⟩
    · exact ⟨(v, false), h, h2⟩
  rcases le_total (x.1 1) (x.1 0) with h | h
  · rcases le_total (x.1 2) (x.1 0) with h' | h'
    · exact key 0 h h'
    · exact key 2 h' (h.trans h')
  · rcases le_total (x.1 2) (x.1 1) with h' | h'
    · exact key 1 h' h
    · exact key 2 (h.trans h') h'

/-- Addition of numbers modulo three. -/
theorem add_one_add_one (v : Fin 3) : v + 1 + 1 = v + 2 := by
  fin_cases v <;> rfl

/-- Addition of numbers modulo three. -/
theorem add_one_add_two (v : Fin 3) : v + 1 + 2 = v := by
  fin_cases v <;> rfl

/-- The sum of the coordinates is one. -/
theorem sum_eq (x : Surface.idealTriangle) (v : Fin 3) : x.1 v + x.1 (v + 1) + x.1 (v + 2) = 1 := by
  have := x.2.1.2
  rw [Fin.sum_univ_three] at this
  fin_cases v
  · exact this
  · exact (by ring : x.1 1 + x.1 2 + x.1 0 = x.1 0 + x.1 1 + x.1 2).trans this
  · exact (by ring : x.1 2 + x.1 0 + x.1 1 = x.1 0 + x.1 1 + x.1 2).trans this

/-- The two halves of a corner. -/
theorem cell_eq_cell (f : F) {v : Fin 3} {x : Surface.idealTriangle}
    (h : x.1 (v + 1) = x.1 (v + 2)) : cell T hT f v true x = cell T hT f v false x := by
  have h0 := gap_lt_one x.2 v (v + 1)
  have h1 : 1 - (x.1 v - x.1 (v + 1)) = 3 * x.1 (v + 1) := by linarith [sum_eq x v]
  have h2 : depthAt v (v + 1) (v + 2) x.1 = 1 := by
    rw [depthAt, ← h, ← h1, div_self h0.ne']
  have h3 : depthAt v (v + 2) (v + 1) x.1 = 1 := by
    rw [depthAt, ← h, ← h1, div_self h0.ne']
  have h4 : (ofTriangulation T hT).facePerm (f, v) = (ofTriangulation T hT).reverse (f, v + 2) :=
    congrArg (fun k => (ofTriangulation T hT).reverse (f, k))
      (by fin_cases v <;> rfl : v - 1 = v + 2)
  change strip T hT _ _ _ = strip T hT _ _ _
  rw [h2, h3, ← h4]
  norm_num
  rw [strip_one, heightAt, heightAt, h]

/-- The two sides of an arm. -/
theorem cell_eq_cell_succ (f : F) {v : Fin 3} {x : Surface.idealTriangle}
    (h : x.1 v = x.1 (v + 1)) (h' : x.1 (v + 2) ≤ x.1 (v + 1)) :
    cell T hT f v true x = cell T hT f (v + 1) false x := by
  have h1 : heightAt v (v + 1) x.1 = 0 := by simp [heightAt, h]
  have h2 : heightAt (v + 1) v x.1 = 0 := by simp [heightAt, h]
  have h3 : depthAt v (v + 1) (v + 2) x.1 = 3 * x.1 (v + 2) := by simp [depthAt, h]
  have h4 : depthAt (v + 1) v (v + 2) x.1 = 3 * x.1 (v + 2) := by simp [depthAt, h]
  have h5 := sum_eq x v
  have h6 : 0 ≤ x.1 (v + 2) := x.2.1.1 _
  change strip T hT _ _ _ = strip T hT _ _ _
  rw [add_one_add_one, add_one_add_two, h1, h2, h3, h4, ← strip_zero (f, v)
    ⟨by linarith, by linarith⟩]
  congr 1
  ring

/-- The coordinate `v` is the largest one in its chambers. -/
theorem le_of_mem_chamber {v : Fin 3} {b : Bool} {x : Surface.idealTriangle} (h : x ∈ chamber v b) :
    x.1 (v + 1) ≤ x.1 v ∧ x.1 (v + 2) ≤ x.1 v := by
  cases b
  · exact ⟨h.1.trans h.2, h.2⟩
  · exact ⟨h.2, h.1.trans h.2⟩

/-- The formulas for the inverse map agree where the chambers meet. -/
theorem cell_congr (f : F) {v v' : Fin 3} {b b' : Bool} {x : Surface.idealTriangle}
    (h : x ∈ chamber v b) (h' : x ∈ chamber v' b') : cell T hT f v b x = cell T hT f v' b' x := by
  have key : ∀ (v : Fin 3) (b b' : Bool), x ∈ chamber v b → x ∈ chamber v b' →
      cell T hT f v b x = cell T hT f v b' x := by
    intro v b b' h h'
    cases b <;> cases b'
    · rfl
    · exact (cell_eq_cell f (le_antisymm h.1 h'.1)).symm
    · exact cell_eq_cell f (le_antisymm h'.1 h.1)
    · rfl
  have key' : ∀ (v : Fin 3) (b b' : Bool), x ∈ chamber v b → x ∈ chamber (v + 1) b' →
      cell T hT f v b x = cell T hT f (v + 1) b' x := by
    intro v b b' h h'
    have h1 := le_of_mem_chamber h
    have h2 := le_of_mem_chamber h'
    rw [add_one_add_one, add_one_add_two] at h2
    have e := le_antisymm h1.1 h2.2
    refine (key v b true h ⟨h2.1, h1.1⟩).trans ((cell_eq_cell_succ f e.symm h2.1).trans
      (key (v + 1) false b' ?_ h'))
    change x.1 (v + 1 + 1) ≤ x.1 (v + 1 + 2) ∧ x.1 (v + 1 + 2) ≤ x.1 (v + 1)
    rw [add_one_add_one, add_one_add_two]
    exact ⟨h1.2, h2.2⟩
  obtain rfl | rfl | rfl : v' = v ∨ v' = v + 1 ∨ v = v' + 1 := by
    fin_cases v <;> fin_cases v' <;> decide
  · exact key _ _ _ h h'
  · exact key' _ _ _ h h'
  · exact (key' _ _ _ h' h).symm

variable (T hT) in
/-- The inverse map on a triangle. -/
noncomputable def fromTriangle (f : F) (x : Surface.idealTriangle) :
    Thickening (ofTriangulation T hT) :=
  cell T hT f (exists_mem_chamber x).choose.1 (exists_mem_chamber x).choose.2 x

/-- The inverse map on a chamber. -/
theorem fromTriangle_eq (f : F) {v : Fin 3} {b : Bool} {x : Surface.idealTriangle}
    (h : x ∈ chamber v b) : fromTriangle T hT f x = cell T hT f v b x :=
  cell_congr f (exists_mem_chamber x).choose_spec h

/-- The inverse map is continuous on a triangle. -/
theorem continuous_fromTriangle (f : F) : Continuous (fromTriangle T hT f) :=
  (locallyFinite_of_finite fun p : Fin 3 × Bool => chamber p.1 p.2).continuous
    (eq_univ_of_forall fun x => mem_iUnion.2 (exists_mem_chamber x))
    (fun p => isClosed_chamber p.1 p.2)
    fun p => (continuous_cell f p.1 p.2).continuousOn.congr fun _ hx => fromTriangle_eq f hx

/-- The inverse map agrees on the glued halves of two sides. -/
theorem fromTriangle_glue {f g : F} {k l : Fin 3} (h : (f, k) ≠ (g, l))
    (hs : T.side f k = T.side g l) {x y : Surface.idealTriangle} (hx : x.1 (k + 2) = 0)
    (hy : y.1 (l + 2) = 0) (h0 : y.1 l = x.1 (k + 1)) (h1 : y.1 (l + 1) = x.1 k)
    (hk : x.1 (k + 1) ≤ x.1 k) : fromTriangle T hT f x = fromTriangle T hT g y := by
  have hx' : x ∈ chamber k true := ⟨hx.trans_le (x.2.1.1 _), hk⟩
  have hy' : y ∈ chamber (l + 1) false := by
    change y.1 (l + 1 + 1) ≤ y.1 (l + 1 + 2) ∧ y.1 (l + 1 + 2) ≤ y.1 (l + 1)
    rw [add_one_add_one, add_one_add_two, hy, h0, h1]
    exact ⟨x.2.1.1 _, hk⟩
  rw [fromTriangle_eq f hx', fromTriangle_eq g hy']
  change strip T hT _ _ _ = strip T hT _ _ _
  rw [add_one_add_one, add_one_add_two, ← eq_reverse T hT h hs, depthAt, depthAt, hx, hy, heightAt,
    heightAt, h0, h1]
  simp

variable (T hT) in
/-- The inverse map. -/
noncomputable def fromRealization :
    Surface.IdealRealization T.side → Thickening (ofTriangulation T hT) :=
  Quot.lift (fun p => fromTriangle T hT p.1 p.2) <| by
    rintro ⟨f, x⟩ ⟨g, y⟩ ⟨k, l, h, hs, hx, hy, h0, h1⟩
    rcases le_total (x.1 (k + 1)) (x.1 k) with hk | hk
    · exact fromTriangle_glue h hs hx hy h0 h1 hk
    · exact (fromTriangle_glue h.symm hs.symm hy hx h1.symm h0.symm
        (h1.trans_le (hk.trans_eq h0.symm))).symm

/-- The inverse map is continuous. -/
theorem continuous_fromRealization : Continuous (fromRealization T hT) :=
  continuous_quot_lift _ (continuous_sigma fun f => continuous_fromTriangle f)

/-! ### The two maps are inverse -/

/-- The largest coordinate. -/
theorem coords_fst (v w : Fin 3) (τ s : ℝ) :
    coords v w τ s v = (6 * s + 3 - τ) / (6 * (1 + s)) := if_pos rfl

/-- The second coordinate. -/
theorem coords_snd {v w : Fin 3} (h : v ≠ w) (τ s : ℝ) :
    coords v w τ s w = (3 - τ) / (6 * (1 + s)) := by
  rw [coords, if_neg h.symm, if_pos rfl]

/-- The smallest coordinate. -/
theorem coords_thd {v w u : Fin 3} (h : u ≠ v) (h' : u ≠ w) (τ s : ℝ) :
    coords v w τ s u = τ / (3 * (1 + s)) := by
  rw [coords, if_neg h, if_neg h']

/-- The coordinates of a point of a chamber. -/
theorem coords_depthAt {v w u : Fin 3} (hvw : v ≠ w) (huv : u ≠ v) (huw : u ≠ w)
    (x : Surface.idealTriangle) : coords v w (depthAt v w u x) (heightAt v w x) = x := by
  have hg := gap_lt_one x.2 v w
  have hs : x.1 v + x.1 w + x.1 u = 1 := by
    rw [← x.2.1.2, Fin.sum_univ_three]
    fin_cases v <;> fin_cases w <;> fin_cases u <;> simp_all <;> ring
  have h1 : 1 + heightAt v w x = 1 / (1 - (x.1 v - x.1 w)) := by
    rw [heightAt]
    field_simp
    ring
  have e1 : coords v w (depthAt v w u x) (heightAt v w x) v = x.1 v := by
    rw [coords_fst, h1, heightAt, depthAt]
    field_simp
    linarith
  have e2 : coords v w (depthAt v w u x) (heightAt v w x) w = x.1 w := by
    rw [coords_snd hvw, h1, depthAt]
    field_simp
    linarith
  have e3 : coords v w (depthAt v w u x) (heightAt v w x) u = x.1 u := by
    rw [coords_thd huv huw, h1, depthAt]
    field_simp
  funext i
  obtain rfl | rfl | rfl : i = v ∨ i = w ∨ i = u := by
    fin_cases v <;> fin_cases w <;> fin_cases u <;> fin_cases i <;> simp_all
  · exact e1
  · exact e2
  · exact e3

/-- The height of the point with given coordinates. -/
theorem heightAt_coords {v w : Fin 3} (hvw : v ≠ w) (τ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    heightAt v w (coords v w τ s) = s := by
  have : 1 + s ≠ 0 := by linarith
  rw [heightAt, coords_fst, coords_snd hvw]
  have h : (6 * s + 3 - τ) / (6 * (1 + s)) - (3 - τ) / (6 * (1 + s)) = s / (1 + s) := by
    field_simp
    ring
  rw [h]
  field_simp
  simp

/-- The distance from the side of the point with given coordinates. -/
theorem depthAt_coords {v w u : Fin 3} (hvw : v ≠ w) (huv : u ≠ v) (huw : u ≠ w) (τ : ℝ) {s : ℝ}
    (hs : 0 ≤ s) : depthAt v w u (coords v w τ s) = τ := by
  have : 1 + s ≠ 0 := by linarith
  rw [depthAt, coords_fst, coords_snd hvw, coords_thd huv huw]
  have h : (6 * s + 3 - τ) / (6 * (1 + s)) - (3 - τ) / (6 * (1 + s)) = s / (1 + s) := by
    field_simp
    ring
  rw [h]
  field_simp
  simp

/-- The coordinates are in the order of the chamber. -/
theorem coords_le {v w u : Fin 3} (hvw : v ≠ w) (huv : u ≠ v) (huw : u ≠ w) {τ s : ℝ}
    (hτ : τ ≤ 1) (hs : 0 ≤ s) :
    coords v w τ s u ≤ coords v w τ s w ∧ coords v w τ s w ≤ coords v w τ s v := by
  rw [coords_fst, coords_snd hvw, coords_thd huv huw]
  have h : τ / (3 * (1 + s)) = 2 * τ / (6 * (1 + s)) := by
    have : 1 + s ≠ 0 := by linarith
    field_simp
    ring
  rw [h]
  exact ⟨div_le_div_of_nonneg_right (by linarith) (by linarith),
    div_le_div_of_nonneg_right (by linarith) (by linarith)⟩

/-- The map on the points of the strips. -/
theorem toRealization_strip (p : F × Fin 3) (t s : ℝ) :
    toRealization T hT (strip T hT p t s) =
      stripMap T hT p (projIcc 0 1 zero_le_one t, s.toNNReal) := rfl

/-- The distance from the middle at a time between `0` and `1`. -/
theorem depth_projIcc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    depth (projIcc 0 1 zero_le_one t) = |2 * t - 1| := by
  rw [depth, projIcc_of_mem _ ht]

/-- The distance from the side lies between `0` and `1`. -/
theorem depthAt_mem {v w u : Fin 3} (hvw : v ≠ w) (huv : u ≠ v) (huw : u ≠ w)
    {x : Surface.idealTriangle} (h : x.1 u ≤ x.1 w) : depthAt v w u x ∈ Icc (0 : ℝ) 1 := by
  have hs : x.1 v + x.1 w + x.1 u = 1 := by
    rw [← x.2.1.2, Fin.sum_univ_three]
    fin_cases v <;> fin_cases w <;> fin_cases u <;> simp_all <;> ring
  have hg := gap_lt_one x.2 v w
  exact ⟨div_nonneg (mul_nonneg (by norm_num) (x.2.1.1 u)) hg.le,
    (div_le_one hg).2 (by linarith)⟩

/-- The height is nonnegative. -/
theorem heightAt_nonneg {v w : Fin 3} {x : Surface.idealTriangle} (h : x.1 w ≤ x.1 v) :
    0 ≤ heightAt v w x :=
  div_nonneg (sub_nonneg.2 h) (gap_lt_one x.2 v w).le

/-- Addition of numbers modulo three. -/
theorem add_two_add_one (v : Fin 3) : v + 2 + 1 = v := by
  fin_cases v <;> rfl

/-- The two maps are inverse to each other on the glued triangles. -/
theorem toRealization_fromRealization (y : Surface.IdealRealization T.side) :
    toRealization T hT (fromRealization T hT y) = y := by
  obtain ⟨⟨f, x⟩, rfl⟩ := Quot.exists_rep y
  obtain ⟨⟨v, b⟩, hx⟩ := exists_mem_chamber x
  change toRealization T hT (fromTriangle T hT f x) = _
  rw [fromTriangle_eq f hx]
  cases b
  · have hd := depthAt_mem (v := v) (w := v + 2) (u := v + 1) (by simp) (by simp) (by simp) hx.1
    have ht : (1 - depthAt v (v + 2) (v + 1) x) / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hd.2], by linarith [hd.1]⟩
    refine (toRealization_strip _ _ _).trans ((stripMap_of_ge
      ((ofTriangulation T hT).reverse_reverse (f, v + 2)) ?_ _).trans
      (congrArg (Surface.IdealRealization.mk T.side f) (Subtype.ext ?_)))
    · rw [projIcc_of_mem _ ht]
      linarith [hd.1]
    · change coords (v + 2 + 1) (v + 2) (depth _) _ = x.1
      rw [depth_projIcc ht, add_two_add_one, Real.coe_toNNReal _ (heightAt_nonneg hx.2),
        abs_of_nonpos (by linarith [hd.1])]
      refine Eq.trans ?_ (coords_depthAt (v := v) (w := v + 2) (u := v + 1) (by simp) (by simp)
        (by simp) x)
      congr 1
      ring
  · have hd := depthAt_mem (v := v) (w := v + 1) (u := v + 2) (by simp) (by simp) (by simp) hx.1
    have ht : (1 + depthAt v (v + 1) (v + 2) x) / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hd.1], by linarith [hd.2]⟩
    refine (toRealization_strip _ _ _).trans ((stripMap_of_le ?_ _).trans
      (congrArg (Surface.IdealRealization.mk T.side f) (Subtype.ext ?_)))
    · rw [projIcc_of_mem _ ht]
      linarith [hd.1]
    · change coords v (v + 1) (depth _) _ = x.1
      rw [depth_projIcc ht, Real.coe_toNNReal _ (heightAt_nonneg hx.2),
        abs_of_nonneg (by linarith [hd.1])]
      refine Eq.trans ?_ (coords_depthAt (v := v) (w := v + 1) (u := v + 2) (by simp) (by simp)
        (by simp) x)
      congr 1
      ring

/-- The inverse map sends the image of a strip back to the strip. -/
theorem fromRealization_stripMap (p : F × Fin 3) (t : I) (s : ℝ≥0) :
    fromRealization T hT (stripMap T hT p (t, s)) = Quot.mk _ (.inr (.inl ⟨p, t, s⟩)) := by
  have key : ∀ q : F × Fin 3, strip T hT q t s = Quot.mk _ (.inr (.inl ⟨q, t, s⟩)) := fun q => by
    rw [strip, projIcc_val, Real.toNNReal_coe]
  rw [← key]
  have hd := depth_mem t
  rcases le_total (1 / 2 : ℝ) t with h | h
  · rw [stripMap_of_le h]
    have hx := coords_le (v := p.2) (w := p.2 + 1) (u := p.2 + 2) (by simp) (by simp) (by simp) hd.2
      s.coe_nonneg
    refine (fromTriangle_eq (b := true) p.1 hx).trans ?_
    change strip T hT p _ _ = _
    rw [heightAt_coords (by simp) _ s.coe_nonneg, depthAt_coords (by simp) (by simp) (by simp) _
      s.coe_nonneg, depth, abs_of_nonneg (by linarith)]
    congr 1
    ring
  · obtain ⟨q, hq⟩ : ∃ q, (ofTriangulation T hT).reverse p = q := ⟨_, rfl⟩
    have hq' : (ofTriangulation T hT).reverse q = p := by
      rw [← hq, (ofTriangulation T hT).reverse_reverse]
    rw [stripMap_of_ge hq h]
    have hx := coords_le (v := q.2 + 1) (w := q.2) (u := q.2 + 2) (by simp) (by simp) (by simp) hd.2
      s.coe_nonneg
    refine (fromTriangle_eq (v := q.2 + 1) (b := false) q.1 ?_).trans ?_
    · change coords (q.2 + 1) q.2 (depth t) s (q.2 + 1 + 1) ≤
        coords (q.2 + 1) q.2 (depth t) s (q.2 + 1 + 2) ∧
        coords (q.2 + 1) q.2 (depth t) s (q.2 + 1 + 2) ≤ coords (q.2 + 1) q.2 (depth t) s (q.2 + 1)
      rwa [add_one_add_one, add_one_add_two]
    change strip T hT ((ofTriangulation T hT).reverse (q.1, q.2 + 1 + 2)) _ _ = _
    rw [add_one_add_one, add_one_add_two, hq', heightAt_coords (by simp) _ s.coe_nonneg,
      depthAt_coords (by simp) (by simp) (by simp) _ s.coe_nonneg, depth,
      abs_of_nonpos (by linarith)]
    congr 1
    ring

/-- The two maps are inverse to each other on the surface of the dual graph. -/
theorem fromRealization_toRealization (z : Thickening (ofTriangulation T hT)) :
    fromRealization T hT (toRealization T hT z) = z := by
  obtain ⟨z, rfl⟩ := Quot.exists_rep z
  have key : ∀ (p : F × Fin 3) (t : I), fromRealization T hT (toRealization T hT
      (spine _ (Graph.Realization.edgePoint _ p t))) =
      spine _ (Graph.Realization.edgePoint _ p t) := fun p t =>
    (fromRealization_stripMap p t 0).trans (Quot.sound (.inl ⟨p, t, rfl, rfl⟩))
  rcases z with x | ⟨p, t, s⟩ | ⟨v, -⟩
  · obtain ⟨f | ⟨p, t⟩, rfl⟩ := Quot.exists_rep x
    · have := key (f, 0) 1
      rwa [Graph.Realization.edgePoint_one] at this
    · exact key p t
  · exact fromRealization_stripMap p t s
  · exact (v.2 (v.1, 0) rfl).elim

variable (T hT) in
/-- The homeomorphism from the surface of the dual graph onto the triangulated surface. -/
noncomputable def dualHomeomorph : Thickening (ofTriangulation T hT) ≃ₜ S :=
  Homeomorph.trans
    { toFun := toRealization T hT
      invFun := fromRealization T hT
      left_inv := fromRealization_toRealization
      right_inv := toRealization_fromRealization
      continuous_toFun := continuous_toRealization
      continuous_invFun := continuous_fromRealization }
    T.toHomeomorph

/-! ### The graph on the triangulated surface -/

/-- The edges of the triangulation through a point of a triangle. -/
theorem faceMap_mem_edgeSet_iff {f : F} {x : Surface.idealTriangle} {e : E} :
    T.faceMap f x ∈ T.edgeSet e ↔ ∃ k, T.side f k = e ∧ x.1 (k + 2) = 0 := by
  refine ⟨fun ⟨g, l, y, hl, hy, hxy⟩ => ?_, fun ⟨k, hk, hx⟩ => ⟨f, k, x, hk, hx, rfl⟩⟩
  rcases T.faceMap_eq_faceMap_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨k, k', -, hs, hk, hk', -⟩
  · exact ⟨l, hl, hy⟩
  · exact ⟨k', by rw [← hl, Surface.side_unique y.2 hy hk, hs], hk'⟩

/-- The points of an arm of the graph that lie on a side of the triangle. -/
theorem coords_eq_zero_iff {v w u : Fin 3} (hvw : v ≠ w) (huv : u ≠ v) (huw : u ≠ w) (t : I)
    (i : Fin 3) : coords v w (depth t) 0 i = 0 ↔ i = u ∧ (t : ℝ) = 1 / 2 := by
  have h := depth_mem t
  have hd : depth t = 0 ↔ (t : ℝ) = 1 / 2 := by
    rw [depth, abs_eq_zero]
    constructor <;> intro h <;> linarith
  obtain rfl | rfl | rfl : i = v ∨ i = w ∨ i = u := by
    fin_cases v <;> fin_cases w <;> fin_cases u <;> fin_cases i <;> simp_all
  · rw [coords_fst]
    refine iff_of_false (div_pos (by linarith [h.2]) (by norm_num)).ne' fun h => huv h.1.symm
  · rw [coords_snd hvw]
    refine iff_of_false (div_pos (by linarith [h.2]) (by norm_num)).ne' fun h => huw h.1.symm
  · rw [coords_thd huv huw, ← hd]
    simp

/-- The edges of the triangulation through a point of an arm of the graph. -/
theorem halfStrip_mem_edgeSet_iff {f : F} {k v w : Fin 3} (hvw : v ≠ w) (hv : k + 2 ≠ v)
    (hw : k + 2 ≠ w) (t : I) (e : E) :
    T.toHomeomorph (halfStrip T f hvw t 0) ∈ T.edgeSet e ↔
      (t : ℝ) = 1 / 2 ∧ e = T.side f k := by
  refine faceMap_mem_edgeSet_iff.trans ⟨fun ⟨l, hl, h⟩ => ?_, fun ⟨ht, he⟩ => ⟨k, he.symm, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (coords_eq_zero_iff hvw hv hw t (l + 2)).1 h
    rw [← hl, add_right_cancel h1]
    exact ⟨h2, rfl⟩
  · exact (coords_eq_zero_iff hvw hv hw t (k + 2)).2 ⟨rfl, ht⟩

/-- The vertices of the graph are the centres of the triangles. -/
theorem dualHomeomorph_vertex (f : F) :
    dualHomeomorph T hT (spine _ (Graph.Realization.vertex _ f)) = T.faceMap f centre := rfl

/-- The centre of a triangle lies on no edge. -/
theorem faceMap_centre_notMem (f : F) (e : E) : T.faceMap f centre ∉ T.edgeSet e :=
  T.faceMap_notMem_edgeSet_of_pos (fun i => by
    have h : centre.1 i = 1 / 3 := congrFun (coords_one_zero 0 1) i
    rw [h]
    norm_num) e

/-- The middle of an edge of the graph lies on the dual edge, and the other points of it lie on no
edge of the triangulation. -/
theorem dualHomeomorph_edgePoint_mem_iff (p : F × Fin 3) (t : I) (e : E) :
    dualHomeomorph T hT (spine _ (Graph.Realization.edgePoint _ p t)) ∈ T.edgeSet e ↔
      (t : ℝ) = 1 / 2 ∧ e = T.side p.1 p.2 := by
  change T.toHomeomorph (stripMap T hT p (t, 0)) ∈ _ ↔ _
  rcases le_total (1 / 2 : ℝ) t with h | h
  · rw [stripMap_of_le h]
    exact halfStrip_mem_edgeSet_iff _ (by simp) (by simp) t e
  · rw [stripMap_of_ge rfl h, ← (reverse_spec T hT p).2]
    exact halfStrip_mem_edgeSet_iff _ (by simp) (by simp) t e

end Published2.FatGraph.DualHomeomorph

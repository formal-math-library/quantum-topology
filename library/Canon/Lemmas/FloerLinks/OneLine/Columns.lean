/-
The walls at upright edges over the boundary of a convex set.
-/
import Canon.Lemmas.FloerLinks.OneLine.Seams

/-!
# Walls at upright edges

Over a point of a strictly convex set the walls over a web whose segments are in the set or miss
its interior begin in the directions of the segments that leave the set there.  Over the outer end
of an inner segment there is one such direction, so one triangle of the walls along each upright
edge; over a point where two inner segments meet there is none, and over another point of the web
there are at least two.  Such a direction is no positive combination of directions into the set.

* `FloerLinks.OneLine.innerAt`: the inner segments at a point.
* `FloerLinks.OneLine.exists_wall_direction`: a wall triangle begins along a segment.
* `FloerLinks.OneLine.exists_wall_upright`, `FloerLinks.OneLine.exists_two_walls_upright`:
  the walls along an upright edge are there.
* `FloerLinks.OneLine.eq_of_walls_upright`: at the outer end of an inner segment they are one.
* `FloerLinks.OneLine.ne_combination_into`: the direction of a wall points out of the set.
-/

namespace FloerLinks.OneLine

open GlFoam GlFoam.Triangulation Set

variable {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'}

open Classical in
/-- The segments at a point with both ends in the set. -/
noncomputable def innerAt (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) (p : ℝ × ℝ) :
    Finset (Fin Γ.numEdges) :=
  (Γ.segmentsThrough p).filter fun f => Γ.tail f ∈ U ∧ Γ.head f ∈ U

/-- A segment that leaves the set meets it in one point at most. -/
theorem eq_of_mem_outer (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ) {e : Fin Γ.numEdges}
    (he : Γ.tail e ∉ U ∨ Γ.head e ∉ U) {p q : ℝ × ℝ}
    (hp : p ∈ segment ℝ (Γ.tail e) (Γ.head e)) (hpU : p ∈ U)
    (hq : q ∈ segment ℝ (Γ.tail e) (Γ.head e)) (hqU : q ∈ U) : p = q := by
  by_contra hne
  have hclear : segment ℝ (Γ.tail e) (Γ.head e) ∩ interior U = ∅ :=
    (hΓ.clear e).resolve_left fun h => he.elim (fun h' => h' h.1) fun h' => h' h.2
  exact Set.eq_empty_iff_forall_notMem.1 hclear _
    ⟨convex_segment _ _ hp hq (by norm_num) (by norm_num) (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num),
      hU hpU hqU hne (by norm_num) (by norm_num) (by norm_num)⟩

/-- Besides two corners there is a third. -/
theorem exists_third : ∀ {i j : Fin 3}, i ≠ j → ∃ l : Fin 3, i ≠ l ∧ j ≠ l := by decide

/-- An inner point of a side of one triangle is in another only if both ends are vertices of the
other. -/
theorem mem_range_of_mem_side {t t' : Fin W.numTriangles} {i j : Fin 3} (hij : i ≠ j) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1)
    (h : (1 - s) • W.vertex t i + s • W.vertex t j ∈ convexHull ℝ (range (W.vertex t'))) :
    W.vertex t i ∈ range (W.vertex t') ∧ W.vertex t j ∈ range (W.vertex t') := by
  have one : ∀ {i j : Fin 3}, i ≠ j → ∀ s ∈ Ioo (0 : ℝ) 1,
      (1 - s) • W.vertex t i + s • W.vertex t j ∈ convexHull ℝ (range (W.vertex t')) →
      W.vertex t i ∈ range (W.vertex t') := by
    intro i j hij s hs h
    by_contra hi
    obtain ⟨l, hil, hjl⟩ := exists_third hij
    have hx : (1 - s) • W.vertex t i + s • W.vertex t j ∈ convexHull ℝ (range (W.vertex t)) :=
      convex_convexHull ℝ _ (subset_convexHull ℝ _ (mem_range_self i))
        (subset_convexHull ℝ _ (mem_range_self j)) (sub_nonneg.2 hs.2.le) hs.1.le (by ring)
    have h' := W.embedded.2.2.1 t t' ⟨hx, h⟩
    rw [image_id] at h'
    have h'' : (1 - s) • W.vertex t i + s • W.vertex t j ∈
        segment ℝ (W.vertex t j) (W.vertex t l) := by
      rw [← convexHull_pair]
      refine convexHull_mono ?_ h'
      rintro v ⟨⟨m, rfl⟩, hm⟩
      have : m ≠ i := fun e => hi (e ▸ hm)
      rcases (show m = j ∨ m = l by omega) with rfl | rfl <;> simp
    obtain ⟨α, β, -, -, hαβ, he⟩ := h''
    have hz : (1 - s) • (W.vertex t i - W.vertex t j) + (-β) • (W.vertex t l - W.vertex t j) = 0 := by
      rw [show α = 1 - β by linarith] at he
      linear_combination (norm := module) -he
    have := (eq_zero_of_combination (W.embedded.2.1 t) hij.symm hjl hil hz).1
    exact hs.2.not_ge (sub_nonpos.1 this.le)
  refine ⟨one hij s hs h, one hij.symm (1 - s) ⟨sub_pos.2 hs.2, sub_lt_self _ hs.1⟩ ?_⟩
  rwa [sub_sub_cancel, add_comm]

/-- A triangle with an upright side lies over a segment from the point under the side. -/
theorem fst_mem_segment_of_upright {t : Fin W.numTriangles} {i j l : Fin 3} (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) {p : ℝ × ℝ} (hi : (W.vertex t i).1 = p)
    (hj : (W.vertex t j).1 = p) {x : (ℝ × ℝ) × ℝ} (hx : x ∈ convexHull ℝ (range (W.vertex t))) :
    x.1 ∈ segment ℝ p (W.vertex t l).1 := by
  refine convexHull_min (t := Prod.fst ⁻¹' segment ℝ p (W.vertex t l).1) (range_subset_iff.2
    fun m => ?_) ((convex_segment _ _).linear_preimage (LinearMap.fst ℝ (ℝ × ℝ) ℝ)) hx
  rcases (show m = i ∨ m = j ∨ m = l by omega) with rfl | rfl | rfl
  · exact hi ▸ left_mem_segment ℝ _ _
  · exact hj ▸ left_mem_segment ℝ _ _
  · exact right_mem_segment ℝ _ _

/-- The third vertex of a triangle with an upright side is not over it. -/
theorem third_fst_ne {t : Fin W.numTriangles} {i j l : Fin 3} (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) {p : ℝ × ℝ} (hi : (W.vertex t i).1 = p)
    (hj : (W.vertex t j).1 = p) : (W.vertex t l).1 ≠ p := by
  intro hl
  have hz : ((W.vertex t l).2 - (W.vertex t i).2) • (W.vertex t j - W.vertex t i) +
      (-((W.vertex t j).2 - (W.vertex t i).2)) • (W.vertex t l - W.vertex t i) = 0 := by
    refine Prod.ext (by simp [Prod.fst_sub, hi, hj, hl]) ?_
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, Prod.snd_zero]
    ring
  have h := (eq_zero_of_combination (W.embedded.2.1 t) hij hil hjl hz).2
  exact hij (W.vertex_injective t (Prod.ext (hi.trans hj.symm) (by linarith)))

/-- A triangle of the walls with an upright side begins along a segment that leaves the set. -/
theorem exists_wall_direction (hW : HasWalls U W) (hU : StrictConvex ℝ U)
    {t : Fin W.numTriangles} (ht : ∃ m, (W.vertex t m).1 ∉ U) {i j l : Fin 3} (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) {p : ℝ × ℝ} (hi : (W.vertex t i).1 = p)
    (hj : (W.vertex t j).1 = p) :
    ∃ e, (Γ.tail e ∉ U ∨ Γ.head e ∉ U) ∧ p ∈ segment ℝ (Γ.tail e) (Γ.head e) ∧
      ∃ ε ∈ Ioc (0 : ℝ) 1, p + ε • ((W.vertex t l).1 - p) ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
  classical
  have hne := third_fst_ne hij hil hjl hi hj
  set y : ℝ → ℝ × ℝ := fun ε => p + ε • ((W.vertex t l).1 - p) with hy
  have hyinj : Function.Injective y := fun a b h =>
    smul_left_injective ℝ (sub_ne_zero.2 hne) (add_left_cancel h)
  have hyw : ∀ ε ∈ Icc (0 : ℝ) 1, y ε ∈ FoamCat.webSupport Γ \ interior U := fun ε hε => by
    have := (hW.2.2.1 t ht (convex_convexHull ℝ _ (subset_convexHull ℝ _ (mem_range_self i))
      (subset_convexHull ℝ _ (mem_range_self l)) (show (0 : ℝ) ≤ 1 - ε from sub_nonneg.2 hε.2) hε.1
      (by ring))).1
    rwa [show ((1 - ε) • W.vertex t i + ε • W.vertex t l).1 = y ε by
      simp only [hy, Prod.fst_add, Prod.smul_fst, hi]; module] at this
  set C := ⋃ e ∈ {e | p ∉ segment ℝ (Γ.tail e) (Γ.head e)}, segment ℝ (Γ.tail e) (Γ.head e)
  have hC : IsClosed C := (Set.toFinite _).isClosed_biUnion fun e _ => by
    rw [← convexHull_pair]
    exact (Set.toFinite _).isClosed_convexHull (𝕜 := ℝ)
  have hpC : y 0 ∉ C := by simp [C, hy]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ((show Continuous y by
    simp only [hy]; fun_prop).continuousAt.preimage_mem_nhds (hC.isOpen_compl.mem_nhds hpC))
  obtain ⟨ε, ⟨hε₀, hεδ⟩, hεgood⟩ := ((Ioo_infinite (lt_min hδ one_pos)).sdiff
    ((Set.finite_range fun x : Fin Γ.numEdges × Bool =>
      bif x.2 then Γ.tail x.1 else Γ.head x.1).preimage hyinj.injOn)).nonempty
  have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε₀, (hεδ.trans_le (min_le_right _ _)).le⟩
  obtain ⟨hsupp, hint⟩ := hyw ε (Ioc_subset_Icc_self hε)
  obtain ⟨e, he⟩ := mem_iUnion.1 hsupp
  have hp : p ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
    by_contra hp
    exact hball (show ε ∈ Metric.ball (0 : ℝ) δ by
      simp [abs_of_pos hε₀, hεδ.trans_le (min_le_left _ _)]) (mem_biUnion (x := e) hp he)
  refine ⟨e, ?_, hp, ε, hε, he⟩
  by_contra hin
  rw [not_or, not_not, not_not] at hin
  refine hint (hU.openSegment_subset hin.1 hin.2 (Γ.tail_ne_head e)
    (mem_openSegment_of_ne_left_right ?_ ?_ he))
  · exact fun h => hεgood ⟨(e, true), h⟩
  · exact fun h => hεgood ⟨(e, false), h⟩

/-- At a point of the set the segments that leave it and an inner segment meet only in ends: the
point has one segment of either kind. -/
theorem innerAt_outer (hΓ : IsArcEnd U Γ) {p : ℝ × ℝ} (hpU : p ∈ U)
    {f : Fin Γ.numEdges} (hf : f ∈ innerAt U Γ p) {e : Fin Γ.numEdges}
    (he : Γ.tail e ∉ U ∨ Γ.head e ∉ U) (hpe : p ∈ segment ℝ (Γ.tail e) (Γ.head e)) :
    e ∈ Γ.segmentsThrough p ∧ innerAt U Γ p = {f} ∧ Γ.segmentsThrough p = {e, f} := by
  classical
  obtain ⟨hfp, hfin⟩ := Finset.mem_filter.1 hf
  have hne : e ≠ f := fun h => by subst h; exact he.elim (· hfin.1) (· hfin.2)
  have hpf : p ∈ segment ℝ (Γ.tail f) (Γ.head f) := by
    rcases PlaneWeb.mem_segmentsThrough.1 hfp with h | h <;> rw [← h]
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have hep : e ∈ Γ.segmentsThrough p :=
    PlaneWeb.mem_segmentsThrough.2 ((Γ.meet e f hne ⟨hpe, hpf⟩).1.imp Eq.symm fun h => Eq.symm h)
  have hcard : (Γ.segmentsThrough p).card = 2 := by
    have h := Γ.degree p ((PlaneWeb.mem_segmentsThrough.1 hep).imp (fun h => ⟨e, h⟩)
      fun h => ⟨e, h⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h.resolve_right (hΓ.not_isVertex p hpU (hΓ.notMem_interior he hpe))
  have hall : Γ.segmentsThrough p = {e, f} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hep (Finset.singleton_subset_iff.2 hfp))
    (by rw [hcard, Finset.card_pair hne])).symm
  refine ⟨hep, Finset.ext fun g => ?_, hall⟩
  simp only [innerAt, Finset.mem_filter, hall, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, hg⟩
    exacts [absurd hg fun h => he.elim (· h.1) (· h.2), rfl]
  · rintro rfl
    exact ⟨Or.inr rfl, hfin⟩

/-- An end of a segment is the start of the segment. -/
theorem segment_eq_from_end {p : ℝ × ℝ} {e : Fin Γ.numEdges} (he : e ∈ Γ.segmentsThrough p) :
    ∃ a, a ≠ p ∧ segment ℝ (Γ.tail e) (Γ.head e) = segment ℝ p a ∧
      ({Γ.tail e, Γ.head e} : Set (ℝ × ℝ)) = {p, a} := by
  rcases PlaneWeb.mem_segmentsThrough.1 he with h | h
  · exact ⟨Γ.head e, fun h' => Γ.tail_ne_head e (h.trans h'.symm), by rw [h], by rw [h]⟩
  · exact ⟨Γ.tail e, fun h' => Γ.tail_ne_head e (h'.trans h.symm), by rw [h, segment_symm],
      by rw [h, pair_comm]⟩

/-- Near any point over a segment that leaves the set there is, towards any other point of the
segment, a triangle of the walls with the point in it. -/
theorem exists_isOver_towards (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    {e : Fin Γ.numEdges} (he : Γ.tail e ∉ U ∨ Γ.head e ∉ U) {p a : ℝ × ℝ}
    (hp : p ∈ segment ℝ (Γ.tail e) (Γ.head e)) (ha : a ∈ segment ℝ (Γ.tail e) (Γ.head e))
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ∃ t, IsOver U W t e ∧ (p, z) ∈ convexHull ℝ (range (W.vertex t)) ∧
      ∃ ε ∈ Ioc (0 : ℝ) 1, (p + ε • (a - p), z) ∈ convexHull ℝ (range (W.vertex t)) := by
  classical
  set C := ⋃ t ∈ {t | (p, z) ∉ convexHull ℝ (range (W.vertex t))},
    convexHull ℝ (range (W.vertex t))
  have hC : IsClosed C := (Set.toFinite _).isClosed_biUnion fun t _ =>
    (Set.finite_range _).isClosed_convexHull (𝕜 := ℝ)
  set g : ℝ → (ℝ × ℝ) × ℝ := fun ε => (p + ε • (a - p), z) with hg
  have hgC : g 0 ∉ C := by simp [C, hg]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ((show Continuous g by
    simp only [hg]; fun_prop).continuousAt.preimage_mem_nhds (hC.isOpen_compl.mem_nhds hgC))
  set ε := min (δ / 2) 1
  have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (div_pos hδ zero_lt_two) one_pos, min_le_right _ _⟩
  obtain ⟨t, ht, hmem⟩ := exists_isOver_mem hW hU hΓ he (x := g ε)
    ((convex_segment _ _).add_smul_sub_mem hp ha (Ioc_subset_Icc_self hε)) hz
  refine ⟨t, ht, ?_, ε, hε, hmem⟩
  by_contra hpt
  exact hball (show ε ∈ Metric.ball (0 : ℝ) δ by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]
    exact (min_le_left (δ / 2) 1).trans_lt (half_lt_self hδ))
    (mem_biUnion (x := t) hpt hmem)

/-- Along an upright side over a point of a segment that leaves the set there is a triangle of the
walls towards any other point of the segment. -/
theorem exists_wall_upright (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    {e : Fin Γ.numEdges} (he : Γ.tail e ∉ U ∨ Γ.head e ∉ U) {p a : ℝ × ℝ}
    (hp : p ∈ segment ℝ (Γ.tail e) (Γ.head e)) (ha : a ∈ segment ℝ (Γ.tail e) (Γ.head e))
    {t₀ : Fin W.numTriangles} {i j : Fin 3} (hij : i ≠ j) (hi : (W.vertex t₀ i).1 = p)
    (hj : (W.vertex t₀ j).1 = p) :
    ∃ t, IsOver U W t e ∧ W.vertex t₀ i ∈ range (W.vertex t) ∧
      W.vertex t₀ j ∈ range (W.vertex t) ∧
      ∃ ε ∈ Ioc (0 : ℝ) 1, ∃ z, (p + ε • (a - p), z) ∈ convexHull ℝ (range (W.vertex t)) := by
  set z := (1 / 2 : ℝ) * (W.vertex t₀ i).2 + (1 / 2 : ℝ) * (W.vertex t₀ j).2 with hz
  have hslab : ∀ m, (W.vertex t₀ m).2 ∈ Icc (0 : ℝ) 1 := fun m =>
    W.mem_slab _ (Finset.mem_image.2 ⟨(t₀, m), Finset.mem_univ _, rfl⟩)
  obtain ⟨t, ht, hmem, ε, hε, hε'⟩ := exists_isOver_towards hW hU hΓ he hp ha (z := z)
    ⟨by linarith [(hslab i).1, (hslab j).1], by linarith [(hslab i).2, (hslab j).2]⟩
  refine ⟨t, ht, ?_, ?_, ε, hε, z, hε'⟩
  all_goals
    have h := mem_range_of_mem_side hij (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
      (t := t₀) (t' := t) (by
        convert hmem using 1
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.smul_fst, hi, hj]; module
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hz]; ring)
  exacts [h.1, h.2]

/-- Along an upright side over a point of the web in the set that is no end of an inner segment
there are two triangles of the walls, in different directions. -/
theorem exists_two_walls_upright (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    {p : ℝ × ℝ} (hpU : p ∈ U) (hpint : p ∉ interior U) (hsupp : p ∈ FoamCat.webSupport Γ)
    (h0 : innerAt U Γ p = ∅) {t₀ : Fin W.numTriangles} {i j : Fin 3} (hij : i ≠ j)
    (hi : (W.vertex t₀ i).1 = p) (hj : (W.vertex t₀ j).1 = p) :
    ∃ t t' e e', t ≠ t' ∧ IsOver U W t e ∧ IsOver U W t' e' ∧
      p ∈ segment ℝ (Γ.tail e) (Γ.head e) ∧ p ∈ segment ℝ (Γ.tail e') (Γ.head e') ∧
      W.vertex t₀ i ∈ range (W.vertex t) ∧ W.vertex t₀ j ∈ range (W.vertex t) ∧
      W.vertex t₀ i ∈ range (W.vertex t') ∧ W.vertex t₀ j ∈ range (W.vertex t') := by
  classical
  have hout : ∀ e, p ∈ segment ℝ (Γ.tail e) (Γ.head e) → Γ.tail e ∉ U ∨ Γ.head e ∉ U := by
    intro e hpe
    by_contra hin
    rw [not_or, not_not, not_not] at hin
    by_cases hend : e ∈ Γ.segmentsThrough p
    · have : e ∈ innerAt U Γ p := Finset.mem_filter.2 ⟨hend, hin⟩
      rw [h0] at this
      exact absurd this (Finset.notMem_empty e)
    · refine hpint (hU.openSegment_subset hin.1 hin.2 (Γ.tail_ne_head e)
        (mem_openSegment_of_ne_left_right ?_ ?_ hpe)) <;> intro h <;>
        exact hend (PlaneWeb.mem_segmentsThrough.2 (by simp [h]))
  -- two ways from the point along the web
  obtain ⟨e, e', a, b, hpe, hpe', hae, hbe, hap, hbp, hdiff⟩ : ∃ e e' a b,
      p ∈ segment ℝ (Γ.tail e) (Γ.head e) ∧ p ∈ segment ℝ (Γ.tail e') (Γ.head e') ∧
      a ∈ segment ℝ (Γ.tail e) (Γ.head e) ∧ b ∈ segment ℝ (Γ.tail e') (Γ.head e') ∧ a ≠ p ∧
      b ≠ p ∧ ∀ κ : ℝ, 0 < κ → b - p ≠ κ • (a - p) := by
    obtain ⟨e, hpe⟩ := mem_iUnion.1 hsupp
    by_cases hend : e ∈ Γ.segmentsThrough p
    · have hdeg := Γ.degree p ((PlaneWeb.mem_segmentsThrough.1 hend).imp (fun h => ⟨e, h⟩)
        fun h => ⟨e, h⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdeg
      have hcard : (Γ.segmentsThrough p).card = 2 :=
        hdeg.resolve_right (hΓ.not_isVertex p hpU hpint)
      obtain ⟨e', he', hne⟩ := Finset.exists_mem_ne (by rw [hcard]; norm_num) e
      obtain ⟨a, hap, hsa, hea⟩ := segment_eq_from_end hend
      obtain ⟨b, hbp, hsb, -⟩ := segment_eq_from_end he'
      refine ⟨e, e', a, b, hpe, hsb ▸ left_mem_segment ℝ _ _, hsa ▸ right_mem_segment ℝ _ _,
        hsb ▸ right_mem_segment ℝ _ _, hap, hbp, fun κ hκ h => ?_⟩
      have hmin : 0 < min 1 κ := lt_min one_pos hκ
      set m := p + (min 1 κ / 2) • (a - p) with hm
      have hme : m ∈ segment ℝ (Γ.tail e) (Γ.head e) := hsa ▸
        (convex_segment _ _).add_smul_sub_mem (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
          ⟨by positivity, (div_le_one₀ zero_lt_two).2 ((min_le_left (1 : ℝ) κ).trans one_le_two)⟩
      have hme' : m ∈ segment ℝ (Γ.tail e') (Γ.head e') := by
        rw [hm, show (min 1 κ / 2) • (a - p) = (min 1 κ / 2 / κ) • (b - p) by
          rw [h, smul_smul, div_mul_cancel₀ _ hκ.ne']]
        exact hsb ▸ (convex_segment _ _).add_smul_sub_mem (left_mem_segment ℝ _ _)
          (right_mem_segment ℝ _ _) ⟨by positivity, by
            rw [div_le_one hκ]; linarith [min_le_right (1 : ℝ) κ]⟩
      have hends := (Γ.meet e e' hne.symm ⟨hme, hme'⟩).1
      have hmp : m ≠ p := fun h => sub_ne_zero.2 hap
        ((smul_eq_zero.1 (add_eq_left.1 (hm ▸ h))).resolve_left (by positivity))
      have hma : m ≠ a := fun h => by
        have : (min 1 κ / 2 - 1) • (a - p) = 0 := by
          rw [hm] at h
          linear_combination (norm := module) h
        linarith [(smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hap), min_le_left (1 : ℝ) κ]
      rw [hea] at hends
      exact hends.elim hmp hma
    · refine ⟨e, e, Γ.tail e, Γ.head e, hpe, hpe, left_mem_segment ℝ _ _, right_mem_segment ℝ _ _,
        fun h => hend (PlaneWeb.mem_segmentsThrough.2 (Or.inl h)),
        fun h => hend (PlaneWeb.mem_segmentsThrough.2 (Or.inr h)), fun κ hκ h => ?_⟩
      obtain ⟨u, hu, hup⟩ := (segment_eq_image' ℝ (Γ.tail e) (Γ.head e)) ▸ hpe
      have : (1 - u + κ * u) • (Γ.head e - Γ.tail e) = 0 := by
        rw [← hup] at h
        linear_combination (norm := module) h
      have h1 := (smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (Γ.tail_ne_head e).symm)
      rcases hu.1.eq_or_lt with h2 | h2
      · rw [← h2] at h1; simp at h1
      · nlinarith [mul_pos hκ h2, hu.2]
  obtain ⟨t, ht, hti, htj, ε, hε, z, hx⟩ :=
    exists_wall_upright hW hU hΓ (hout e hpe) hpe hae hij hi hj
  obtain ⟨t', ht', hti', htj', ε', hε', z', hx'⟩ :=
    exists_wall_upright hW hU hΓ (hout e' hpe') hpe' hbe hij hi hj
  refine ⟨t, t', e, e', ?_, ht, ht', hpe, hpe', hti, htj, hti', htj'⟩
  rintro rfl
  obtain ⟨m, hm⟩ := hti
  obtain ⟨n, hn⟩ := htj
  have hmn : m ≠ n := fun h => hij (W.vertex_injective t₀ (hm.symm.trans (h ▸ hn)))
  obtain ⟨l, hml, hnl⟩ := exists_third hmn
  have hmp : (W.vertex t m).1 = p := by rw [hm, hi]
  have hnp : (W.vertex t n).1 = p := by rw [hn, hj]
  have h₁ := fst_mem_segment_of_upright hmn hml hnl hmp hnp hx
  have h₂ := fst_mem_segment_of_upright hmn hml hnl hmp hnp hx'
  rw [segment_eq_image'] at h₁ h₂
  obtain ⟨ρ, hρ, hρa⟩ := h₁
  obtain ⟨ρ', hρ', hρb⟩ := h₂
  set w := (W.vertex t l).1 - p
  have ea : ρ • w = ε • (a - p) := add_left_cancel hρa
  have eb : ρ' • w = ε' • (b - p) := add_left_cancel hρb
  have hρ0 : ρ ≠ 0 := fun h => by
    rw [h, zero_smul] at ea
    exact hε.1.ne' ((smul_eq_zero.1 ea.symm).resolve_right (sub_ne_zero.2 hap))
  have hρ'0 : ρ' ≠ 0 := fun h => by
    rw [h, zero_smul] at eb
    exact hε'.1.ne' ((smul_eq_zero.1 eb.symm).resolve_right (sub_ne_zero.2 hbp))
  refine hdiff (ρ' * ε / (ε' * ρ)) (div_pos (mul_pos (lt_of_le_of_ne hρ'.1 hρ'0.symm) hε.1)
    (mul_pos hε'.1 (lt_of_le_of_ne hρ.1 hρ0.symm))) ?_
  refine smul_right_injective _ (mul_ne_zero hε'.1.ne' hρ0) ?_
  simp only
  rw [smul_smul, mul_div_cancel₀ _ (mul_ne_zero hε'.1.ne' hρ0)]
  linear_combination (norm := module) (-ρ) • eb + ρ' • ea

/-- Where one segment leaves the set from an end of an inner one, along an upright side there is
one triangle of the walls. -/
theorem eq_of_walls_upright (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    {p : ℝ × ℝ} (hpU : p ∈ U) (h1 : (innerAt U Γ p).Nonempty) {t t' : Fin W.numTriangles}
    (ht : ∃ m, (W.vertex t m).1 ∉ U) (ht' : ∃ m, (W.vertex t' m).1 ∉ U) {i j i' j' : Fin 3}
    (hij : i ≠ j) (hi : (W.vertex t i).1 = p) (hj : (W.vertex t j).1 = p)
    (hii : W.vertex t' i' = W.vertex t i) (hjj : W.vertex t' j' = W.vertex t j) : t = t' := by
  classical
  have hij' : i' ≠ j' := fun h => hij (W.vertex_injective t (hii.symm.trans (h ▸ hjj)))
  obtain ⟨l, hil, hjl⟩ := exists_third hij
  obtain ⟨l', hil', hjl'⟩ := exists_third hij'
  by_contra hne
  obtain ⟨e, he, hpe, ε, hε, hye⟩ := exists_wall_direction hW hU ht hij hil hjl hi hj
  have hi' : (W.vertex t' i').1 = p := by rw [hii, hi]
  have hj' : (W.vertex t' j').1 = p := by rw [hjj, hj]
  obtain ⟨e', he', hpe', ε', hε', hye'⟩ := exists_wall_direction hW hU ht' hij' hil' hjl' hi' hj'
  obtain ⟨f, hf⟩ := h1
  obtain ⟨hep, -, hall⟩ := innerAt_outer hΓ hpU hf he hpe
  obtain ⟨hep', -, -⟩ := innerAt_outer hΓ hpU hf he' hpe'
  obtain rfl : e' = e := by
    rw [hall] at hep'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hep'
    refine hep'.resolve_right fun h => ?_
    subst h
    exact he'.elim (· (Finset.mem_filter.1 hf).2.1) (· (Finset.mem_filter.1 hf).2.2)
  obtain ⟨a, hap, hsa, -⟩ := segment_eq_from_end hep
  rw [hsa, segment_eq_image'] at hye hye'
  obtain ⟨ρ, hρ, hρe⟩ := hye
  obtain ⟨ρ', hρ', hρe'⟩ := hye'
  have ea : ρ • (a - p) = ε • ((W.vertex t l).1 - p) := add_left_cancel hρe
  have eb : ρ' • (a - p) = ε' • ((W.vertex t' l').1 - p) := add_left_cancel hρe'
  have hρ0 : ρ ≠ 0 := fun h => by
    rw [h, zero_smul] at ea
    exact hε.1.ne' ((smul_eq_zero.1 ea.symm).resolve_right
      (sub_ne_zero.2 (third_fst_ne hij hil hjl hi hj)))
  have hρ'0 : ρ' ≠ 0 := fun h => by
    rw [h, zero_smul] at eb
    exact hε'.1.ne' ((smul_eq_zero.1 eb.symm).resolve_right
      (sub_ne_zero.2 (third_fst_ne hij' hil' hjl' hi' hj')))
  set β := ρ' * ε / (ε' * ρ) with hβ
  have hβ0 : 0 < β := div_pos (mul_pos (lt_of_le_of_ne hρ'.1 hρ'0.symm) hε.1)
    (mul_pos hε'.1 (lt_of_le_of_ne hρ.1 hρ0.symm))
  have hw : (W.vertex t' l').1 - p = β • ((W.vertex t l).1 - p) := by
    refine smul_right_injective _ (mul_ne_zero hε'.1.ne' hρ0) ?_
    simp only
    rw [smul_smul, hβ, mul_div_cancel₀ _ (mul_ne_zero hε'.1.ne' hρ0)]
    linear_combination (norm := module) (-ρ) • eb + ρ' • ea
  have hz : (W.vertex t j).2 - (W.vertex t i).2 ≠ 0 := fun h =>
    hij (W.vertex_injective t (Prod.ext (hi.trans hj.symm)
        (le_antisymm (sub_nonneg.1 h.ge) (sub_nonpos.1 h.le))))
  refine false_of_overlap hij hil hjl hii hjj hβ0 (l' := l') (α := (((W.vertex t' l').2 -
    (W.vertex t i).2) - β * ((W.vertex t l).2 - (W.vertex t i).2)) /
      ((W.vertex t j).2 - (W.vertex t i).2)) (Prod.ext ?_ ?_) ?_
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, hi, hj, sub_self, smul_zero, zero_add]
    exact hw
  · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [div_mul_cancel₀ _ hz]
    ring
  · rintro v ⟨⟨m, rfl⟩, m', hm'⟩
    rcases (show m = i ∨ m = j ∨ m = l by omega) with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      refine hne (W.triangle_injective (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_))
      · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hv
        rcases (show n = i ∨ n = j ∨ n = m by omega) with rfl | rfl | rfl
        exacts [Finset.mem_image.2 ⟨i', Finset.mem_univ _, hii⟩,
          Finset.mem_image.2 ⟨j', Finset.mem_univ _, hjj⟩,
          Finset.mem_image.2 ⟨m', Finset.mem_univ _, hm'⟩]
      · rw [Finset.card_image_of_injective _ (W.vertex_injective _),
          Finset.card_image_of_injective _ (W.vertex_injective _)]

/-- **The direction of a wall points out of the set:** it is no combination with weights not below
zero of directions into the set. -/
theorem ne_combination_into (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    {p : ℝ × ℝ} (hpU : p ∈ U) {t : Fin W.numTriangles} (ht : ∃ m, (W.vertex t m).1 ∉ U)
    {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hi : (W.vertex t i).1 = p)
    (hj : (W.vertex t j).1 = p) {A B : ℝ × ℝ} (hA : A ∈ U) (hB : B ∈ U) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) : (W.vertex t l).1 - p ≠ α • (A - p) + β • (B - p) := by
  intro heq
  obtain ⟨e, he, hpe, ε, hε, hye⟩ := exists_wall_direction hW hU ht hij hil hjl hi hj
  set δ := ε / (1 + α + β) with hδ
  have hden : (0 : ℝ) < 1 + α + β := by positivity
  have hδ0 : 0 < δ := div_pos hε.1 hden
  have hδ1 : δ * (1 + α + β) = ε := div_mul_cancel₀ _ hden.ne'
  have hyU : p + δ • ((W.vertex t l).1 - p) ∈ U := by
    have h := hW.1.sum_mem (t := (Finset.univ : Finset (Fin 3)))
      (w := ![1 - δ * α - δ * β, δ * α, δ * β]) (z := ![p, A, B])
      (fun m _ => by
        fin_cases m <;> simp <;> nlinarith [hε.2, mul_nonneg hδ0.le hα, mul_nonneg hδ0.le hβ])
      (by simp [Fin.sum_univ_three]; ring) (fun m _ => by fin_cases m <;> simp [hpU, hA, hB])
    convert h using 1
    rw [heq]
    simp [Fin.sum_univ_three]
    module
  have hyseg : p + δ • ((W.vertex t l).1 - p) ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
    have h := (convex_segment (𝕜 := ℝ) (Γ.tail e) (Γ.head e)).add_smul_sub_mem hpe hye
      (show δ / ε ∈ Icc (0 : ℝ) 1 from ⟨(div_pos hδ0 hε.1).le, by
        rw [div_le_one hε.1]; nlinarith⟩)
    rwa [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hε.1.ne'] at h
  have := eq_of_mem_outer hU hΓ he hyseg hyU hpe hpU
  exact third_fst_ne hij hil hjl hi hj (sub_eq_zero.1
    ((smul_eq_zero.1 (add_eq_left.1 this)).resolve_left hδ0.ne'))

end FloerLinks.OneLine

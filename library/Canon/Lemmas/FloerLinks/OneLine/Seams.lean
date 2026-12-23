/-
The triangles of the walls over the segments of a web.
-/
import Canon.Lemmas.FloerLinks.OneLine.Walls
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsWeb

/-!
# Triangles over segments

For a foam with walls outside a strictly convex set, over a web whose segments are in the set or
miss its interior: every point over a segment that leaves the set is in a triangle over that
segment, and a triangle over several segments lies across points of degree two, so a colouring of
the web gives it one set of pigments.

* `FloerLinks.OneLine.IsArcEnd`: what is asked of the web.
* `FloerLinks.OneLine.IsOver`: a triangle lies over a segment.
* `FloerLinks.OneLine.exists_isOver_mem`: the walls are covered.
* `FloerLinks.OneLine.colouring_eq_of_isOver`: the pigments over a triangle.
-/

namespace FloerLinks.OneLine

open GlFoam GlFoam.Triangulation Set

/-- The segments of the web are in the set or miss its interior, and the web has no point at which
three segments meet in the set. -/
structure IsArcEnd (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) : Prop where
  /-- Each segment is in the set or misses its interior. -/
  clear : ∀ e, (Γ.tail e ∈ U ∧ Γ.head e ∈ U) ∨ segment ℝ (Γ.tail e) (Γ.head e) ∩ interior U = ∅
  /-- No vertex of the web is on the rim of the set. -/
  not_isVertex : ∀ p ∈ U, p ∉ interior U → ¬ Γ.IsVertex p

variable {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'}

/-- A point of a segment that leaves the set is not in its interior. -/
theorem IsArcEnd.notMem_interior (hΓ : IsArcEnd U Γ) {e : Fin Γ.numEdges}
    (he : Γ.tail e ∉ U ∨ Γ.head e ∉ U) {p : ℝ × ℝ} (hp : p ∈ segment ℝ (Γ.tail e) (Γ.head e)) :
    p ∉ interior U :=
  fun h => Set.eq_empty_iff_forall_notMem.1
    ((hΓ.clear e).resolve_left fun h' => he.elim (· h'.1) (· h'.2)) p ⟨hp, h⟩

/-- The triangle has a point over an inner point of the segment off the set, inside the slab and
no vertex. -/
def IsOver (U : Set (ℝ × ℝ)) (W : FoamBetween Γ Γ') (t : Fin W.numTriangles)
    (e : Fin Γ.numEdges) : Prop :=
  ∃ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, AffineMap.lineMap (Γ.tail e) (Γ.head e) q.1 ∉ U ∧
    (∀ u k, wallPoint (Γ.tail e) (Γ.head e) q ≠ W.vertex u k) ∧
    wallPoint (Γ.tail e) (Γ.head e) q ∈ convexHull ℝ (range (W.vertex t))

/-- A segment under a triangle that leaves the set leaves it. -/
theorem IsOver.outer (hW : HasWalls U W) {t : Fin W.numTriangles} {e : Fin Γ.numEdges}
    (h : IsOver U W t e) : Γ.tail e ∉ U ∨ Γ.head e ∉ U := by
  obtain ⟨q, hq, hout, -, -⟩ := h
  by_contra hb
  rw [not_or, not_not, not_not] at hb
  refine hout (hW.1.segment_subset hb.1 hb.2 ?_)
  rw [segment_eq_image_lineMap]
  exact ⟨q.1, Ioo_subset_Icc_self hq.1, rfl⟩

/-- A triangle over a segment off the set leaves the set. -/
theorem IsOver.leaves (hW : HasWalls U W) {t : Fin W.numTriangles} {e : Fin Γ.numEdges}
    (h : IsOver U W t e) : ∃ i, (W.vertex t i).1 ∉ U := by
  obtain ⟨q, -, hout, -, hmem⟩ := h
  by_contra hall
  push Not at hall
  exact hout (convexHull_min (t := Prod.fst ⁻¹' U) (range_subset_iff.2 hall)
    (hW.1.linear_preimage (LinearMap.fst ℝ (ℝ × ℝ) ℝ)) hmem)

/-- The facet of a triangle over a segment is that of the lower collar. -/
theorem IsOver.facet_bottom (hW : HasWalls U W) {t : Fin W.numTriangles} {e : Fin Γ.numEdges}
    (h : IsOver U W t e) : W.toFoam.facet t = W.toFoam.facet (W.bottomSide e).1 := by
  obtain ⟨q, hq, hout, hv, hmem⟩ := h
  exact facet_eq_bottomSide hW hq hout hv hmem

/-- The facet of a triangle over a segment is that of the upper collar over the same segment. -/
theorem IsOver.facet_top (hW : HasWalls U W) {t : Fin W.numTriangles} {e : Fin Γ.numEdges}
    (h : IsOver U W t e) {e₁ : Fin Γ'.numEdges} (ht₁ : Γ'.tail e₁ = Γ.tail e)
    (hh₁ : Γ'.head e₁ = Γ.head e) : W.toFoam.facet t = W.toFoam.facet (W.topSide e₁).1 := by
  obtain ⟨q, hq, hout, hv, hmem⟩ := h
  exact facet_eq_topSide hW ht₁ hh₁ hq hout hv hmem

/-- A triangle that leaves the set lies over a segment. -/
theorem exists_isOver (hW : HasWalls U W) (hU : StrictConvex ℝ U) {t : Fin W.numTriangles}
    (ht : ∃ i, (W.vertex t i).1 ∉ U) : ∃ e, IsOver U W t e := by
  obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨_, mem_closure_wallPoints hW hU ht
    (subset_convexHull ℝ _ (mem_range_self 0))⟩
  obtain ⟨hmem, hv, e, q, rfl, hq, hout⟩ := hy
  exact ⟨e, q, hq, hout, hv, hmem⟩

/-- **The walls are covered:** a point over a segment that leaves the set is in a triangle over
that segment. -/
theorem exists_isOver_mem (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    {e : Fin Γ.numEdges} (he : Γ.tail e ∉ U ∨ Γ.head e ∉ U) {x : (ℝ × ℝ) × ℝ}
    (hx₁ : x.1 ∈ segment ℝ (Γ.tail e) (Γ.head e)) (hx₂ : x.2 ∈ Icc (0 : ℝ) 1) :
    ∃ t, IsOver U W t e ∧ x ∈ convexHull ℝ (range (W.vertex t)) := by
  classical
  have hclear : segment ℝ (Γ.tail e) (Γ.head e) ∩ interior U = ∅ :=
    (hΓ.clear e).resolve_left fun h => he.elim (fun h' => h' h.1) fun h' => h' h.2
  set w := wallPoint (Γ.tail e) (Γ.head e) with hw
  have hinjw : Function.Injective w := wallPoint_injective (Γ.tail_ne_head e)
  rw [segment_eq_image_lineMap] at hx₁
  obtain ⟨s, hs, hsx⟩ := hx₁
  have hxq : x = w (s, x.2) := Prod.ext hsx.symm rfl
  set K := ⋃ t ∈ {t | IsOver U W t e}, convexHull ℝ (range (W.vertex t)) with hK
  suffices hxK : x ∈ K by simpa [hK] using hxK
  have hclosed : IsClosed K := (Set.toFinite _).isClosed_biUnion fun t _ =>
    (Set.finite_range _).isClosed_convexHull (𝕜 := ℝ)
  rw [← hclosed.closure_eq, mem_closure_iff_nhds]
  intro M hM
  set c : ℝ := if s = 1 / 2 then 1 / 3 else 1 / 2 with hc
  have hc01 : c ∈ Ioo (0 : ℝ) 1 := by rw [hc]; split_ifs <;> norm_num
  have hcs : c ≠ s := by rw [hc]; split_ifs with h <;> [rw [h]; exact Ne.symm h]; norm_num
  set q : ℝ → ℝ × ℝ := fun ε => (1 - ε) • (s, x.2) + ε • (c, 1 / 2) with hq
  have hqin : ∀ ε ∈ Ioc (0 : ℝ) 1, q ε ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun ε hε => by
    simp only [hq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      nlinarith [hε.1, hε.2, hs.1, hs.2, hx₂.1, hx₂.2, hc01.1, hc01.2]
  have hinj : ∀ ε ε', (q ε).1 = (q ε').1 → ε = ε' := fun ε ε' h => by
    simp only [hq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h
    have : (ε - ε') * (c - s) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hcs))
  have hU1 : {ε | ε ∈ Ioc (0 : ℝ) 1 ∧
      AffineMap.lineMap (Γ.tail e) (Γ.head e) (q ε).1 ∈ U}.Subsingleton := by
    rintro ε ⟨hε, hεU⟩ ε' ⟨hε', hεU'⟩
    by_contra hee
    have hmid := hU hεU hεU' (fun h => hee (hinj _ _ ((AffineMap.lineMap_injective ℝ
      (Γ.tail_ne_head e)) h))) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    refine Set.eq_empty_iff_forall_notMem.1 hclear _ ⟨?_, hmid⟩
    refine convex_segment _ _ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) <;>
      rw [segment_eq_image_lineMap]
    · exact ⟨_, Ioo_subset_Icc_self (hqin ε hε).1, rfl⟩
    · exact ⟨_, Ioo_subset_Icc_self (hqin ε' hε').1, rfl⟩
  have hbad : ({ε | ε ∈ Ioc (0 : ℝ) 1 ∧ AffineMap.lineMap (Γ.tail e) (Γ.head e) (q ε).1 ∈ U} ∪
      (fun ε => w (q ε)) ⁻¹' range fun p : Fin W.numTriangles × Fin 3 =>
        W.vertex p.1 p.2).Finite :=
    hU1.finite.union ((Set.finite_range _).preimage fun ε _ ε' _ h =>
      hinj ε ε' (congrArg Prod.fst (hinjw h)))
  have hcont : Continuous fun ε => w (q ε) :=
    (continuous_wallPoint _ _).comp (by simp only [hq]; fun_prop)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hcont.continuousAt.preimage_mem_nhds
    (show M ∈ nhds (w (q 0)) by simpa [hq, ← hxq] using hM))
  obtain ⟨ε, ⟨hε₀, hεδ⟩, hεgood⟩ := ((Ioo_infinite (lt_min hδ one_pos)).sdiff hbad).nonempty
  have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε₀, (hεδ.trans_le (min_le_right δ 1)).le⟩
  refine ⟨w (q ε), hball (by simp [abs_of_pos hε₀, hεδ.trans_le (min_le_left δ 1)]), ?_⟩
  have hout : AffineMap.lineMap (Γ.tail e) (Γ.head e) (q ε).1 ∉ U :=
    fun h => hεgood (Or.inl ⟨hε, h⟩)
  have hv : ∀ u k, w (q ε) ≠ W.vertex u k := fun u k h => hεgood (Or.inr ⟨(u, k), h.symm⟩)
  obtain ⟨t, ht⟩ := mem_iUnion.1 (hW.2.2.2 (show w (q ε) ∈ _ from ⟨⟨mem_iUnion.2 ⟨e, by
    rw [segment_eq_image_lineMap]
    exact ⟨_, Ioo_subset_Icc_self (hqin ε hε).1, rfl⟩⟩, hout⟩,
    Ioo_subset_Icc_self (hqin ε hε).2⟩))
  exact mem_biUnion (x := t) (show IsOver U W t e from ⟨q ε, hqin ε hε, hout, hv, ht⟩) ht

/-- An inner point of a triangle is in no other triangle. -/
theorem eq_of_interior_mem {t t' : Fin W.numTriangles} {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (hsum : ∑ i, w i = 1)
    (h : ∑ i, w i • W.vertex t i ∈ convexHull ℝ (range (W.vertex t'))) : t = t' := by
  classical
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, W.vertex t i ∉ range (W.vertex t') := by
    by_contra hall
    push Not at hall
    refine hne (W.triangle_injective (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_))
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      simpa using hall i
    · rw [Finset.card_image_of_injective _ (W.vertex_injective t),
        Finset.card_image_of_injective _ (W.vertex_injective t')]
  obtain ⟨j, l, hij, hil, hjl⟩ : ∃ j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l :=
    ⟨i + 1, i + 2, by omega, by omega, by omega⟩
  have hx : ∑ m, w m • W.vertex t m ∈ convexHull ℝ (range (W.vertex t)) :=
    (convex_convexHull ℝ _).sum_mem (fun m _ => (hw m).le) hsum
      fun m _ => subset_convexHull ℝ _ (mem_range_self m)
  have h' := W.embedded.2.2.1 t t' ⟨hx, h⟩
  rw [image_id] at h'
  have h'' : ∑ m, w m • W.vertex t m ∈ segment ℝ (W.vertex t j) (W.vertex t l) := by
    rw [← convexHull_pair]
    refine convexHull_mono ?_ h'
    rintro v ⟨⟨m, rfl⟩, hm⟩
    have : m ≠ i := fun e => hi (e ▸ hm)
    rcases (show m = j ∨ m = l by omega) with rfl | rfl <;> simp
  obtain ⟨α, β, -, -, hαβ, he⟩ := h''
  have huniv : (Finset.univ : Finset (Fin 3)) = {i, j, l} := by
    ext m; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; omega
  rw [huniv, Finset.sum_insert (by simp [hij, hil]), Finset.sum_pair hjl] at he hsum
  have hz : (α - w j) • (W.vertex t j - W.vertex t i) +
      (β - w l) • (W.vertex t l - W.vertex t i) = 0 := by
    have hwi : w i = 1 - w j - w l := by linarith
    have hβ : β = 1 - α := by linarith
    rw [hwi, hβ] at he
    rw [hβ]
    linear_combination (norm := module) he
  obtain ⟨h₁, h₂⟩ := eq_zero_of_combination (W.embedded.2.1 t) hij hil hjl hz
  linarith [hw i]

/-- Over every point between two points of a triangle lying over different points of the plane
there is an inner point of the triangle. -/
theorem exists_interior_over (hW : HasWalls U W) {t : Fin W.numTriangles} {e : Fin Γ.numEdges}
    (he : IsOver U W t e) {a b : (ℝ × ℝ) × ℝ} (ha : a ∈ convexHull ℝ (range (W.vertex t)))
    (hb : b ∈ convexHull ℝ (range (W.vertex t))) (hab : a.1 ≠ b.1) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ w : Fin 3 → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      (∑ i, w i • W.vertex t i).1 = (1 - u) • a.1 + u • b.1 := by
  obtain ⟨q₀, hq₀, hout, -, hmem⟩ := he
  set ℓ := AffineMap.lineMap (k := ℝ) (Γ.tail e) (Γ.head e) with hℓ
  have hline : ∀ v ∈ convexHull ℝ (range (W.vertex t)), ∃ r, v.1 = ℓ r := by
    intro v hv
    refine convexHull_min (t := {v : (ℝ × ℝ) × ℝ | ∃ r, v.1 = ℓ r}) (range_subset_iff.2 fun i => ?_)
      (fun v ⟨r, hr⟩ w ⟨r', hr'⟩ α β _ _ hαβ => ⟨α * r + β * r', ?_⟩) hv
    · obtain ⟨q, hq⟩ := exists_wallPoint_eq hW hq₀.1 hout hmem rfl i
      exact ⟨q.1, by rw [hq]; rfl⟩
    · simp only [hℓ, AffineMap.lineMap_apply_module] at hr hr' ⊢
      simp only [Prod.fst_add, Prod.smul_fst, hr, hr']
      rw [show β = 1 - α by linarith]
      module
  obtain ⟨ra, hra⟩ := hline a ha
  obtain ⟨rb, hrb⟩ := hline b hb
  have hrab : ra ≠ rb := fun h => hab (by rw [hra, hrb, h])
  have key : ∀ y ∈ convexHull ℝ (range (W.vertex t)), ∀ κ ∈ Ico (0 : ℝ) 1,
      ∃ w : Fin 3 → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • W.vertex t i =
        (1 - κ) • (∑ i, (1 / 3 : ℝ) • W.vertex t i) + κ • y := by
    intro y hy κ hκ
    rw [convexHull_range_eq_exists_affineCombination] at hy
    obtain ⟨S, v, hv, hvs, rfl⟩ := hy
    classical
    refine ⟨fun i => (1 - κ) / 3 + κ * (if i ∈ S then v i else 0), fun i => ?_, ?_, ?_⟩
    · have : 0 ≤ (if i ∈ S then v i else 0) := by split_ifs with h <;> simp [hv, h]
      have := mul_nonneg hκ.1 this
      linarith [hκ.2]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, hvs]
      simp
      ring
    · rw [S.affineCombination_eq_linear_combination _ _ hvs]
      simp only [add_smul, Finset.sum_add_distrib, mul_smul]
      rw [← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum, smul_smul]
      congr 2
      · ring
      · simp [ite_smul, Finset.sum_ite_mem]
  set g := ∑ i, (1 / 3 : ℝ) • W.vertex t i with hg
  obtain ⟨rg, hrg⟩ := hline g ((convex_convexHull ℝ _).sum_mem (fun _ _ => by norm_num)
    (by simp) fun i _ => subset_convexHull ℝ _ (mem_range_self i))
  set r := (1 - u) * ra + u * rb with hr
  obtain ⟨y, hy, ry, hry, κ, hκ, hκr⟩ : ∃ y ∈ convexHull ℝ (range (W.vertex t)), ∃ ry, y.1 = ℓ ry ∧
      ∃ κ ∈ Ico (0 : ℝ) 1, r = (1 - κ) * rg + κ * ry := by
    rcases eq_or_ne rg r with h | h
    · exact ⟨a, ha, ra, hra, 0, by simp, by rw [h]; ring⟩
    -- the endpoint on the other side of the aimed point
    have split : ∀ lo hi : ℝ, lo < r → r < hi →
        (rg < r → ∃ κ ∈ Ico (0 : ℝ) 1, r = (1 - κ) * rg + κ * hi) ∧
          (r < rg → ∃ κ ∈ Ico (0 : ℝ) 1, r = (1 - κ) * rg + κ * lo) := by
      refine fun lo hi hlo hhi => ⟨fun hgr => ⟨(r - rg) / (hi - rg), ?_, ?_⟩,
        fun hgr => ⟨(rg - r) / (rg - lo), ?_, ?_⟩⟩
      · exact ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
      · have : hi - rg ≠ 0 := by linarith
        field_simp; ring
      · exact ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
      · have : rg - lo ≠ 0 := by linarith
        field_simp; ring
    rcases lt_or_gt_of_ne hrab with hlt | hlt
    · have hs := split ra rb (by rw [hr]; nlinarith [hu.1, hu.2]) (by rw [hr]; nlinarith [hu.1, hu.2])
      rcases lt_or_gt_of_ne h with hg' | hg'
      · exact ⟨b, hb, rb, hrb, hs.1 hg'⟩
      · exact ⟨a, ha, ra, hra, hs.2 hg'⟩
    · have hs := split rb ra (by rw [hr]; nlinarith [hu.1, hu.2]) (by rw [hr]; nlinarith [hu.1, hu.2])
      rcases lt_or_gt_of_ne h with hg' | hg'
      · exact ⟨a, ha, ra, hra, hs.1 hg'⟩
      · exact ⟨b, hb, rb, hrb, hs.2 hg'⟩
  obtain ⟨w, hw, hws, hwe⟩ := key y hy κ hκ
  refine ⟨w, hw, hws, ?_⟩
  rw [hwe, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, hrg, hry, hra, hrb]
  simp only [hℓ, AffineMap.lineMap_apply_module, smul_add, smul_smul]
  linear_combination (norm := module)
    hκr • (Γ.tail e - Γ.head e) - hr • (Γ.tail e - Γ.head e)

/-- Segments through one point of a line, all in that line, are at most two. -/
theorem card_segmentsThrough_le_two {a b : ℝ × ℝ} (hab : a ≠ b) {p : ℝ × ℝ}
    (h : ∀ f ∈ Γ.segmentsThrough p, ∃ r s : ℝ, Γ.tail f = AffineMap.lineMap a b r ∧
      Γ.head f = AffineMap.lineMap a b s) : (Γ.segmentsThrough p).card ≤ 2 := by
  classical
  by_contra hlt
  obtain ⟨f, hf, f', hf', f'', hf'', h₁, h₂, h₃⟩ := Finset.two_lt_card.1 (not_le.1 hlt)
  have hinj := AffineMap.lineMap_injective ℝ hab
  have dir : ∀ f ∈ Γ.segmentsThrough p, ∃ r₀ r : ℝ, p = AffineMap.lineMap a b r₀ ∧ r ≠ r₀ ∧
      segment ℝ (Γ.tail f) (Γ.head f) = AffineMap.lineMap a b '' uIcc r₀ r ∧
      ({Γ.tail f, Γ.head f} : Set (ℝ × ℝ)) ⊆
        {AffineMap.lineMap a b r₀, AffineMap.lineMap a b r} := by
    intro f hf
    obtain ⟨r, s, hr, hs⟩ := h f hf
    have him : segment ℝ (Γ.tail f) (Γ.head f) = AffineMap.lineMap a b '' uIcc r s := by
      rw [hr, hs, ← segment_eq_uIcc, image_segment]
    rcases PlaneWeb.mem_segmentsThrough.1 hf with h' | h'
    · exact ⟨r, s, by rw [← h', hr], fun e => Γ.tail_ne_head f (by rw [hr, hs, e]), him,
        by rw [hr, hs]⟩
    · exact ⟨s, r, by rw [← h', hs], fun e => Γ.tail_ne_head f (by rw [hr, hs, e]),
        by rw [him, uIcc_comm], by rw [hr, hs, pair_comm]⟩
  obtain ⟨r₀, r, hp, hr, e, se⟩ := dir f hf
  obtain ⟨r₁, r', hp', hr', e', se'⟩ := dir f' hf'
  obtain ⟨r₂, r'', hp'', hr'', e'', -⟩ := dir f'' hf''
  obtain rfl : r₁ = r₀ := hinj (hp'.symm.trans hp)
  obtain rfl : r₂ = r₁ := hinj (hp''.symm.trans hp')
  clear hp' hp''
  have overlap : ∀ {g g' : Fin Γ.numEdges} {x x' : ℝ}, g ≠ g' → x ≠ r₂ → x' ≠ r₂ →
      segment ℝ (Γ.tail g) (Γ.head g) = AffineMap.lineMap a b '' uIcc r₂ x ∧
        ({Γ.tail g, Γ.head g} : Set (ℝ × ℝ)) ⊆
          {AffineMap.lineMap a b r₂, AffineMap.lineMap a b x} →
      segment ℝ (Γ.tail g') (Γ.head g') = AffineMap.lineMap a b '' uIcc r₂ x' →
      0 < (x - r₂) * (x' - r₂) → False := by
    intro g g' x x' hgg hx hx' ⟨eg, ends⟩ eg' hpos
    set m := r₂ + (x - r₂) * (min |x - r₂| |x' - r₂| / (2 * |x - r₂|)) with hm
    set m' := r₂ + (x - r₂) * (min |x - r₂| |x' - r₂| / (3 * |x - r₂|)) with hm'
    have habs : 0 < |x - r₂| := abs_pos.2 (sub_ne_zero.2 hx)
    have hmin : 0 < min |x - r₂| |x' - r₂| := lt_min habs (abs_pos.2 (sub_ne_zero.2 hx'))
    have mem : ∀ c : ℝ, 2 ≤ c →
        r₂ + (x - r₂) * (min |x - r₂| |x' - r₂| / (c * |x - r₂|)) ∈ uIcc r₂ x ∩ uIcc r₂ x' ∧
        r₂ + (x - r₂) * (min |x - r₂| |x' - r₂| / (c * |x - r₂|)) ≠ r₂ ∧
        r₂ + (x - r₂) * (min |x - r₂| |x' - r₂| / (c * |x - r₂|)) ≠ x := by
      intro c hc
      rcases (mul_pos_iff.1 hpos) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos h1, abs_of_pos h2, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
        set k := min (x - r₂) (x' - r₂) with hk
        have : (x - r₂) * (k / (c * (x - r₂))) = k / c := by field_simp
        rw [this]
        have hk1 : k ≤ x - r₂ := min_le_left _ _
        have hk2 : k ≤ x' - r₂ := min_le_right _ _
        have hk0 : 0 < k := lt_min h1 h2
        have hkc : k / c ≤ k / 2 := div_le_div_of_nonneg_left hk0.le two_pos hc
        have hkp : 0 < k / c := div_pos hk0 (by linarith)
        exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, by linarith, by linarith⟩
      · rw [abs_of_neg h1, abs_of_neg h2, uIcc_of_ge (by linarith), uIcc_of_ge (by linarith)]
        set k := min (-(x - r₂)) (-(x' - r₂)) with hk
        have : (x - r₂) * (k / (c * -(x - r₂))) = -(k / c) := by
          field_simp [(show x - r₂ ≠ 0 by linarith)]
        rw [this]
        have hk1 : k ≤ -(x - r₂) := min_le_left _ _
        have hk2 : k ≤ -(x' - r₂) := min_le_right _ _
        have hk0 : 0 < k := lt_min (by linarith) (by linarith)
        have hkc : k / c ≤ k / 2 := div_le_div_of_nonneg_left hk0.le two_pos hc
        have hkp : 0 < k / c := div_pos hk0 (by linarith)
        exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, by linarith, by linarith⟩
    obtain ⟨⟨hmx, hmx'⟩, hmr, hmne⟩ := mem 2 le_rfl
    have hseg : AffineMap.lineMap a b m ∈
        segment ℝ (Γ.tail g) (Γ.head g) ∩ segment ℝ (Γ.tail g') (Γ.head g') :=
      ⟨eg ▸ mem_image_of_mem _ hmx, eg' ▸ mem_image_of_mem _ hmx'⟩
    rcases ends (Γ.meet g g' hgg hseg).1 with h' | h'
    · exact hmr (hinj h')
    · exact hmne (hinj h')
  rcases lt_or_gt_of_ne hr with s | s <;> rcases lt_or_gt_of_ne hr' with s' | s' <;>
    rcases lt_or_gt_of_ne hr'' with s'' | s''
  all_goals first
    | exact overlap h₁ hr hr' ⟨e, se⟩ e' (mul_pos (by linarith) (by linarith))
    | exact overlap h₁ hr hr' ⟨e, se⟩ e' (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    | exact overlap h₂ hr hr'' ⟨e, se⟩ e'' (mul_pos (by linarith) (by linarith))
    | exact overlap h₂ hr hr'' ⟨e, se⟩ e'' (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    | exact overlap h₃ hr' hr'' ⟨e', se'⟩ e'' (mul_pos (by linarith) (by linarith))
    | exact overlap h₃ hr' hr'' ⟨e', se'⟩ e'' (mul_pos_of_neg_of_neg (by linarith) (by linarith))

/-- **One set of pigments over a triangle:** a colouring takes one value on the segments under
it. -/
theorem colouring_eq_of_isOver (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    {N : ℕ} {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ)
    {t : Fin W.numTriangles} {e f : Fin Γ.numEdges} (he : IsOver U W t e) (hf : IsOver U W t f) :
    γ e = γ f := by
  classical
  obtain ⟨qe, hqe, houte, hve, hae⟩ := id he
  obtain ⟨qf, hqf, houtf, hvf, haf⟩ := id hf
  set a := wallPoint (Γ.tail e) (Γ.head e) qe with ha
  set b := wallPoint (Γ.tail f) (Γ.head f) qf with hb
  have honly : ∀ (g : Fin Γ.numEdges) (q : ℝ), q ∈ Ioo (0 : ℝ) 1 → ∀ g',
      AffineMap.lineMap (Γ.tail g) (Γ.head g) q ∈ segment ℝ (Γ.tail g') (Γ.head g') → g' = g := by
    intro g q hq g' hm
    by_contra hne
    rcases (Γ.meet g g' (Ne.symm hne) ⟨by
      rw [segment_eq_image_lineMap]; exact ⟨q, Ioo_subset_Icc_self hq, rfl⟩, hm⟩).1 with h | h
    · exact hq.1.ne' (AffineMap.lineMap_injective ℝ (Γ.tail_ne_head g)
        (by rw [AffineMap.lineMap_apply_zero]; exact h))
    · exact hq.2.ne (AffineMap.lineMap_injective ℝ (Γ.tail_ne_head g)
        (by rw [AffineMap.lineMap_apply_one]; exact h))
  by_cases hab : a.1 = b.1
  · refine congrArg γ (honly f qf.1 hqf.1 e ?_)
    rw [segment_eq_image_lineMap]
    exact ⟨qe.1, Ioo_subset_Icc_self hqe.1, hab⟩
  by_contra hne
  set C : Set (Fin Γ.numEdges) → Set ℝ := fun S => ⋃ g ∈ S,
    (fun u : ℝ => (1 - u) • a.1 + u • b.1) ⁻¹' segment ℝ (Γ.tail g) (Γ.head g) with hC
  have hclosed : ∀ S, IsClosed (C S) := fun S => S.toFinite.isClosed_biUnion fun g _ =>
    ((convexHull_pair (𝕜 := ℝ) (Γ.tail g) (Γ.head g)) ▸
      (Set.toFinite _).isClosed_convexHull (𝕜 := ℝ)).preimage (by fun_prop)
  have hcov : Icc (0 : ℝ) 1 ⊆ C {g | γ g = γ e} ∪ C {g | γ g ≠ γ e} := fun u hu => by
    have hmem : (1 - u) • a + u • b ∈ convexHull ℝ (range (W.vertex t)) :=
      convex_convexHull ℝ _ hae haf (by linarith [hu.2]) hu.1 (by ring)
    obtain ⟨g, hg⟩ := mem_iUnion.1 (hW.2.2.1 t (he.leaves hW) hmem).1.1
    simp only [Prod.fst_add, Prod.smul_fst] at hg
    by_cases hge : γ g = γ e
    · exact Or.inl (mem_biUnion (x := g) hge hg)
    · exact Or.inr (mem_biUnion (x := g) hge hg)
  have hseg : ∀ (g : Fin Γ.numEdges) (q : ℝ × ℝ), q.1 ∈ Ioo (0 : ℝ) 1 →
      (wallPoint (Γ.tail g) (Γ.head g) q).1 ∈ segment ℝ (Γ.tail g) (Γ.head g) := fun g q hq => by
    rw [segment_eq_image_lineMap]
    exact ⟨q.1, Ioo_subset_Icc_self hq, rfl⟩
  have hne0 : (0 : ℝ) ∈ C {g | γ g = γ e} :=
    mem_iUnion₂.2 ⟨e, rfl, by simpa using hseg e qe hqe.1⟩
  have hne1 : (1 : ℝ) ∈ C {g | γ g ≠ γ e} :=
    mem_iUnion₂.2 ⟨f, Ne.symm hne, by simpa using hseg f qf hqf.1⟩
  obtain ⟨u, hu, hu₁, hu₂⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc _ _ (hclosed _)
    (hclosed _) hcov ⟨0, ⟨le_rfl, zero_le_one⟩, hne0⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, hne1⟩
  obtain ⟨g₁, hg₁, hm₁⟩ := mem_iUnion₂.1 hu₁
  obtain ⟨g₂, hg₂, hm₂⟩ := mem_iUnion₂.1 hu₂
  simp only [mem_preimage] at hm₁ hm₂
  set p := (1 - u) • a.1 + u • b.1 with hp
  have hg : g₁ ≠ g₂ := fun h => hg₂ (h ▸ hg₁)
  obtain ⟨hp₁, hp₂⟩ := Γ.meet g₁ g₂ hg ⟨hm₁, hm₂⟩
  have hs₁ : g₁ ∈ Γ.segmentsThrough p :=
    PlaneWeb.mem_segmentsThrough.2 (hp₁.imp (fun h => h.symm) fun h => (Eq.symm h))
  have hs₂ : g₂ ∈ Γ.segmentsThrough p :=
    PlaneWeb.mem_segmentsThrough.2 (hp₂.imp (fun h => h.symm) fun h => (Eq.symm h))
  have hu0 : u ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hu.1 fun h => ?_, lt_of_le_of_ne hu.2 fun h => ?_⟩
    · have hpa : p = a.1 := by rw [hp, ← h]; simp
      exact hg ((honly e qe.1 hqe.1 g₁ (by rw [hpa] at hm₁; exact hm₁)).trans (honly e qe.1 hqe.1 g₂ (by rw [hpa] at hm₂; exact hm₂)).symm)
    · have hpb : p = b.1 := by rw [hp, h]; simp
      exact hg ((honly f qf.1 hqf.1 g₁ (by rw [hpb] at hm₁; exact hm₁)).trans (honly f qf.1 hqf.1 g₂ (by rw [hpb] at hm₂; exact hm₂)).symm)
  obtain ⟨w, hw, hws, hwp⟩ := exists_interior_over hW he hae haf hab hu0
  rw [← hp] at hwp
  have hpline : ∀ g ∈ Γ.segmentsThrough p, p ∉ U → ∃ r s : ℝ,
      Γ.tail g = AffineMap.lineMap (Γ.tail e) (Γ.head e) r ∧
      Γ.head g = AffineMap.lineMap (Γ.tail e) (Γ.head e) s := by
    intro g hg' hpU
    have hgout : Γ.tail g ∉ U ∨ Γ.head g ∉ U :=
      (PlaneWeb.mem_segmentsThrough.1 hg').imp (fun h => by rw [h]; exact hpU)
        fun h => by rw [h]; exact hpU
    have hxg : (∑ i, w i • W.vertex t i).1 ∈ segment ℝ (Γ.tail g) (Γ.head g) := by
      rw [hwp]
      rcases PlaneWeb.mem_segmentsThrough.1 hg' with h | h <;> rw [← h]
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    have hxh : (∑ i, w i • W.vertex t i).2 ∈ Icc (0 : ℝ) 1 :=
      (hW.2.2.1 t (he.leaves hW) ((convex_convexHull ℝ _).sum_mem (fun i _ => (hw i).le) hws
        fun i _ => subset_convexHull ℝ _ (mem_range_self i))).2
    obtain ⟨t', ht', hxt'⟩ := exists_isOver_mem hW hU hΓ hgout hxg hxh
    obtain rfl := eq_of_interior_mem hw hws hxt'
    obtain ⟨qg, hqg, houtg, -, hmg⟩ := ht'
    have conv : ∀ (r₁ r₂ : ℝ), r₁ ≠ r₂ → ∀ (A B : ℝ × ℝ) (s₁ s₂ : ℝ),
        AffineMap.lineMap (Γ.tail g) (Γ.head g) r₁ = AffineMap.lineMap A B s₁ →
        AffineMap.lineMap (Γ.tail g) (Γ.head g) r₂ = AffineMap.lineMap A B s₂ →
        ∀ r, AffineMap.lineMap (Γ.tail g) (Γ.head g) r =
          AffineMap.lineMap A B (s₁ + (r - r₁) / (r₂ - r₁) * (s₂ - s₁)) := by
      intro r₁ r₂ hr A B s₁ s₂ h₁ h₂ r
      simp only [AffineMap.lineMap_apply_module'] at h₁ h₂ ⊢
      have hd : (r₂ - r₁) • (Γ.head g - Γ.tail g) = (s₂ - s₁) • (B - A) := by
        linear_combination (norm := module) h₂ - h₁
      have hr' : r₂ - r₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hr)
      have hsplit : (r - r₁) • (Γ.head g - Γ.tail g) =
          ((r - r₁) / (r₂ - r₁) * (s₂ - s₁)) • (B - A) := by
        rw [mul_smul, ← hd, smul_smul, div_mul_cancel₀ _ hr']
      linear_combination (norm := module) h₁ + hsplit
    obtain ⟨i, j, hij⟩ : ∃ i j, (W.vertex t i).1 ≠ (W.vertex t j).1 := by
      by_contra hno
      push Not at hno
      refine hab ((?_ : a.1 = (W.vertex t 0).1).trans (?_ : b.1 = (W.vertex t 0).1).symm) <;>
      · refine convexHull_min (t := {v : (ℝ × ℝ) × ℝ | v.1 = (W.vertex t 0).1})
          (range_subset_iff.2 fun i => hno i 0) (fun v hv z hz α β _ _ hαβ => ?_) (by assumption)
        simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst] at hv hz ⊢
        rw [hv, hz, ← add_smul, hαβ, one_smul]
    obtain ⟨ri, hri⟩ := exists_wallPoint_eq hW hqg.1 houtg hmg rfl i
    obtain ⟨rj, hrj⟩ := exists_wallPoint_eq hW hqg.1 houtg hmg rfl j
    obtain ⟨si, hsi⟩ := exists_wallPoint_eq hW hqe.1 houte hae rfl i
    obtain ⟨sj, hsj⟩ := exists_wallPoint_eq hW hqe.1 houte hae rfl j
    have hr : ri.1 ≠ rj.1 := fun h => hij (by rw [hri, hrj]; simp [wallPoint, h])
    have c := conv ri.1 rj.1 hr (Γ.tail e) (Γ.head e) si.1 sj.1
      (congrArg Prod.fst (hri.symm.trans hsi)) (congrArg Prod.fst (hrj.symm.trans hsj))
    exact ⟨_, _, by simpa using c 0, by simpa using c 1⟩
  have hdeg : (Γ.segmentsThrough p).card = 2 := by
    have h3 := Γ.degree p (by
      rcases PlaneWeb.mem_segmentsThrough.1 hs₁ with h | h
      exacts [Or.inl ⟨_, h⟩, Or.inr ⟨_, h⟩])
    simp only [Finset.mem_insert, Finset.mem_singleton] at h3
    rcases h3 with h3 | h3
    · exact h3
    · exfalso
      by_cases hpU : p ∈ U
      · refine hΓ.not_isVertex p hpU ?_ h3
        have hmem : (1 - u) • a + u • b ∈ convexHull ℝ (range (W.vertex t)) :=
          convex_convexHull ℝ _ hae haf (by linarith [hu.2]) hu.1 (by ring)
        simpa [hp] using (hW.2.2.1 t (he.leaves hW) hmem).1.2
      · have := card_segmentsThrough_le_two (Γ := Γ) (Γ.tail_ne_head e)
          (fun g hg' => hpline g hg' hpU)
        exact absurd this (by
          rw [show (Γ.segmentsThrough p).card = 3 from h3]; norm_num)
  exact hg₂ ((hγ.eq_of_card_two hs₁ hdeg g₂ hs₂).trans hg₁)

end FloerLinks.OneLine

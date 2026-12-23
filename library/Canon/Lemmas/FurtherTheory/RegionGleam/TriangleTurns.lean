/-
The turnings of pairs on a triangulated sheet.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.TriangleCharts

/-!
# Turnings on a triangulated sheet

Each triangle reads short pairs by a product in its chart: of the side values of the lifts when it
reaches the boundary, of the normal coordinates otherwise.  Away from the exceptional points the
product does not turn round a triangle, it does not turn on the boundary, and round an exceptional
point it turns `4 π c` in all along the rim.

## Main definitions and results

* `FurtherTheory.RegionGleam.TriangleCharts.triangles`: the triangles.
* `FurtherTheory.RegionGleam.TriangleCharts.product`: the product of a triangle.
* `FurtherTheory.RegionGleam.TriangleCharts.side_cases`: boundary and interior sides.
* `FurtherTheory.RegionGleam.TriangleCharts.eventually_loop`: no turning round a triangle.
* `FurtherTheory.RegionGleam.TriangleCharts.eventually_star`: turning round an exceptional point.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex
open Complex (segTurn)
open scoped Real

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {J : Type*}
  {P : J → (Fin k → ℝ) → ℝ → Sym2 E} {S : Finset (Fin k → ℝ)} {c : J → (Fin k → ℝ) → ℝ}
  {v w y x : Fin k → ℝ} {t : Finset (Fin k → ℝ)}

namespace TriangleCharts

/-- The triangles of the triangulation. -/
def triangles (TC : TriangleCharts ω X C f P S c) : Finset (Finset (Fin k → ℝ)) := by
  classical exact TC.isSurface.finite.toFinset.filter fun t => t.card = 3

open scoped Classical in
/-- The product by which a triangle reads the short pairs. -/
def product (TC : TriangleCharts ω X C f P S c) (j : J) (t : Finset (Fin k → ℝ)) (s : ℝ) :
    (Fin k → ℝ) → ℂ :=
  if ∃ v ∈ t, v ∈ (C.boundary 2).space then
    liftProduct (TC.kind t) (TC.fst j t) (TC.snd j t) s
  else fun z => pairProduct (TC.chart t) (P j z s)

variable (TC : TriangleCharts ω X C f P S c)

/-- Membership of the triangles. -/
theorem mem_triangles : t ∈ TC.triangles ↔ t ∈ TC.K.faces ∧ t.card = 3 := by
  classical simp [triangles]

/-- The corners of a listed triangle. -/
theorem spec (ht : ({v, w, y} : Finset (Fin k → ℝ)) ∈ TC.triangles) :
    ({v, w, y} : Finset (Fin k → ℝ)) ∈ TC.K.faces ∧
      IsSheetChart ω X C f (TC.chart {v, w, y}) (TC.kind {v, w, y}) (TC.region {v, w, y})
        (TC.domain {v, w, y}) ∧
      convexHull ℝ {v, w, y} ⊆ TC.domain {v, w, y} ∧ convexHull ℝ {v, w, y} ⊆ C.space := by
  obtain ⟨hf, h3⟩ := TC.mem_triangles.1 ht
  obtain ⟨hN, -⟩ := TC.near _ hf h3 _ hf h3 ⟨v, by simp, by simp⟩
  have hN' : convexHull ℝ {v, w, y} ⊆ TC.domain {v, w, y} := by simpa using hN
  exact ⟨hf, TC.isChart _ hf h3, hN', hN'.trans (TC.isChart _ hf h3).subset⟩

/-- An exceptional point of a triangle is one of its corners. -/
theorem mem_of_mem_hull (ht : t ∈ TC.K.faces) {z : Fin k → ℝ}
    (hz : z ∈ convexHull ℝ (t : Set (Fin k → ℝ))) (hzS : z ∈ S) : z ∈ t := by
  by_contra hzt
  have := TC.K.inter_subset_convexHull ht (TC.vertex z hzS) ⟨hz, subset_convexHull ℝ _ (by simp)⟩
  have he : ((t : Set (Fin k → ℝ)) ∩ ({z} : Finset (Fin k → ℝ))) = ∅ := by
    ext q; simp only [mem_inter_iff, Finset.mem_coe, Finset.coe_singleton, mem_singleton_iff,
      mem_empty_iff_false, iff_false, not_and]
    exact fun hq e => hzt (e ▸ hq)
  rw [he, convexHull_empty] at this
  exact this

/-- A triangle at an exceptional point avoids the boundary. -/
theorem notMem_boundary (ht : t ∈ TC.K.faces) (hxt : x ∈ t) (hxS : x ∈ S) {z : Fin k → ℝ}
    (hz : z ∈ convexHull ℝ (t : Set (Fin k → ℝ))) : z ∉ (C.boundary 2).space := fun hzB => by
  have h := mem_convexHull_boundary_corners ht hz (TC.boundary_eq ▸ hzB)
  rw [show {q | q ∈ t ∧ q ∈ (TC.K.boundary 2).space} = ∅ from eq_empty_of_forall_notMem fun q hq =>
    ((TC.apart t ht x hxt hxS q hq.1).2) (TC.boundary_eq ▸ hq.2), convexHull_empty] at h
  exact h

/-- Without exceptional corners a triangle misses the exceptional points. -/
theorem notMem_exceptional (ht : t ∈ TC.K.faces) (hS : ∀ q ∈ t, q ∉ S) {z : Fin k → ℝ}
    (hz : z ∈ convexHull ℝ (t : Set (Fin k → ℝ))) : z ∉ S := fun hzS =>
  hS z (TC.mem_of_mem_hull ht hz hzS) hzS

/-- A side with an interior end meets the boundary only in the other end. -/
theorem side_inter_boundary (ht : ({v, w, y} : Finset (Fin k → ℝ)) ∈ TC.triangles) (h1 : v ≠ w)
    (h2 : w ≠ y) (h3 : y ≠ v) (hw : w ∉ (C.boundary 2).space) :
    sidePart v w y ∩ (C.boundary 2).space ⊆ {v} ∧
      (v ∉ (C.boundary 2).space → Disjoint (sidePart v w y) (C.boundary 2).space) := by
  have := sidePart_inter_boundary (TC.spec ht).1 h1 h2 h3 (TC.boundary_eq.symm ▸ hw)
  rwa [TC.boundary_eq] at this

/-- **The sides.**  A side is a side of the boundary, in one triangle, or has an interior end and
is in two triangles. -/
theorem side_cases (ht : ({v, w, y} : Finset (Fin k → ℝ)) ∈ TC.triangles) (h1 : v ≠ w) :
    (v ∈ (C.boundary 2).space ∧ w ∈ (C.boundary 2).space ∧
      segment ℝ v w ⊆ (C.boundary 2).space ∧
      (TC.triangles.filter fun t => v ∈ t ∧ w ∈ t) = {{v, w, y}}) ∨
    ((v ∉ (C.boundary 2).space ∨ w ∉ (C.boundary 2).space) ∧ ∃ y', y' ≠ y ∧ y' ≠ v ∧ y' ≠ w ∧
      ({v, w, y'} : Finset (Fin k → ℝ)) ∈ TC.triangles ∧
      (TC.triangles.filter fun t => v ∈ t ∧ w ∈ t) = {{v, w, y}, {v, w, y'}}) := by
  classical
  have hvw : ({v, w} : Finset (Fin k → ℝ)) ∈ TC.K.faces :=
    TC.K.down_closed (TC.spec ht).1 (by intro z; simp; tauto) (Finset.insert_nonempty _ _)
  have hset : {t | t ∈ TC.K.faces ∧ ({v, w} : Finset (Fin k → ℝ)) ⊆ t ∧ t.card = 3} =
      ↑(TC.triangles.filter fun t => v ∈ t ∧ w ∈ t) := by
    ext t
    simp [TC.mem_triangles, Finset.insert_subset_iff]
    tauto
  have hmem : ({v, w, y} : Finset (Fin k → ℝ)) ∈ TC.triangles.filter fun t => v ∈ t ∧ w ∈ t :=
    Finset.mem_filter.2 ⟨ht, by simp, by simp⟩
  by_cases hb : ({v, w} : Finset (Fin k → ℝ)) ∈ (TC.K.boundary 2).faces
  · have h := ncard_triangles_boundary (Finset.card_pair h1) hb
    rw [hset, Set.ncard_coe_finset] at h
    obtain ⟨t', he⟩ := Finset.card_eq_one.1 h
    have hsp : ∀ z ∈ segment ℝ v w, z ∈ (C.boundary 2).space := fun z hz =>
      TC.boundary_eq ▸ mem_space_iff.2 ⟨_, hb, by rwa [Finset.coe_pair, convexHull_pair]⟩
    refine Or.inl ⟨hsp v (left_mem_segment ℝ v w), hsp w (right_mem_segment ℝ v w), hsp, ?_⟩
    rw [he] at hmem ⊢
    rw [Finset.mem_singleton.1 hmem]
  · have h := ncard_triangles_interior TC.isSurface hvw (Finset.card_pair h1) hb
    rw [hset, Set.ncard_coe_finset] at h
    refine Or.inr ⟨?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      exact hb (TC.boundary_face _ hvw (by simp [hcon.1, hcon.2]))
    obtain ⟨t', he⟩ := Finset.card_eq_one.1 (by rw [Finset.card_erase_of_mem hmem, h] :
      ((TC.triangles.filter fun t => v ∈ t ∧ w ∈ t).erase {v, w, y}).card = 1)
    obtain ⟨hne, ht', hvt, hwt⟩ : t' ≠ {v, w, y} ∧ t' ∈ TC.triangles ∧ v ∈ t' ∧ w ∈ t' := by
      have := he ▸ Finset.mem_singleton_self t'
      simpa [Finset.mem_erase, Finset.mem_filter] using this
    have hsub : ({v, w} : Finset (Fin k → ℝ)) ⊆ t' := by simp [Finset.insert_subset_iff, hvt, hwt]
    obtain ⟨y', hy'⟩ := Finset.card_eq_one.1 (by
      rw [Finset.card_sdiff_of_subset hsub, (TC.mem_triangles.1 ht').2, Finset.card_pair h1] :
      (t' \ {v, w}).card = 1)
    have hym : y' ∈ t' \ {v, w} := hy' ▸ Finset.mem_singleton_self y'
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hym
    have hte : t' = {v, w, y'} := by
      rw [← Finset.union_sdiff_of_subset hsub, hy']
      ext z; simp
    subst hte
    exact ⟨y', fun e => hne (by rw [e]), hym.2.1, hym.2.2, ht',
      by rw [← Finset.insert_erase hmem, he]⟩

variable [Finite J]

/-- **The products.**  For short times the product of a triangle without exceptional corners is
continuous on it, has no zeros and is real on the boundary. -/
theorem eventually_product (h : IsCutSurface X (regionAt X x₀) C f)
    (hP : ∀ j, ∀ q ∈ C.space, q ∉ S →
      IsPushOffAt W.space X C.space (C.boundary 2).space f (P j) q)
    (ht : t ∈ TC.triangles) (hS : ∀ q ∈ t, q ∉ S) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j,
      ContinuousOn (TC.product j t s) (convexHull ℝ (t : Set (Fin k → ℝ))) ∧
      (∀ z ∈ convexHull ℝ (t : Set (Fin k → ℝ)), TC.product j t s z ≠ 0) ∧
      ∀ z ∈ convexHull ℝ (t : Set (Fin k → ℝ)), z ∈ (C.boundary 2).space →
        (TC.product j t s z).im = 0 := by
  classical
  obtain ⟨hf, h3⟩ := TC.mem_triangles.1 ht
  obtain ⟨v, hv⟩ := TC.K.nonempty_of_mem_faces hf
  obtain ⟨hN, -⟩ := TC.near t hf h3 t hf h3 ⟨v, hv, hv⟩
  have hc := TC.isChart t hf h3
  refine eventually_all.2 fun j => ?_
  by_cases hb : ∃ q ∈ t, q ∈ (C.boundary 2).space
  · have hl := TC.lift t hf h3 hb j
    filter_upwards [Ioc_mem_nhdsGT hl.pos] with s hs
    rw [product, if_pos hb]
    exact ⟨(hl.continuousOn_liftProduct hs).mono hN, fun z hz => hl.liftProduct_ne_zero (hN hz) hs,
      fun z hz hzB => hl.liftProduct_im (hN hz) hzB hs⟩
  · have hdis : ∀ z ∈ convexHull ℝ (t : Set (Fin k → ℝ)), z ∉ (C.boundary 2).space :=
      fun z hz hzB => by
        have := mem_convexHull_boundary_corners hf hz (TC.boundary_eq ▸ hzB)
        rw [show {q | q ∈ t ∧ q ∈ (TC.K.boundary 2).space} = ∅ from eq_empty_of_forall_notMem
          fun q hq => hb ⟨q, hq.1, TC.boundary_eq ▸ hq.2⟩, convexHull_empty] at this
        exact this
    filter_upwards [hc.eventually_pairProduct h
      (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)) hN (disjoint_left.2 hdis)
      (fun z hz => hP j z (hc.subset (hN hz)) (TC.notMem_exceptional hf hS hz)) (U := W.space)
      fun z _ => self_mem_nhdsWithin] with s ⟨_, hcont, hne, _⟩
    rw [product, if_neg hb]
    exact ⟨hcont, hne, fun z hz hzB => absurd hzB (hdis z hz)⟩

/-- On a side off the boundary the product turns as the product of the normal coordinates. -/
theorem eventually_product_side (h : IsCutSurface X (regionAt X x₀) C f)
    (hP : ∀ j, ∀ q ∈ C.space, q ∉ S →
      IsPushOffAt W.space X C.space (C.boundary 2).space f (P j) q)
    (ht : ({v, w, y} : Finset (Fin k → ℝ)) ∈ TC.triangles) (h1 : v ≠ w) (h2 : w ≠ y) (h3 : y ≠ v)
    (hv : v ∉ (C.boundary 2).space) (hw : w ∉ (C.boundary 2).space) (hvS : v ∉ S) (hwS : w ∉ S) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j, segTurn (TC.product j {v, w, y} s) v w =
      segTurn (fun z => pairProduct (TC.chart {v, w, y}) (P j z s)) v w := by
  classical
  obtain ⟨hf, hc, hN, hC⟩ := TC.spec ht
  have hseg : segment ℝ v w ⊆ convexHull ℝ {v, w, y} :=
    segment_subset_convexHull (by simp) (by simp)
  have hB := (TC.side_inter_boundary ht h1 h2 h3 hw).2 hv
  have hvs : IsCompact (segment ℝ v w) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hvw : ({v, w} : Finset (Fin k → ℝ)) ∈ TC.K.faces :=
    TC.K.down_closed hf (by intro z; simp; tauto) (Finset.insert_nonempty _ _)
  refine eventually_all.2 fun j => ?_
  by_cases hb : ∃ q ∈ ({v, w, y} : Finset (Fin k → ℝ)), q ∈ (C.boundary 2).space
  · have hl := TC.lift _ hf (TC.mem_triangles.1 ht).2 hb j
    filter_upwards [Ioc_mem_nhdsGT hl.pos, eventually_pair_forall hvs (hseg.trans hC)
      (fun z hz => hP j z (hC (hseg hz)) (TC.notMem_exceptional hvw (by simp [hvS, hwS])
        (by rwa [Finset.coe_pair, convexHull_pair])))
      (p := fun _ e => e ∈ coreRegion (TC.chart {v, w, y}) (TC.kind {v, w, y}))
      fun z hz => tendsto_snd.eventually (hc.coreRegion_mem_nhds h (hN (hseg hz))
        (disjoint_left.1 hB (segment_subset_sidePart hz)))] with s hs hcore
    rw [product, if_pos hb]
    exact Complex.segTurn_congr fun z hz =>
      hl.liftProduct_eq hc.patch (hN (hseg hz)) hs fun e he => (hcore z hz e he).1
  · exact Eventually.of_forall fun s => by rw [product, if_neg hb]

/-- **No turning round a triangle** without exceptional corners, and none on the boundary. -/
theorem eventually_loop (h : IsCutSurface X (regionAt X x₀) C f)
    (hP : ∀ j, ∀ q ∈ C.space, q ∉ S →
      IsPushOffAt W.space X C.space (C.boundary 2).space f (P j) q)
    (ht : ({v, w, y} : Finset (Fin k → ℝ)) ∈ TC.triangles) (hvS : v ∉ S) (hwS : w ∉ S)
    (hyS : y ∉ S) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j,
      segTurn (TC.product j {v, w, y} s) v w + segTurn (TC.product j {v, w, y} s) w y +
          segTurn (TC.product j {v, w, y} s) y v = 0 ∧
        segTurn (TC.product j {v, w, y} s) w v = -segTurn (TC.product j {v, w, y} s) v w ∧
        (segment ℝ v w ⊆ (C.boundary 2).space →
          segTurn (TC.product j {v, w, y} s) v w = 0) := by
  filter_upwards [TC.eventually_product h hP ht (by simp [hvS, hwS, hyS])] with s hs j
  obtain ⟨hcont, hne, him⟩ := hs j
  simp only [Finset.coe_insert, Finset.coe_singleton] at hcont hne him
  have hseg : segment ℝ v w ⊆ convexHull ℝ {v, w, y} :=
    segment_subset_convexHull (by simp) (by simp)
  exact ⟨Complex.segTurn_triangle hcont hne,
    Complex.segTurn_symm (hcont.mono hseg) fun z hz => hne z (hseg hz), fun hB =>
      Complex.segTurn_eq_zero_of_im_eq_zero (hcont.mono hseg) (fun z hz => hne z (hseg hz))
        fun z hz => him z (hseg hz) (hB hz)⟩

/-- **The turning round an exceptional point.** -/
theorem eventually_star (h : IsCutSurface X (regionAt X x₀) C f)
    (hx : x ∈ S) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j,
      ∑ t ∈ TC.triangles.filter (x ∈ ·), rimSum x (fun v w =>
          Real.sign (paramDet (TC.chart t) f v w x) * segTurn (TC.product j t s) v w) t =
        4 * π * c j x := by
  classical
  set T := TC.triangles.filter (x ∈ ·)
  have hT : ∀ t ∈ T, t ∈ TC.K.faces ∧ t.card = 3 ∧ x ∈ t := fun t ht =>
    ⟨(TC.mem_triangles.1 (Finset.mem_filter.1 ht).1).1,
      (TC.mem_triangles.1 (Finset.mem_filter.1 ht).1).2, (Finset.mem_filter.1 ht).2⟩
  obtain ⟨t₀, ht₀, hxt₀, h30⟩ := TC.isSurface.exists_triangle _ (TC.vertex x hx)
  rw [Finset.singleton_subset_iff] at hxt₀
  have ht₀T : t₀ ∈ T := Finset.mem_filter.2 ⟨TC.mem_triangles.2 ⟨ht₀, h30⟩, hxt₀⟩
  set g := TC.chart t₀
  set N := TC.domain t₀
  have hc := TC.isChart t₀ ht₀ h30
  have hchart : ∀ t ∈ T, TC.chart t = g ∧ TC.domain t = N := fun t ht =>
    TC.centre t (hT t ht).1 (hT t ht).2.1 t₀ ht₀ h30 x hx (hT t ht).2.2 hxt₀
  have hxB : x ∉ (TC.K.boundary 2).space := fun hb =>
    (TC.apart t₀ ht₀ x hxt₀ hx x hxt₀).2 (TC.boundary_eq ▸ hb)
  have hstar : IsStarChart TC.K f g N x T := by
    refine ⟨fun t => by simp [T, TC.mem_triangles, and_assoc], fun v w hvw h1 h2 h3 => ?_,
      fun t ht => TC.near t₀ ht₀ h30 t (hT t ht).1 (hT t ht).2.1 ⟨x, hxt₀, (hT t ht).2.2⟩⟩
    have hm := Finset.mem_filter.1 hvw
    have ht' : ({v, x, w} : Finset (Fin k → ℝ)) ∈ TC.triangles := by
      rw [show ({v, x, w} : Finset (Fin k → ℝ)) = {v, w, x} by ext z; simp; tauto]; exact hm.1
    have hfil : T.filter (fun t => v ∈ t) = TC.triangles.filter fun t => v ∈ t ∧ x ∈ t := by
      simp only [T, Finset.filter_filter, and_comm]
    rcases TC.side_cases ht' h3.symm with ⟨-, hb, -⟩ | ⟨-, y', hy, hyv, hyx, -, he⟩
    · exact absurd (TC.boundary_eq.symm ▸ hb) hxB
    · rw [hfil, he, Finset.card_pair]
      intro e
      have : y' ∈ ({v, x, w} : Finset (Fin k → ℝ)) := e ▸ by simp
      simp [hy, hyv, hyx] at this
  choose ρ hρ hρN hρex using fun j => TC.exponent t₀ ht₀ h30 x hx hxt₀ j
  -- the rim keeps away from the point
  set R : Set (Fin k → ℝ) :=
    ⋃ t ∈ (↑T : Set (Finset (Fin k → ℝ))), convexHull ℝ (↑(t.erase x) : Set (Fin k → ℝ))
  have hRc : IsCompact R := T.finite_toSet.isCompact_biUnion fun t _ =>
    (t.erase x).finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hRN : R ⊆ N := iUnion₂_subset fun t ht =>
    (convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset x t))).trans
      (hstar.chart t ht).1
  have hxR : x ∉ R := fun hxR => by
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hxR
    have hne : (t.erase x).Nonempty :=
      Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hxt⟩)
    exact Finset.notMem_erase x t (TC.mem_of_mem_hull
      (TC.K.down_closed (hT t ht).1 (Finset.erase_subset x t) hne) hxt hx)
  have hxN : x ∈ N := (hstar.chart t₀ ht₀T).1 (subset_convexHull ℝ _ hxt₀)
  obtain ⟨δ, hδ, hδR⟩ : ∃ δ > 0, ∀ z ∈ R, δ ≤ ‖sheetParam g f z - sheetParam g f x‖ := by
    rcases R.eq_empty_or_nonempty with e | hne
    · exact ⟨1, one_pos, by simp [e]⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hRc.exists_isMinOn hne
      (f := fun z => ‖sheetParam g f z - sheetParam g f x‖)
      ((((hc.continuousOn_param h).mono hRN).sub continuousOn_const).norm)
    refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_), fun z hz => hmin hz⟩
    exact hxR (hc.injOn_param (hRN hz₀) hxN e ▸ hz₀)
  refine eventually_all.2 fun j => ?_
  filter_upwards [hρex j (min δ (ρ j)) ⟨lt_min hδ (hρ j), min_le_right _ _⟩]
    with s ⟨m, l, hm, hl, hF⟩
  have hprod : ∀ t ∈ T, TC.product j t s = fun z => pairProduct g (P j z s) := fun t ht => by
    have hnb : ¬∃ q ∈ t, q ∈ (C.boundary 2).space := fun ⟨q, hq, hqB⟩ =>
      (TC.apart t (hT t ht).1 x (hT t ht).2.2 hx q hq).2 hqB
    rw [product, if_neg hnb, (hchart t ht).1]
  have key := hstar.sum_star_turn hc ⟨t₀, ht₀T⟩ (lt_min hδ (hρ j)) hl
    (F := fun z => pairProduct g (P j z s)) fun v w ht h1 h2 h3 z hz => by
      have hzR : z ∈ R := mem_iUnion₂.2 ⟨_, ht, by
        rw [show ({v, w, x} : Finset (Fin k → ℝ)).erase x = {v, w} by
          ext q; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hq, rfl | rfl | rfl⟩ <;> simp_all
          · rintro (rfl | rfl) <;> simp [h3.symm, h2],
          Finset.coe_pair, convexHull_pair]
        exact hz⟩
      have hann : sheetParam g f z - sheetParam g f x ∈
          Complex.closedAnnulus (min δ (ρ j)) (ρ j) :=
        ⟨(min_le_left _ _).trans (hδR z hzR), hρN j z (hRN hzR)⟩
      exact ⟨hann, hF z (hRN hzR) hann⟩
  rw [Finset.sum_congr rfl fun t ht => by rw [hprod t ht, (hchart t ht).1], key, hm]
  ring

end TriangleCharts

end FurtherTheory.RegionGleam

end

/-
Flat pieces of one shape induce one map.
-/
import Canon.Lemmas.FloerLinks.FlatMap.SameShapeMatrix
import Canon.Lemmas.FloerLinks.OneLine.Twins
import Canon.Lemmas.FloerLinks.RootValue.Coordinates
import Canon.Lemmas.FloerLinks.RootValue.DiscPieces
import Canon.Lemmas.FloerLinks.RootValue.MoveValues
import Canon.Lemmas.FloerLinks.RootValue.RealisedEuler
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelMatrices

/-!
# Invariance of flat pieces

A foam that is a piece of thickness one in a strictly convex disc and walls outside, over a web
whose thick segments stay off the disc, has upright bindings over the vertices.  So two pieces
whose points are homeomorphic, fixing the rim and the two planes, give realisations of one shape,
which induce one map of state spaces.

## Main definitions

* `FloerLinks.FlatMap.pieceRim`: the points that a change of piece fixes.

## Main results

* `FloerLinks.FlatMap.hasUprightBindings_of_isRealizedBy`: realised pieces have upright
  bindings.
* `FloerLinks.FlatMap.foamMap_eq_of_relHomeomorph`: **pieces of one shape have one map**.
-/

open GlFoam GlFoam.Triangulation FoamCat Set Filter Topology

namespace FloerLinks.FlatMap

open Trace

variable {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {N : ℕ} {T T' : LocalTerm N}
  {W W' : FoamBetween Γ Γ'} {f g : Trace.Space → Trace.Space}

/-- The points that a change of piece fixes: those over a set `Z` of the plane, here where the web
leaves the disc, and the two planes. -/
def pieceRim (Z : Set (ℝ × ℝ)) : Set Trace.Space :=
  {x | x.1 ∈ Z ∨ x.2 = 0 ∨ x.2 = 1}

/-- A piece in a realisation is closed. -/
theorem isClosed_support_of_isRealizedBy (hW : T.IsRealizedBy U W) : IsClosed T.support := by
  have e : T.support = ⋃ p : {p : Fin W.numTriangles × Fin 3 // ∀ i, (W.vertex p.1 i).1 ∈ U},
      convexHull ℝ (range fun i => W.vertex p.1.1 (i + p.1.2)) := by
    ext x
    simp only [LocalTerm.support, hW.1, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨q, ⟨t, r, hloc, e, -⟩, hx⟩
      exact ⟨⟨(t, r), hloc⟩, e ▸ hx⟩
    · rintro ⟨⟨⟨t, r⟩, hloc⟩, hx⟩
      exact ⟨(fun i => W.vertex t (i + r), W.thickness (W.toFoam.facet t)),
        ⟨t, r, hloc, rfl, rfl⟩, hx⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun p => (finite_range _).isClosed_convexHull (𝕜 := ℝ)

/-- A piece in a realisation lies over the set. -/
theorem fst_mem_of_mem_support (hU : Convex ℝ U) (hW : T.IsRealizedBy U W) {x : Trace.Space}
    (hx : x ∈ T.support) : x.1 ∈ U := by
  obtain ⟨q, hq, hx⟩ := mem_iUnion₂.1 hx
  rw [hW.1] at hq
  obtain ⟨t, r, hloc, e, -⟩ := hq
  exact convexHull_min (t := Prod.fst ⁻¹' U) (range_subset_iff.2 fun i => by rw [e]; exact hloc _)
    (hU.linear_preimage (LinearMap.fst ℝ (ℝ × ℝ) ℝ)) hx

/-- The points of a triangle over a segment lie over its line. -/
theorem exists_lineMap_of_isOver (hW : OneLine.HasWalls U W) {t : Fin W.numTriangles}
    {e : Fin Γ.numEdges} (h : OneLine.IsOver U W t e) {x : Trace.Space}
    (hx : x ∈ convexHull ℝ (range (W.vertex t))) :
    ∃ r : ℝ, x.1 = AffineMap.lineMap (Γ.tail e) (Γ.head e) r := by
  obtain ⟨q, hq, hout, -, hmem⟩ := h
  refine convexHull_min (t := {v : Trace.Space | ∃ r : ℝ,
      v.1 = AffineMap.lineMap (Γ.tail e) (Γ.head e) r}) (range_subset_iff.2 fun i => ?_)
    (fun v ⟨r, hr⟩ w ⟨r', hr'⟩ α β _ _ hαβ => ⟨α * r + β * r', ?_⟩) hx
  · obtain ⟨q', hq'⟩ := OneLine.exists_wallPoint_eq hW hq.1 hout hmem rfl i
    exact ⟨q'.1, by rw [hq']; rfl⟩
  · simp only [AffineMap.lineMap_apply_module] at hr hr' ⊢
    simp only [Prod.fst_add, Prod.smul_fst, hr, hr']
    rw [show β = 1 - α from eq_sub_iff_add_eq'.2 hαβ]
    module

/-- Two segments do not leave a point in one direction. -/
theorem false_of_ray {p a a' : ℝ × ℝ} {e e' : Fin Γ.numEdges} (hne : e ≠ e') (ha : a ≠ p)
    (hs : segment ℝ (Γ.tail e) (Γ.head e) = segment ℝ p a)
    (hends : ({Γ.tail e, Γ.head e} : Set (ℝ × ℝ)) = {p, a})
    (hs' : segment ℝ (Γ.tail e') (Γ.head e') = segment ℝ p a') {κ : ℝ} (hκ : 0 < κ)
    (hray : a' - p = κ • (a - p)) : False := by
  set μ := min 1 κ / 2 with hμ
  have hμ0 : 0 < μ := half_pos (lt_min one_pos hκ)
  have hμ1 : μ < 1 := by rw [hμ]; linarith [min_le_left (1 : ℝ) κ]
  set m := p + μ • (a - p) with hm
  have h₁ : m ∈ segment ℝ (Γ.tail e) (Γ.head e) := hs ▸
    (convex_segment _ _).add_smul_sub_mem (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      ⟨hμ0.le, hμ1.le⟩
  have h₂ : m ∈ segment ℝ (Γ.tail e') (Γ.head e') := by
    rw [hs', hm,
      show μ • (a - p) = (μ / κ) • (a' - p) by rw [hray, smul_smul, div_mul_cancel₀ _ hκ.ne']]
    have h1 : μ / κ ≤ 1 := by
      rw [div_le_one hκ, hμ]
      linarith [min_le_right (1 : ℝ) κ]
    exact (convex_segment p a').add_smul_sub_mem (left_mem_segment ℝ _ _)
      (right_mem_segment ℝ _ _) ⟨(div_pos hμ0 hκ).le, h1⟩
  have hin := (Γ.meet e e' hne ⟨h₁, h₂⟩).1
  rw [hends, mem_insert_iff, mem_singleton_iff] at hin
  rcases hin with h | h
  · exact hμ0.ne' ((smul_eq_zero.1 (add_eq_left.1 h)).resolve_right (sub_ne_zero.2 ha))
  · have h0 : (μ - 1) • (a - p) = 0 := by
      rw [hm] at h
      linear_combination (norm := module) h
    linarith [(smul_eq_zero.1 h0).resolve_right (sub_ne_zero.2 ha)]

/-- A vertex is off the disc when the thick segments are. -/
theorem notMem_of_isVertex
    (hthick : ∀ e, Γ.thickness e ≠ 1 → segment ℝ (Γ.tail e) (Γ.head e) ∩ U = ∅) {p : ℝ × ℝ}
    (hp : Γ.IsVertex p) : p ∉ U := fun hpU => by
  obtain ⟨a, b, c, hA, -, -, -, -, hth⟩ := PlaneWeb.exists_split ((isVertex_iff p).1 hp)
  have := Γ.thickness_pos b
  have := Γ.thickness_pos c
  refine Set.eq_empty_iff_forall_notMem.1 (hthick a (by omega)) p ⟨?_, hpU⟩
  rcases PlaneWeb.mem_segmentsThrough.1
    (show a ∈ Γ.segmentsThrough p by simp [hA]) with h | h <;> rw [← h]
  exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]

/-- Over an inner point of the line over a vertex the walls of the segments there make a binding. -/
theorem exists_column_binding (hU : StrictConvex ℝ U) (hW : OneLine.HasWalls U W)
    (hΓ : OneLine.IsArcEnd U Γ) {p : ℝ × ℝ} (hp : Γ.IsVertex p) (hpU : p ∉ U) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) (hv : (p, z) ∉ points W.vertex) :
    ∃ s, ∃ θ ∈ Ioo (0 : ℝ) 1,
      tail W.vertex s + θ • (head W.vertex s - tail W.vertex s) = (p, z) ∧
        IsBinding W.vertex s ∧ facetsAlong W s = facetsAt W p := by
  classical
  have h := IsSpatial.of_isEmbedded W.embedded
  have hcard := (isVertex_iff p).1 hp
  -- over each segment a triangle goes from the point along it
  have spec : ∀ e ∈ Γ.segmentsThrough p, ∃ a t, a ≠ p ∧
      segment ℝ (Γ.tail e) (Γ.head e) = segment ℝ p a ∧
      ({Γ.tail e, Γ.head e} : Set (ℝ × ℝ)) = {p, a} ∧ OneLine.IsOver U W t e ∧
      (p, z) ∈ convexHull ℝ (range (W.vertex t)) ∧
      ∃ ε ∈ Ioc (0 : ℝ) 1, (p + ε • (a - p), z) ∈ convexHull ℝ (range (W.vertex t)) := by
    intro e he
    obtain ⟨a, hap, hs, hends⟩ := OneLine.segment_eq_from_end he
    have hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U :=
      (PlaneWeb.mem_segmentsThrough.1 he).imp (fun h : Γ.tail e = p => h.symm ▸ hpU)
        fun h : Γ.head e = p => h.symm ▸ hpU
    obtain ⟨t, ht, hpt, hε⟩ := OneLine.exists_isOver_towards hW hU hΓ hout
      (hs.symm ▸ left_mem_segment ℝ p a) (hs.symm ▸ right_mem_segment ℝ p a)
      (Ioo_subset_Icc_self hz)
    exact ⟨a, t, hap, hs, hends, ht, hpt, hε⟩
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.1 (by omega : 0 < (Γ.segmentsThrough p).card)
  obtain ⟨-, t₀, -⟩ := spec e₀ he₀
  have : Nonempty (Fin W.numTriangles) := ⟨t₀⟩
  choose! a t hap hseg hends hover hmem ε hε hεmem using spec
  -- the three are not in one upright plane
  have noLine : ∀ y : Trace.Space, y.1 ≠ p →
      (∀ e ∈ Γ.segmentsThrough p, y ∈ convexHull ℝ (range (W.vertex (t e)))) → False := by
    intro y hy hall
    have := OneLine.card_segmentsThrough_le_two (Γ := Γ) (p := p) hy.symm fun e he => by
      obtain ⟨r₀, hr₀⟩ := exists_lineMap_of_isOver hW (hover e he) (hmem e he)
      obtain ⟨r₁, hr₁⟩ := exists_lineMap_of_isOver hW (hover e he) (hall e he)
      have hr : r₁ - r₀ ≠ 0 := sub_ne_zero.2 fun e' => hy (by rw [hr₁, e']; exact hr₀.symm)
      simp only at hr₀
      refine ⟨(0 - r₀) / (r₁ - r₀), (1 - r₀) / (r₁ - r₀), ?_, ?_⟩ <;>
        rw [hr₀, hr₁, AffineMap.apply_lineMap (AffineMap.lineMap (Γ.tail e) (Γ.head e))
          r₀ r₁ _ |>.symm]
      · convert (AffineMap.lineMap_apply_zero (Γ.tail e) (Γ.head e)).symm using 2
        simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
        field_simp
        ring
      · convert (AffineMap.lineMap_apply_one (Γ.tail e) (Γ.head e)).symm using 2
        simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
        field_simp
        ring
    omega
  rcases IsSpatial.exists_weights_or_side (mem_iUnion.2 ⟨t e₀, hmem e₀ he₀⟩) hv with
    ⟨u, w, hw₀, hw, hx⟩ | ⟨s, θ, hθ, hx⟩
  · exfalso
    have heq : ∀ e ∈ Γ.segmentsThrough p, t e = u := fun e he =>
      h.eq_of_mem hw₀ hw (hx.symm ▸ hmem e he)
    refine noLine (p + ε e₀ • (a e₀ - p), z) (fun e => ?_) fun e he => by
      rw [heq e he, ← heq e₀ he₀]; exact hεmem e₀ he₀
    exact (smul_ne_zero (hε e₀ he₀).1.ne' (sub_ne_zero.2 (hap e₀ he₀))) (add_eq_left.1 e)
  -- the sides of the three along the edge at the point
  have hside : ∀ e ∈ Γ.segmentsThrough p, ∃ x ∈ sidesAlong W.vertex s, x.1 = t e := fun e he =>
    h.exists_side_of_mem hθ (hx.symm ▸ hmem e he)
  choose! x hxs hxt using hside
  have hupr : (tail W.vertex s).1 = p ∧ (head W.vertex s).1 = p := by
    refine ⟨?_, ?_⟩ <;> by_contra hne
    · refine noLine _ hne fun e he => ?_
      rw [← hxt e he]
      simpa using IsSpatial.mem_hull_of_mem_sidesAlong (hxs e he) (θ := 0) ⟨le_rfl, zero_le_one⟩
    · refine noLine _ hne fun e he => ?_
      rw [← hxt e he]
      simpa using IsSpatial.mem_hull_of_mem_sidesAlong (hxs e he) (θ := 1) ⟨zero_le_one, le_rfl⟩
  have hinj : InjOn x (Γ.segmentsThrough p : Set (Fin Γ.numEdges)) := by
    intro e he e' he' hee
    by_contra hne
    rw [Finset.mem_coe] at he he'
    set u := x e with hu
    have h₀ : (W.vertex u.1 u.2).1 = p ∧ (W.vertex u.1 (u.2 + 1)).1 = p := by
      rcases Sym2.eq_iff.1 (Finset.mem_filter.1 (hxs e he)).2 with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact ⟨(congrArg Prod.fst e₁).trans hupr.1, (congrArg Prod.fst e₂).trans hupr.2⟩
      · exact ⟨(congrArg Prod.fst e₁).trans hupr.2, (congrArg Prod.fst e₂).trans hupr.1⟩
    have hij : u.2 ≠ u.2 + 1 := by omega
    have hil : u.2 ≠ u.2 + 2 := by omega
    have hjl : u.2 + 1 ≠ u.2 + 2 := by omega
    have m₁ := OneLine.fst_mem_segment_of_upright hij hil hjl h₀.1 h₀.2
      ((hxt e he).symm ▸ hεmem e he)
    have m₂ := OneLine.fst_mem_segment_of_upright hij hil hjl h₀.1 h₀.2
      ((hee ▸ hxt e' he' : u.1 = t e').symm ▸ hεmem e' he')
    rw [segment_eq_image'] at m₁ m₂
    obtain ⟨ρ, hρ, k₁⟩ := m₁
    obtain ⟨ρ', hρ', k₂⟩ := m₂
    simp only [add_right_inj] at k₁ k₂
    have hρ0 : ρ ≠ 0 := fun e0 => by
      rw [e0, zero_smul] at k₁
      exact (hε e he).1.ne' ((smul_eq_zero.1 k₁.symm).resolve_right (sub_ne_zero.2 (hap e he)))
    have hρ0' : ρ' ≠ 0 := fun e0 => by
      rw [e0, zero_smul] at k₂
      exact (hε e' he').1.ne' ((smul_eq_zero.1 k₂.symm).resolve_right (sub_ne_zero.2 (hap e' he')))
    refine false_of_ray hne (hap e he) (hseg e he) (hends e he) (hseg e' he')
      (κ := ρ' * ε e / (ε e' * ρ)) (div_pos (mul_pos (lt_of_le_of_ne hρ'.1 hρ0'.symm) (hε e he).1)
        (mul_pos (hε e' he').1 (lt_of_le_of_ne hρ.1 hρ0.symm))) ?_
    refine smul_right_injective _ (mul_ne_zero (hε e' he').1.ne' hρ0) ?_
    simp only
    rw [smul_smul, mul_div_cancel₀ _ (mul_ne_zero (hε e' he').1.ne' hρ0)]
    linear_combination (norm := module) ρ' • k₁ - ρ • k₂
  have hle : 3 ≤ (sidesAlong W.vertex s).card :=
    hcard.symm.le.trans (Finset.card_le_card_of_injOn x hxs hinj)
  have himg : (Γ.segmentsThrough p).image x = sidesAlong W.vertex s :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hxs)
      (by rw [Finset.card_image_of_injOn hinj, hcard]; exact W.sides_le s)
  refine ⟨s, θ, hθ, hx, le_antisymm (W.sides_le s) hle, ?_⟩
  ext F
  simp only [facetsAlong, facetsAt, ← himg, Finset.mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e, he, by rw [hxt e he, (hover e he).facet_bottom hW]⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, ⟨e, he, rfl⟩, by rw [hxt e he, (hover e he).facet_bottom hW]⟩

/-- **Realised pieces have upright bindings**, when the piece has thickness one and the thick
segments stay off the disc. -/
theorem hasUprightBindings_of_isRealizedBy (hU : StrictConvex ℝ U) (hUc : IsClosed U)
    (hW : T.IsRealizedBy U W) (hΓ : OneLine.IsArcEnd U Γ)
    (hthick : ∀ e, Γ.thickness e ≠ 1 → segment ℝ (Γ.tail e) (Γ.head e) ∩ U = ∅)
    (hone : ∀ q ∈ T.pieces, q.2 = 1) : HasUprightBindings W := by
  classical
  have hwalls := RootValue.hasWalls_of_isRealizedBy hU hUc hW
  have hlocal : ∀ t, OneLine.IsLocal U W t → W.thickness (W.toFoam.facet t) = 1 := fun t ht =>
    hone (fun i => W.vertex t (i + 0), W.thickness (W.toFoam.facet t))
      (by rw [hW.1]; exact ⟨t, 0, ht, rfl, rfl⟩)
  refine ⟨fun s hs => ?_, fun p hp z hz hv => exists_column_binding hU hwalls hΓ hp
    (notMem_of_isVertex hthick hp) hz hv, fun t => ?_⟩
  swap
  · by_cases ht : OneLine.IsLocal U W t
    · exact Or.inr (hlocal t ht)
    · obtain ⟨e, -, he⟩ := RootValue.exists_bottomSide_of_out hU hUc hW
        (OneLine.exists_of_not_isLocal ht)
      exact Or.inl ⟨e, he⟩
  have h := IsSpatial.of_isEmbedded W.embedded
  -- every point of the binding is over a vertex
  have key : ∀ θ ∈ Ioo (0 : ℝ) 1,
      Γ.IsVertex (tail W.vertex s + θ • (head W.vertex s - tail W.vertex s)).1 := by
    intro θ hθ
    set x := tail W.vertex s + θ • (head W.vertex s - tail W.vertex s) with hx
    obtain ⟨d, ⟨hd, hde⟩, -⟩ := Foam.existsUnique_thick hs
    have hflow : W.thickness (W.toFoam.facet d.1) = W.thickness (W.toFoam.facet (W.prev d).1) +
        W.thickness (W.toFoam.facet (W.prev (W.prev d)).1) := W.flow d hd
    have := W.thickness_pos (W.toFoam.facet (W.prev d).1)
    have := W.thickness_pos (W.toFoam.facet (W.prev (W.prev d)).1)
    have hall : ∀ u ∈ sidesAlong W.vertex d, x ∈ convexHull ℝ (range (W.vertex u.1)) := fun u hu =>
      IsSpatial.mem_hull_of_mem_sidesAlong (Foam.sidesAlong_congr hde ▸ hu) ⟨hθ.1.le, hθ.2.le⟩
    have hdn : ¬ OneLine.IsLocal U W d.1 := fun hl => by have := hlocal _ hl; omega
    obtain ⟨e, he, hxe⟩ := OneLine.exists_isOver_segment hwalls hU
      (OneLine.exists_of_not_isLocal hdn) (hall d (mem_sidesAlong_self d))
    have hth := OneLine.thickness_of_isOver hwalls he
    have hxU : x.1 ∉ U := fun hU' =>
      Set.eq_empty_iff_forall_notMem.1 (hthick e (by omega)) _ ⟨hxe, hU'⟩
    by_contra hnv
    have same : ∀ u ∈ sidesAlong W.vertex d,
        W.thickness (W.toFoam.facet u.1) = Γ.thickness e := by
      intro u hu
      have hun : ¬ OneLine.IsLocal U W u.1 := fun hl => hxU (convexHull_min (t := Prod.fst ⁻¹' U)
        (range_subset_iff.2 hl) (hU.convex.linear_preimage (LinearMap.fst ℝ (ℝ × ℝ) ℝ)) (hall u hu))
      obtain ⟨e', he', hxe'⟩ := OneLine.exists_isOver_segment hwalls hU
        (OneLine.exists_of_not_isLocal hun) (hall u hu)
      rw [OneLine.thickness_of_isOver hwalls he']
      rcases eq_or_ne e e' with rfl | hne
      · rfl
      obtain ⟨m, m'⟩ := Γ.meet e e' hne ⟨hxe, hxe'⟩
      have hes : e ∈ Γ.segmentsThrough x.1 :=
        PlaneWeb.mem_segmentsThrough.2 (m.imp Eq.symm fun h => Eq.symm h)
      have hes' : e' ∈ Γ.segmentsThrough x.1 :=
        PlaneWeb.mem_segmentsThrough.2 (m'.imp Eq.symm fun h => Eq.symm h)
      have hdeg := Γ.degree x.1 (m.imp (fun h => ⟨e, h.symm⟩) fun h => ⟨e, Eq.symm h⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdeg
      obtain ⟨e'', hA, -, -, ht⟩ := PlaneWeb.exists_opposite hes (hdeg.resolve_right hnv)
      rw [hA, Finset.mem_insert, Finset.mem_singleton] at hes'
      rw [hes'.resolve_left hne.symm, ht]
    obtain ⟨hp₁, -, -⟩ := W.prev_of_binding d hd.1
    have s₁ := same _ (Foam.mem_sidesAlong.2 hp₁)
    have s₂ := same _ (Foam.mem_sidesAlong.2
      ((W.prev_of_binding _ (Foam.isBinding_prev hd.1)).1.trans hp₁))
    omega
  have hfix : (head W.vertex s).1 = (tail W.vertex s).1 := by
    by_contra hne
    refine Ioo_infinite (zero_lt_one (α := ℝ))
      ((Γ.points.finite_toSet.preimage (f := fun θ : ℝ =>
        (tail W.vertex s + θ • (head W.vertex s - tail W.vertex s)).1) fun θ _ θ' _ he => ?_).subset
          fun θ hθ => ?_)
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, add_right_inj] at he
      exact smul_left_injective ℝ (sub_ne_zero.2 hne) he
    · obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [(isVertex_iff _).1 (key θ hθ)]; norm_num :
        0 < (Γ.segmentsThrough (tail W.vertex s + θ • (head W.vertex s - tail W.vertex s)).1).card)
      simpa [PlaneWeb.points] using (PlaneWeb.mem_segmentsThrough.1 ha).imp
        (fun e => ⟨a, e⟩) fun e => ⟨a, e⟩
  refine ⟨hfix, ?_⟩
  simpa [hfix] using key (1 / 2) (by norm_num)

open Classical in
/-- A map of a piece, extended by the identity. -/
noncomputable def extendPiece (S : Set Trace.Space) (f : Trace.Space → Trace.Space)
    (x : Trace.Space) : Trace.Space :=
  if x ∈ S then f x else x

/-- **Realisations of pieces of one shape have one shape.** -/
theorem sameShape_of_isRealizedBy (hU : StrictConvex ℝ U) (hUc : IsClosed U)
    (hW : T.IsRealizedBy U W) (hW' : T'.IsRealizedBy U W') (hΓ : OneLine.IsArcEnd U Γ)
    (hthick : ∀ e, Γ.thickness e ≠ 1 → segment ℝ (Γ.tail e) (Γ.head e) ∩ U = ∅)
    (hone : ∀ q ∈ T.pieces, q.2 = 1) (hone' : ∀ q ∈ T'.pieces, q.2 = 1)
    (hf : IsRelHomeomorph (pieceRim (closure (webSupport Γ \ U))) T.support T'.support f g) :
    SameShape W W' (extendPiece T.support f) (extendPiece T'.support g) := by
  classical
  refine ⟨hasUprightBindings_of_isRealizedBy hU hUc hW hΓ hthick hone,
    hasUprightBindings_of_isRealizedBy hU hUc hW' hΓ hthick hone', ?_⟩
  rw [RootValue.foamSupport_of_isRealizedBy hU hW, RootValue.foamSupport_of_isRealizedBy hU hW']
  set C := closure ((webSupport Γ \ U) ×ˢ Icc (0 : ℝ) 1) with hC
  set Z := closure (webSupport Γ \ U) with hZ
  have hCrim : C ⊆ pieceRim Z := fun x hx => Or.inl (closure_minimal
    (s := (webSupport Γ \ U) ×ˢ Icc (0 : ℝ) 1) (t := Prod.fst ⁻¹' Z)
    (fun x hx => subset_closure hx.1) (isClosed_closure.preimage continuous_fst) hx)
  have fixed : ∀ {S S' : Set Trace.Space} {u v : Trace.Space → Trace.Space},
      IsRelHomeomorph (pieceRim Z) S S' u v → ∀ x ∈ pieceRim Z, extendPiece S u x = x := by
    intro S S' u v h x hx
    by_cases hS : x ∈ S
    · rw [extendPiece, if_pos hS]; exact h.fixes ⟨hS, hx⟩
    · rw [extendPiece, if_neg hS]
  have cont : ∀ {S S' : Set Trace.Space} {u v : Trace.Space → Trace.Space}, IsClosed S →
      IsRelHomeomorph (pieceRim Z) S S' u v → ContinuousOn (extendPiece S u) (S ∪ C) := by
    intro S S' u v hS h
    refine ContinuousOn.union_of_isClosed (h.continuousOn.congr fun x hx => if_pos hx)
      (continuousOn_id.congr fun x hx => fixed h x (hCrim hx)) hS isClosed_closure
  have maps : ∀ {S S' : Set Trace.Space} {u v : Trace.Space → Trace.Space},
      IsRelHomeomorph (pieceRim Z) S S' u v → MapsTo (extendPiece S u) (S ∪ C) (S' ∪ C) ∧
        LeftInvOn (extendPiece S' v) (extendPiece S u) (S ∪ C) := by
    intro S S' u v h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rcases hx with hx | hx
      · left
        rw [extendPiece, if_pos hx]
        exact h.mapsTo hx
      · exact Or.inr ((fixed h x (hCrim hx)).symm ▸ hx)
    · rcases hx with hx | hx
      · rw [extendPiece, extendPiece, if_pos hx, if_pos (h.mapsTo hx)]
        exact h.leftInvOn hx
      · rw [fixed h x (hCrim hx), fixed h.symm x (hCrim hx)]
  have hK : ∀ {R : LocalTerm N} {Δ : FoamBetween Γ Γ'} {S' : Set Trace.Space}
      {u v : Trace.Space → Trace.Space}, R.IsRealizedBy U Δ →
      IsRelHomeomorph (pieceRim Z) R.support S' u v →
      ∀ x ∈ fixedPoints Γ, extendPiece R.support u x = x := fun hR h x hx => by
    rcases hx with hv | hx
    · exact if_neg fun hS => notMem_of_isVertex hthick hv (fst_mem_of_mem_support hU.convex hR hS)
    · exact fixed h x (Or.inr hx)
  exact ⟨cont (isClosed_support_of_isRealizedBy hW) hf,
    cont (isClosed_support_of_isRealizedBy hW') hf.symm, (maps hf).1, (maps hf.symm).1,
    (maps hf).2, (maps hf.symm).2, fun x hx => hK hW hf x hx.2,
    fun x hx => hK hW' hf.symm x hx.2⟩

set_option maxSynthPendingDepth 3 in
/-- **Pieces of one shape have one map.**  Between two resolutions, realisations of two pieces of
thickness one without dots whose points are homeomorphic, fixing the rim and the planes, induce
one map of state spaces. -/
theorem foamMap_eq_of_relHomeomorph {D E : DrawnDiagram} {r : D.State} {r' : E.State}
    {W W' : FoamBetween (D.resolution r) (E.resolution r')} (hU : StrictConvex ℝ U)
    (hUc : IsClosed U) (hW : T.IsRealizedBy U W) (hW' : T'.IsRealizedBy U W')
    (hΓ : OneLine.IsArcEnd U (D.resolution r))
    (hthick : ∀ e, (D.resolution r).thickness e ≠ 1 →
      segment ℝ ((D.resolution r).tail e) ((D.resolution r).head e) ∩ U = ∅)
    (hone : ∀ q ∈ T.pieces, q.2 = 1) (hone' : ∀ q ∈ T'.pieces, q.2 = 1)
    (hd : T.dots = []) (hd' : T'.dots = [])
    (hf : IsRelHomeomorph (pieceRim (closure (webSupport (D.resolution r) \ U))) T.support
      T'.support f g) :
    StateSpace.foamMap N ℤ W = StateSpace.foamMap N ℤ W' := by
  have hM := (sameShape_of_isRealizedBy hU hUc hW hW' hΓ hthick hone hone' hf).colourMatrix_eq
    (N := N) (fun F => RootValue.decoration_eq_one_of_hasDots hW.2.2.2.2 hd F)
    fun F => RootValue.decoration_eq_one_of_hasDots hW'.2.2.2.2 hd' F
  rw [SlabFoam.colourMatrix_toSlab W (fun γ hγ => D.isFillable_resolution r γ hγ)
      fun γ hγ => E.isFillable_resolution r' γ hγ,
    SlabFoam.colourMatrix_toSlab W' (fun γ hγ => D.isFillable_resolution r γ hγ)
      fun γ hγ => E.isFillable_resolution r' γ hγ] at hM
  exact LinearMap.ext fun v => RootValue.stateVector_injective
    (by rw [RootValue.stateVector_foamMap, RootValue.stateVector_foamMap, hM])

end FloerLinks.FlatMap

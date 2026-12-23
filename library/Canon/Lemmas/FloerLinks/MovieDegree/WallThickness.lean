/-
The thicknesses of the walls of a foam that is trivial outside a disc.
-/
import Canon.FoamCategories.Lasagna.MoveFoams
import Canon.Lemmas.FloerLinks.MovieDegree.TwoThicknesses
import Canon.Lemmas.FloerLinks.TraceFacets
import Mathlib.Analysis.Convex.Strict
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Walls outside a disc

A foam between webs whose triangles off a strictly convex disc lie in the walls over the bottom
web and cover them has no binding inside a wall, as the three pages would lie in one plane.  So
its facets go up unchanged from the collar at the bottom, and the walls have the thicknesses of
the segments.

## Main definitions

* `FoamCat.WallsOutside`: what is used of such a foam.
* `FoamCat.webWalls`: the walls over the segments of one thickness that are not in the disc.

## Main results

* `FoamCat.WallsOutside.thicknessSet_two`, `FoamCat.WallsOutside.thicknessSet_one`: the two
  parts of such a foam.
-/

open GlFoam hiding Space
open GlFoam.Triangulation Set Filter Topology FloerLinks.Trace

noncomputable section

namespace FoamCat

/-- A quadratic polynomial with infinitely many zeros is zero. -/
theorem quad_eq_zero_of_infinite {α β γ : ℝ} {S : Set ℝ} (hS : S.Infinite)
    (h : ∀ r ∈ S, α + β * r + γ * r ^ 2 = 0) : α = 0 ∧ β = 0 ∧ γ = 0 := by
  obtain ⟨r₁, h₁, -⟩ := hS.exists_notMem_finset ∅
  obtain ⟨r₂, h₂, hn₂⟩ := hS.exists_notMem_finset {r₁}
  obtain ⟨r₃, h₃, hn₃⟩ := hS.exists_notMem_finset {r₁, r₂}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn₂ hn₃
  have e₂ : β + γ * (r₁ + r₂) = 0 := mul_left_cancel₀ (sub_ne_zero.2 hn₂)
    (by linear_combination h r₂ h₂ - h r₁ h₁)
  have e₃ : β + γ * (r₁ + r₃) = 0 := mul_left_cancel₀ (sub_ne_zero.2 hn₃.1)
    (by linear_combination h r₃ h₃ - h r₁ h₁)
  have hγ : γ = 0 := mul_left_cancel₀ (sub_ne_zero.2 hn₃.2) (by linear_combination e₃ - e₂)
  have hβ : β = 0 := by linear_combination e₂ - (r₁ + r₂) * hγ
  exact ⟨by linear_combination h r₁ h₁ - r₁ * hβ - r₁ ^ 2 * hγ, hβ, hγ⟩

/-- A line meets the boundary of a strictly convex set in finitely many points. -/
theorem finite_contacts {U : Set (ℝ × ℝ)} (hU : StrictConvex ℝ U) {a b : ℝ × ℝ} (hab : a ≠ b) :
    {s : ℝ | AffineMap.lineMap a b s ∈ U \ interior U}.Finite := by
  by_contra hS
  obtain ⟨r₁, h₁, -⟩ := Set.Infinite.exists_notMem_finset hS ∅
  obtain ⟨r₂, h₂, hn₂⟩ := Set.Infinite.exists_notMem_finset hS {r₁}
  obtain ⟨r₃, h₃, hn₃⟩ := Set.Infinite.exists_notMem_finset hS {r₁, r₂}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn₂ hn₃
  have key : ∀ x y z : ℝ, AffineMap.lineMap a b x ∈ U \ interior U →
      AffineMap.lineMap a b y ∈ U \ interior U → AffineMap.lineMap a b z ∈ U \ interior U →
      x < y → y < z → False := by
    intro x y z hx hy hz hxy hyz
    refine hy.2 (hU.openSegment_subset hx.1 hz.1
      (fun e => (hxy.trans hyz).ne (AffineMap.lineMap_injective ℝ hab e)) ?_)
    rw [← image_openSegment]
    exact ⟨y, by rw [openSegment_eq_Ioo (hxy.trans hyz)]; exact ⟨hxy, hyz⟩, rfl⟩
  rcases lt_or_gt_of_ne hn₂ with a₁ | a₁ <;> rcases lt_or_gt_of_ne hn₃.1 with a₂ | a₂ <;>
    rcases lt_or_gt_of_ne hn₃.2 with a₃ | a₃
  all_goals first
    | exact key _ _ _ h₁ h₂ h₃ (by linarith) (by linarith)
    | exact key _ _ _ h₁ h₃ h₂ (by linarith) (by linarith)
    | exact key _ _ _ h₂ h₁ h₃ (by linarith) (by linarith)
    | exact key _ _ _ h₂ h₃ h₁ (by linarith) (by linarith)
    | exact key _ _ _ h₃ h₁ h₂ (by linarith) (by linarith)
    | exact key _ _ _ h₃ h₂ h₁ (by linarith) (by linarith)

/-- The walls over the segments of thickness `θ` that are not in the disc. -/
def webWalls (Γ : PlaneWeb) (U : Set (ℝ × ℝ)) (θ : ℕ) : Set Space :=
  ⋃ e, ⋃ (_ : Γ.thickness e = θ ∧ ¬(Γ.tail e ∈ U ∧ Γ.head e ∈ U)),
    segment ℝ (Γ.tail e) (Γ.head e) ×ˢ Icc (0 : ℝ) 1

/-- The walls are closed. -/
theorem isClosed_webWalls (Γ : PlaneWeb) (U : Set (ℝ × ℝ)) (θ : ℕ) : IsClosed (webWalls Γ U θ) :=
  isClosed_iUnion_of_finite fun e => isClosed_iUnion_of_finite fun _ => by
    rw [← convexHull_pair]
    exact (((Set.toFinite _).isCompact_convexHull ℝ).isClosed).prod isClosed_Icc

variable {Γ Γ' : PlaneWeb}

/-- What is used of a foam that is trivial outside the disc `U`: thicknesses at most two, the
thick segments off the disc, thin triangles over the disc, and walls outside it. -/
structure WallsOutside (U : Set (ℝ × ℝ)) (W : FoamBetween Γ Γ') : Prop where
  /-- The disc is strictly convex. -/
  strictConvex : StrictConvex ℝ U
  /-- The disc is compact. -/
  compact : IsCompact U
  /-- A segment is in the disc or misses its interior. -/
  fits : ∀ e, (Γ.tail e ∈ U ∧ Γ.head e ∈ U) ∨
    segment ℝ (Γ.tail e) (Γ.head e) ∩ interior U = ∅
  /-- The thicknesses of the bottom web are at most two. -/
  le_two : ∀ e, Γ.thickness e ≤ 2
  /-- The triangles over the disc are thin. -/
  thin : ∀ t, (∀ i, (W.vertex t i).1 ∈ U) → W.thickness (W.toFoam.facet t) = 1
  /-- The other triangles lie in the walls. -/
  walls : ∀ t, (∃ i, (W.vertex t i).1 ∉ U) →
    convexHull ℝ (range (W.vertex t)) ⊆ (webSupport Γ \ interior U) ×ˢ Icc (0 : ℝ) 1
  /-- The walls outside the disc are covered. -/
  covers : (webSupport Γ \ U) ×ˢ Icc (0 : ℝ) 1 ⊆ foamSupport W

namespace WallsOutside

variable {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'}

/-- Points of the plane to avoid: ends, projections of vertices, and contacts with the disc. -/
def avoid (U : Set (ℝ × ℝ)) (W : FoamBetween Γ Γ') : Set (ℝ × ℝ) :=
  Prod.fst '' (points W.vertex : Set Space) ∪ (range Γ.tail ∪ range Γ.head) ∪
    ⋃ e, AffineMap.lineMap (Γ.tail e) (Γ.head e) ''
      {s : ℝ | AffineMap.lineMap (Γ.tail e) (Γ.head e) s ∈ U \ interior U}

variable (h : WallsOutside U W)
include h

/-- There are finitely many points to avoid. -/
theorem finite_avoid : (avoid U W).Finite :=
  (((points W.vertex).finite_toSet.image _).union
    ((finite_range _).union (finite_range _))).union
    (finite_iUnion fun e => (finite_contacts h.strictConvex (Γ.tail_ne_head e)).image _)

omit h in
/-- Outside the interior of the disc and away from the avoided points a point of the web is off
the disc. -/
theorem not_mem_of_not_avoid {p : ℝ × ℝ} (hp : p ∈ webSupport Γ) (hi : p ∉ interior U)
    (ha : p ∉ avoid U W) : p ∉ U := fun hU => by
  obtain ⟨e, he⟩ := mem_iUnion.1 hp
  rw [segment_eq_image_lineMap] at he
  obtain ⟨s, -, rfl⟩ := he
  exact ha (Or.inr (mem_iUnion.2 ⟨e, s, ⟨hU, hi⟩, rfl⟩))

omit h in
/-- Near a point inside a segment only that segment is met. -/
theorem eventually_mem_segment {e : Fin Γ.numEdges} {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (Γ.tail e) (Γ.head e)) (hne : p ≠ Γ.tail e ∧ p ≠ Γ.head e) :
    ∀ᶠ q in 𝓝 p, q ∈ webSupport Γ → q ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
  have hcl : IsClosed (⋃ e', ⋃ (_ : e' ≠ e), segment ℝ (Γ.tail e') (Γ.head e')) :=
    isClosed_iUnion_of_finite fun e' => isClosed_iUnion_of_finite fun _ => by
      rw [← convexHull_pair]
      exact ((Set.toFinite _).isCompact_convexHull ℝ).isClosed
  have hnot : p ∉ ⋃ e', ⋃ (_ : e' ≠ e), segment ℝ (Γ.tail e') (Γ.head e') := fun hm => by
    obtain ⟨e', he', hm⟩ := mem_iUnion₂.1 hm
    rcases (Γ.meet e e' (Ne.symm he') ⟨hp, hm⟩).1 with e0 | e0
    exacts [hne.1 e0, hne.2 e0]
  filter_upwards [hcl.isOpen_compl.eventually_mem hnot] with q hq hqw
  obtain ⟨e', he'⟩ := mem_iUnion.1 hqw
  by_contra hn
  exact hq (mem_iUnion₂.2 ⟨e', fun e0 => hn (e0 ▸ he'), he'⟩)

/-- A triangle through a point over the web off the disc runs along the wall there. -/
theorem exists_dir {e : Fin Γ.numEdges} {x y : Space}
    (hp : x.1 ∈ segment ℝ (Γ.tail e) (Γ.head e)) (hne : x.1 ≠ Γ.tail e ∧ x.1 ≠ Γ.head e)
    (hxU : x.1 ∉ U) {t : Fin W.numTriangles} (hx : x ∈ convexHull ℝ (range (W.vertex t)))
    (hy : y ∈ convexHull ℝ (range (W.vertex t))) :
    ∃ a b : ℝ, y - x = a • ((Γ.head e - Γ.tail e, 0) : Space) + b • ((0, 1) : Space) := by
  have hwall : ∃ i, (W.vertex t i).1 ∉ U := by
    by_contra hn
    push Not at hn
    refine hxU (convexHull_min ?_
      (h.strictConvex.convex.linear_preimage (LinearMap.fst ℝ (ℝ × ℝ) ℝ)) hx)
    rintro _ ⟨i, rfl⟩
    exact hn i
  have hlim : Tendsto (fun r : ℝ => (x + r • (y - x)).1) (𝓝[>] 0) (𝓝 x.1) :=
    (continuous_fst.tendsto x).comp (tendsto_ray x (y - x))
  obtain ⟨r, ⟨hr, hr1⟩, hr0⟩ :=
    (((hlim.eventually (eventually_mem_segment hp hne)).and
      (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).and self_mem_nhdsWithin).exists
  have hm := (convex_convexHull ℝ _).add_smul_sub_mem hx hy ⟨hr1.1.le, hr1.2.le⟩
  have hq := hr (h.walls t hwall hm).1.1
  rw [segment_eq_image'] at hp hq
  obtain ⟨s, -, hs⟩ := hp
  obtain ⟨a, -, ha⟩ := hq
  refine ⟨(a - s) / r, (y - x).2, Prod.ext (smul_right_injective _ (ne_of_gt hr0) ?_) (by simp)⟩
  simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub] at ha
  simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_zero, add_zero, smul_smul]
  rw [mul_div_cancel₀ _ (ne_of_gt hr0), show r • (y.1 - x.1) = (x.1 + r • (y.1 - x.1)) - x.1 by
    module, ← ha, ← hs]
  module

/-- There is no binding inside a wall. -/
theorem not_binding {e : Fin Γ.numEdges} {x : Space}
    (hp : x.1 ∈ segment ℝ (Γ.tail e) (Γ.head e)) (hne : x.1 ≠ Γ.tail e ∧ x.1 ≠ Γ.head e)
    (hxU : x.1 ∉ U) : ¬IsBindingPoint W.vertex x := by
  rintro ⟨s, θ, hθ, rfl, hs⟩
  have hsp : IsSpatial W.vertex := IsSpatial.of_isEmbedded W.embedded
  let q := (Finset.equivFinOfCardEq hs).symm
  have hmem : ∀ s' ∈ sidesAlong W.vertex s, tail W.vertex s + θ •
      (head W.vertex s - tail W.vertex s) ∈ convexHull ℝ (range (W.vertex s'.1)) :=
    fun s' hs' => IsSpatial.mem_hull_of_mem_sidesAlong hs' ⟨hθ.1.le, hθ.2.le⟩
  refine no_three_pages_in_plane (hsp.edge_ne_zero s)
    (fun i => apexFrom W.vertex (tail W.vertex s + θ • (head W.vertex s - tail W.vertex s))
      (q i).1)
    (fun i => h.exists_dir hp hne hxU (hmem _ (q i).2)
      (subset_convexHull ℝ _ (mem_range_self _)))
    ?_ fun i j hij a a' b b' hb hb' he =>
      hsp.halfPlanes_meet (q i).2 (q j).2 (fun e0 => hij (q.injective (Subtype.ext e0))) hθ hb hb'
        he
  obtain ⟨a, b, h1⟩ := h.exists_dir hp hne hxU (hmem s (mem_sidesAlong_self s))
    (subset_convexHull ℝ _ (mem_range_self (s.2 + 1)))
  obtain ⟨a', b', h2⟩ := h.exists_dir hp hne hxU (hmem s (mem_sidesAlong_self s))
    (subset_convexHull ℝ _ (mem_range_self s.2))
  refine ⟨a - a', b - b', ?_⟩
  simp only [Triangulation.tail, Triangulation.head] at h1 h2 ⊢
  linear_combination (norm := module) h1 - h2

/-- Over a point off the avoided ones the walls have the thickness of their segment. -/
theorem thickness_of_generic {e : Fin Γ.numEdges} {y : Space}
    (hp : y.1 ∈ segment ℝ (Γ.tail e) (Γ.head e)) (hi : y.1 ∉ interior U) (ha : y.1 ∉ avoid U W)
    (hy : y.2 ∈ Ioo (0 : ℝ) 1) {t : Fin W.numTriangles}
    (ht : y ∈ convexHull ℝ (range (W.vertex t))) :
    W.thickness (W.toFoam.facet t) = Γ.thickness e := by
  have hsp : IsSpatial W.vertex := IsSpatial.of_isEmbedded W.embedded
  have hw : y.1 ∈ webSupport Γ := mem_iUnion.2 ⟨e, hp⟩
  have hU := not_mem_of_not_avoid hw hi ha
  have hne : y.1 ≠ Γ.tail e ∧ y.1 ≠ Γ.head e :=
    ⟨fun e0 => ha (Or.inl (Or.inr (Or.inl ⟨e, e0.symm⟩))),
      fun e0 => ha (Or.inl (Or.inr (Or.inr ⟨e, e0.symm⟩)))⟩
  have hv : ∀ z : ℝ, ((y.1, z) : Space) ∉ points W.vertex := fun z hz =>
    ha (Or.inl (Or.inl ⟨_, hz, rfl⟩))
  have hb : ∀ z : ℝ, ¬IsBindingPoint W.vertex ((y.1, z) : Space) := fun z =>
    h.not_binding hp hne hU
  have hex : ∀ z : Ioo (0 : ℝ) 1,
      ∃ t, ((y.1, (z : ℝ)) : Space) ∈ convexHull ℝ (range (W.vertex t)) :=
    fun z => mem_iUnion.1 (h.covers ⟨⟨hw, hU⟩, Ioo_subset_Icc_self z.2⟩)
  choose T hT using hex
  have hloc : IsLocallyConstant fun z : Ioo (0 : ℝ) 1 => W.toFoam.facet (T z) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    have hc : Continuous fun w : Ioo (0 : ℝ) 1 => ((y.1, (w : ℝ)) : Space) := by fun_prop
    filter_upwards [(hc.tendsto z).eventually (eventually_mem_hull (V := W.vertex) _)] with w hw
    exact facet_eq_at hsp (hv z) (hb z) (hw _ (hT w)) (hT z)
  -- the triangle of the collar over the point
  obtain ⟨ε, hε, fan, hfan, -⟩ := W.lower_collar
  obtain ⟨hθ, r, hr⟩ := hfan e 0
  rw [segment_eq_image'] at hp
  obtain ⟨s, hs, hsy⟩ := hp
  have hs0 : 0 < s := hs.1.lt_of_ne fun e0 => hne.1 (by rw [← hsy, ← e0]; simp)
  have hs1 : s < 1 := hs.2.lt_of_ne fun e0 => hne.2 (by rw [← hsy, e0]; simp)
  set κ := min s (1 - s) with hκ
  have hκ0 : 0 < κ := lt_min hs0 (by linarith)
  have hκs : κ ≤ s ∧ κ ≤ 1 - s := ⟨min_le_left _ _, min_le_right _ _⟩
  let w : Fin 3 → ℝ := ![s - κ / 2, 1 - s - κ / 2, κ]
  have hz : κ * (ε / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by nlinarith [hε.1], by nlinarith [hε.1, hε.2]⟩
  have hfanmem : ((y.1, κ * (ε / 2)) : Space) ∈
      convexHull ℝ (range (W.vertex (fan (e, 0)))) := by
    have hsum : ∑ k, w k • collarFan (Γ.head e) (Γ.tail e) 0 ε 0 k =
        ((y.1, κ * (ε / 2)) : Space) := by
      rw [← hsy]
      simp only [Fin.sum_univ_three, w, collarFan, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst]
        module
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        ring
    rw [← hsum]
    refine (convex_convexHull ℝ _).sum_mem (fun k _ => ?_) ?_ fun k _ => subset_convexHull ℝ _ ?_
    · fin_cases k <;> simp [w] <;> linarith
    · simp [w, Fin.sum_univ_three]; ring
    · exact ⟨k + r, hr k⟩
  have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Ioo (a := (0 : ℝ)) (b := 1))
  have hconst := hloc.apply_eq_of_preconnectedSpace ⟨y.2, hy⟩ ⟨_, hz⟩
  have h1 : W.toFoam.facet t = W.toFoam.facet (T ⟨y.2, hy⟩) :=
    facet_eq_at hsp (hv y.2) (hb y.2) ht (hT ⟨y.2, hy⟩)
  have h2 : W.toFoam.facet (T ⟨_, hz⟩) = W.toFoam.facet (fan (e, 0)) :=
    facet_eq_at hsp (hv _) (hb _) (hT _) hfanmem
  rw [h1, hconst, h2]
  exact hθ

/-- Near a point inside a wall triangle there are points of it over points off the avoided
ones. -/
theorem exists_generic_near {t : Fin W.numTriangles} (ht : ∃ i, (W.vertex t i).1 ∉ U) {x : Space}
    (hx : x ∈ inner W.vertex t) {O : Set Space} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ y ∈ inner W.vertex t, y ∈ O ∧ y.1 ∉ avoid U W ∧ y.2 ∈ Ioo (0 : ℝ) 1 := by
  have hsp : IsSpatial W.vertex := IsSpatial.of_isEmbedded W.embedded
  obtain ⟨w, hw₀, hw, rfl⟩ := hx
  set u₁ := W.vertex t 1 - W.vertex t 0 with hu₁
  set u₂ := W.vertex t 2 - W.vertex t 0 with hu₂
  let ω : ℝ → Fin 3 → ℝ := fun r => ![w 0 - r - r ^ 2, w 1 + r, w 2 + r ^ 2]
  let γ : ℝ → Space := fun r => comb W.vertex t (ω r)
  have hω : ∀ r, ∑ k, ω r k = 1 := fun r => by
    rw [Fin.sum_univ_three] at hw ⊢
    simp [ω]
    linarith
  have hγ : ∀ r, γ r = comb W.vertex t w + r • u₁ + r ^ 2 • u₂ := fun r => by
    simp only [γ]
    rw [comb_eq_add t 0 (hω r), comb_eq_add t 0 hw]
    simp [ω, hu₁, hu₂]
    module
  have hγc : Continuous γ := by
    rw [show γ = fun r => comb W.vertex t w + r • u₁ + r ^ 2 • u₂ from funext hγ]
    fun_prop
  have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ inner W.vertex t ∧ γ r ∈ O := by
    refine Eventually.and ?_ (hγc.tendsto 0 (hO.mem_nhds (by simpa [hγ] using hxO)))
    have hk : ∀ k, ∀ᶠ r in 𝓝 (0 : ℝ), 0 < ω r k := fun k => by
      have hc : Continuous fun r => ω r k := by fin_cases k <;> simp [ω] <;> fun_prop
      refine (hc.tendsto 0).eventually (eventually_gt_nhds ?_)
      fin_cases k <;> simpa [ω] using hw₀ _
    filter_upwards [eventually_all.2 hk] with r hr
    exact ⟨ω r, hr, hω r, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  let R : Set ℝ := Ioo (-δ) δ
  have hR : ∀ r ∈ R, γ r ∈ inner W.vertex t ∧ γ r ∈ O := fun r hr =>
    hball (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hr)
  have hwalls : ∀ r ∈ R, γ r ∈ (webSupport Γ \ interior U) ×ˢ Icc (0 : ℝ) 1 := fun r hr =>
    h.walls t ht (inner_subset_hull t (hR r hr).1)
  -- one segment carries infinitely many of the points
  obtain ⟨e, he⟩ : ∃ e, {r ∈ R | (γ r).1 ∈ segment ℝ (Γ.tail e) (Γ.head e)}.Infinite := by
    by_contra hn
    simp only [not_exists, Set.not_infinite] at hn
    refine Ioo_infinite (by linarith : -δ < δ) ((finite_iUnion hn).subset fun r hr => ?_)
    obtain ⟨e, he⟩ := mem_iUnion.1 (hwalls r hr).1.1
    exact mem_iUnion.2 ⟨e, hr, he⟩
  set S := {r ∈ R | (γ r).1 ∈ segment ℝ (Γ.tail e) (Γ.head e)} with hS
  set d := Γ.head e - Γ.tail e with hd
  set x₀ := comb W.vertex t w
  have hd0 : d ≠ 0 := sub_ne_zero.2 (Γ.tail_ne_head e).symm
  let cr : ℝ × ℝ → ℝ := fun p => d.1 * p.2 - d.2 * p.1
  obtain ⟨hc0, hc1, hc2⟩ := quad_eq_zero_of_infinite he
    (α := cr (x₀.1 - Γ.tail e)) (β := cr u₁.1) (γ := cr u₂.1) fun r hr => by
      obtain ⟨s, -, hs⟩ := (segment_eq_image' ℝ _ _).subset hr.2
      rw [hγ] at hs
      have hs' : x₀.1 - Γ.tail e + r • u₁.1 + r ^ 2 • u₂.1 = s • d := by
        simp only [Prod.fst_add, Prod.smul_fst] at hs
        rw [hd]
        linear_combination (norm := module) -hs
      have h1 := congrArg Prod.fst hs'
      have h2 := congrArg Prod.snd hs'
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      simp only [cr]
      linear_combination d.1 * h2 - d.2 * h1
  have hpar : ∀ p, cr p = 0 → ∃ c : ℝ, p = c • d := by
    intro p hp
    simp only [cr] at hp
    rcases eq_or_ne d.1 0 with h1 | h1
    · have h2 : d.2 ≠ 0 := fun h2 => hd0 (Prod.ext h1 h2)
      refine ⟨p.2 / d.2, Prod.ext ?_ (by simp [div_mul_cancel₀ _ h2])⟩
      simp only [h1, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero, h2, false_or] at hp
      simp [h1, hp]
    · refine ⟨p.1 / d.1, Prod.ext (by simp [div_mul_cancel₀ _ h1]) ?_⟩
      simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
      linarith
  obtain ⟨a₁, ha₁⟩ := hpar _ hc1
  obtain ⟨a₂, ha₂⟩ := hpar _ hc2
  have hindep : a₁ * u₂.2 - u₁.2 * a₂ ≠ 0 := by
    obtain ⟨v, hv⟩ := hsp.exists_turnOf_ne_zero t
    intro h0
    refine hv ?_
    rw [turnOf, ← hu₁, ← hu₂, show u₁ = a₁ • ((d, 0) : Space) + u₁.2 • ((0, 1) : Space) from
      Prod.ext (by simp [ha₁]) (by simp), show u₂ = a₂ • ((d, 0) : Space) +
      u₂.2 • ((0, 1) : Space) from Prod.ext (by simp [ha₂]) (by simp), det3_combine, h0, zero_mul]
  -- only finitely many points lie at one height or over one point
  have hz : ∀ c, {r ∈ S | (γ r).2 = c}.Finite := fun c => by
    by_contra hn
    obtain ⟨-, hb, hg⟩ := quad_eq_zero_of_infinite hn (α := x₀.2 - c) (β := u₁.2) (γ := u₂.2)
      fun r hr => by
        rw [← hr.2, hγ]
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        ring
    exact hindep (by rw [hb, hg]; ring)
  have hp : ∀ p, {r ∈ S | (γ r).1 = p}.Finite := fun p => by
    by_contra hn
    have key : ∀ π : ℝ × ℝ →ₗ[ℝ] ℝ, π u₁.1 = 0 ∧ π u₂.1 = 0 := fun π =>
      (quad_eq_zero_of_infinite hn (α := π (x₀.1 - p)) fun r hr => by
        rw [← hr.2, hγ]
        simp only [Prod.fst_add, Prod.smul_fst, map_add, map_sub, map_smul, smul_eq_mul]
        ring).2
    obtain ⟨f1, f2⟩ := key (LinearMap.fst ℝ ℝ ℝ)
    obtain ⟨g1, g2⟩ := key (LinearMap.snd ℝ ℝ ℝ)
    simp only [LinearMap.fst_apply, LinearMap.snd_apply] at f1 f2 g1 g2
    refine hindep ?_
    have e₁ : a₁ • d = 0 := ha₁.symm.trans (Prod.ext f1 g1)
    have e₂ : a₂ • d = 0 := ha₂.symm.trans (Prod.ext f2 g2)
    rw [(smul_eq_zero.1 e₁).resolve_right hd0, (smul_eq_zero.1 e₂).resolve_right hd0]
    ring
  have hbad : ((⋃ p ∈ avoid U W, {r ∈ S | (γ r).1 = p}) ∪ {r ∈ S | (γ r).2 = 0} ∪
      {r ∈ S | (γ r).2 = 1}).Finite :=
    ((h.finite_avoid.biUnion fun p _ => hp p).union (hz 0)).union (hz 1)
  obtain ⟨r, hr, hrb⟩ := he.exists_notMem_finset hbad.toFinset
  rw [Finite.mem_toFinset] at hrb
  obtain ⟨hr', hrO⟩ := hR r hr.1
  obtain ⟨h0, h1⟩ := (hwalls r hr.1).2
  refine ⟨γ r, hr', hrO, fun ha => hrb (Or.inl (Or.inl (mem_iUnion₂.2 ⟨_, ha, hr, rfl⟩))),
    h0.lt_of_ne fun e0 => hrb (Or.inl (Or.inr ⟨hr, e0.symm⟩)),
    h1.lt_of_ne fun e0 => hrb (Or.inr ⟨hr, e0⟩)⟩

/-- A point inside a wall triangle has near it one over the inside of an outer segment of the
same thickness. -/
theorem exists_wall_point {t : Fin W.numTriangles} (ht : ∃ i, (W.vertex t i).1 ∉ U) {x : Space}
    (hx : x ∈ inner W.vertex t) {O : Set Space} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ y ∈ O, ∃ e, y ∈ segment ℝ (Γ.tail e) (Γ.head e) ×ˢ Icc (0 : ℝ) 1 ∧
      ¬(Γ.tail e ∈ U ∧ Γ.head e ∈ U) ∧ W.thickness (W.toFoam.facet t) = Γ.thickness e := by
  obtain ⟨y, hy, hyO, ha, hy2⟩ := h.exists_generic_near ht hx hO hxO
  have hmem := inner_subset_hull t hy
  obtain ⟨⟨hw, hi⟩, -⟩ := h.walls t ht hmem
  obtain ⟨e, he⟩ := mem_iUnion.1 hw
  exact ⟨y, hyO, e, ⟨he, Ioo_subset_Icc_self hy2⟩,
    fun hin => not_mem_of_not_avoid hw hi ha
      (h.strictConvex.convex.segment_subset hin.1 hin.2 he),
    h.thickness_of_generic he hi ha hy2 hmem⟩

/-- The thicknesses are one or two. -/
theorem thickness_cases (t : Fin W.numTriangles) :
    W.thickness (W.toFoam.facet t) = 1 ∨ W.thickness (W.toFoam.facet t) = 2 := by
  by_cases ht : ∃ i, (W.vertex t i).1 ∉ U
  · obtain ⟨y, -, e, -, -, he⟩ := h.exists_wall_point ht
      (x := comb W.vertex t fun _ => 1 / 3)
      ⟨_, fun _ => by norm_num, by norm_num, rfl⟩ isOpen_univ trivial
    have := h.le_two e
    have := Γ.thickness_pos e
    omega
  · push Not at ht
    exact Or.inl (h.thin t ht)

/-- A wall triangle lies in the walls of its thickness. -/
theorem hull_subset_webWalls {t : Fin W.numTriangles} (ht : ∃ i, (W.vertex t i).1 ∉ U) :
    convexHull ℝ (range (W.vertex t)) ⊆ webWalls Γ U (W.thickness (W.toFoam.facet t)) := by
  have hin : inner W.vertex t ⊆ webWalls Γ U (W.thickness (W.toFoam.facet t)) := fun x hx => by
    by_contra hn
    obtain ⟨y, hy, e, he, hout, heq⟩ :=
      h.exists_wall_point ht hx (isClosed_webWalls Γ U _).isOpen_compl hn
    exact hy (mem_iUnion₂.2 ⟨e, ⟨heq.symm, hout⟩, he⟩)
  intro x hx
  obtain ⟨w, hw₀, hw, rfl⟩ := (mem_hull_iff t x).1 hx
  refine (isClosed_webWalls Γ U _).mem_of_tendsto
    (f := fun r : ℝ => comb W.vertex t fun k => w k + r * (1 / 3 - w k)) (b := 𝓝[>] 0) ?_ ?_
  · have hc : Continuous fun r : ℝ => comb W.vertex t fun k => w k + r * (1 / 3 - w k) := by
      unfold comb
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with r hr
    refine hin ⟨_, fun k => ?_, ?_, rfl⟩
    · nlinarith [mul_nonneg (sub_nonneg.2 hr.2.le) (hw₀ k), hr.1]
    · rw [Fin.sum_univ_three] at hw ⊢
      linear_combination (1 - r) * hw

/-- The walls over the outer segments are covered with their thicknesses. -/
theorem webWalls_subset (θ : ℕ) : webWalls Γ U θ ⊆ thicknessSet W.toFoam θ := by
  refine iUnion₂_subset fun e ⟨he, hout⟩ => ?_
  have hcl : IsClosed (thicknessSet W.toFoam θ) :=
    isClosed_iUnion_of_finite fun t => isClosed_iUnion_of_finite fun _ =>
      FloerLinks.Trace.isClosed_hull t
  set l := AffineMap.lineMap (k := ℝ) (Γ.tail e) (Γ.head e)
  let B : Set ℝ := l ⁻¹' avoid U W
  have hB : B.Finite := h.finite_avoid.preimage
    (AffineMap.lineMap_injective ℝ (Γ.tail_ne_head e)).injOn
  have hmaps : MapsTo (fun p : ℝ × ℝ => ((l p.1, p.2) : Space))
      ((Ioo (0 : ℝ) 1 ∩ Bᶜ) ×ˢ Ioo (0 : ℝ) 1) (thicknessSet W.toFoam θ) := by
    rintro ⟨s, z⟩ ⟨⟨hs, hsB⟩, hz⟩
    replace hsB : l s ∉ avoid U W := hsB
    have hp : l s ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
      rw [segment_eq_image_lineMap]
      exact ⟨s, Ioo_subset_Icc_self hs, rfl⟩
    have hi : l s ∉ interior U := fun hi =>
      eq_empty_iff_forall_notMem.1 ((h.fits e).resolve_left hout) _ ⟨hp, hi⟩
    have hw : l s ∈ webSupport Γ := mem_iUnion.2 ⟨e, hp⟩
    obtain ⟨t, ht⟩ := mem_iUnion.1 (h.covers (show ((l s, z) : Space) ∈ _ from
      ⟨⟨hw, not_mem_of_not_avoid hw hi hsB⟩, Ioo_subset_Icc_self hz⟩))
    exact mem_iUnion₂.2 ⟨t, (h.thickness_of_generic hp hi hsB hz ht).trans he, ht⟩
  rintro ⟨p, z⟩ ⟨hp, hz⟩
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨s, hs, rfl⟩ := hp
  have hcont : Continuous fun p : ℝ × ℝ => ((l p.1, p.2) : Space) :=
    (AffineMap.lineMap_continuous.comp continuous_fst).prodMk continuous_snd
  refine hcl.closure_subset (hcont.continuousWithinAt.mem_closure
    (x := (s, z)) ?_ hmaps)
  rw [closure_prod_eq]
  refine ⟨closure_minimal ((hB.countable.dense_compl ℝ).open_subset_closure_inter isOpen_Ioo)
    isClosed_closure ?_, ?_⟩ <;> rw [closure_Ioo (zero_ne_one' ℝ)]
  exacts [hs, hz]

/-- **The thick part** of the foam: the walls over the thick segments. -/
theorem thicknessSet_two : thicknessSet W.toFoam 2 = webWalls Γ U 2 := by
  refine Subset.antisymm (iUnion₂_subset fun t ht => ?_) (h.webWalls_subset 2)
  have hwall : ∃ i, (W.vertex t i).1 ∉ U := by
    by_contra hn
    push Not at hn
    rw [h.thin t hn] at ht
    omega
  exact ht ▸ h.hull_subset_webWalls hwall

/-- **The thin part** of the foam: the triangles over the disc and the walls over the thin
segments. -/
theorem thicknessSet_one : thicknessSet W.toFoam 1 =
    (⋃ t, ⋃ (_ : ∀ i, (W.vertex t i).1 ∈ U), convexHull ℝ (range (W.vertex t))) ∪
      webWalls Γ U 1 := by
  refine Subset.antisymm (iUnion₂_subset fun t ht => ?_) (union_subset ?_ (h.webWalls_subset 1))
  · by_cases hwall : ∃ i, (W.vertex t i).1 ∉ U
    · exact subset_union_of_subset_right (ht ▸ h.hull_subset_webWalls hwall) _
    · push Not at hwall
      exact fun x hx => Or.inl (mem_iUnion₂.2 ⟨t, hwall, hx⟩)
  · exact iUnion₂_subset fun t ht => subset_iUnion₂_of_subset t (h.thin t ht) subset_rfl

end WallsOutside

end FoamCat

/-
Heights along maps into a co-oriented foliated manifold, and boxes.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafTopology
import Canon.Lemmas.FurtherProofs.GraphManifold.SameOrder
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# Heights and boxes

The charts of a co-oriented foliation of codimension one order the points near a point by their
heights.  This file transports this order along maps into the foliated space: a map runs in leaves
if constant functions are heights, a path crosses upwards if its parameter is a height.

## Main definitions

* `IsHeightAt S f a z`: near `z` the function `a` orders the points as the heights of their images
  under `f`.
* `IsBox S β`: the map `β` is a box, a chart onto the whole of `ℝ² × ℝ`, read backwards.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [TopologicalSpace Y] {F : CodimensionFoliation 3 1 Y}
  {S : Set (HeightChart Y)} {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]

/-- Near the point `z` the function `a` orders the points as the heights of their images under the
map `f`. -/
def IsHeightAt (S : Set (HeightChart Y)) (f : Z → Y) (a : Z → ℝ) (z : Z) : Prop :=
  ∀ φ ∈ S, f z ∈ φ.source → SameOrder z a fun w => (φ (f w)).2 0

/-- The heights in two charts of a co-orientation have the same order. -/
theorem IsCoorientation.sameOrder (hS : IsCoorientation F S) {φ ψ : HeightChart Y} (hφ : φ ∈ S)
    (hψ : ψ ∈ S) {y : Y} (h1 : y ∈ φ.source) (h2 : y ∈ ψ.source) :
    SameOrder y (fun w => (φ w).2 0) fun w => (ψ w).2 0 := by
  have key : ∀ {φ ψ : HeightChart Y}, φ ∈ S → ψ ∈ S → y ∈ φ.source → y ∈ ψ.source →
      ∀ᶠ w in 𝓝 (y, y), (φ w.1).2 0 < (φ w.2).2 0 → (ψ w.1).2 0 < (ψ w.2).2 0 := by
    intro φ ψ hφ hψ h1 h2
    obtain ⟨U, hU, h⟩ := hS.preserves φ hφ ψ hψ (φ y) ⟨φ.map_source h1,
      show φ.symm (φ y) ∈ ψ.source by rwa [φ.left_inv h1]⟩
    have hV : ∀ᶠ w in 𝓝 y, φ w ∈ U ∧ φ.symm (φ w) = w :=
      ((φ.continuousAt h1).eventually hU).and
        (mem_of_superset (φ.open_source.mem_nhds h1) fun w hw => φ.left_inv hw)
    filter_upwards [(hV.prodMk_nhds hV)] with w ⟨⟨a1, a2⟩, b1, b2⟩ hw
    have := h _ a1 _ b1 hw
    rwa [OpenPartialHomeomorph.coe_trans, Function.comp_apply, Function.comp_apply, a2, b2] at this
  filter_upwards [key hφ hψ h1 h2, key hψ hφ h2 h1] with w a b using ⟨a, b⟩

/-- It is enough to know a height in one chart. -/
theorem IsCoorientation.isHeightAt_iff (hS : IsCoorientation F S) {f : Z → Y} {a : Z → ℝ} {z : Z}
    (hf : ContinuousAt f z) {φ : HeightChart Y} (hφ : φ ∈ S) (hz : f z ∈ φ.source) :
    IsHeightAt S f a z ↔ SameOrder z a fun w => (φ (f w)).2 0 :=
  ⟨fun h => h φ hφ hz, fun h _ hψ hz' => h.trans ((hS.sameOrder hφ hψ hz hz').comp hf)⟩

theorem IsHeightAt.comp {f : Z → Y} {a : Z → ℝ} {g : W → Z} {w : W} (h : IsHeightAt S f a (g w))
    (hg : ContinuousAt g w) : IsHeightAt S (f ∘ g) (a ∘ g) w :=
  fun φ hφ hw => (h φ hφ hw).comp hg

theorem IsHeightAt.congr {f : Z → Y} {a b : Z → ℝ} {z : Z} (h : IsHeightAt S f a z)
    (hab : SameOrder z b a) : IsHeightAt S f b z :=
  fun φ hφ hz => hab.trans (h φ hφ hz)

/-- Two heights along the same map have the same order. -/
theorem IsCoorientation.sameOrder_of_isHeightAt (hS : IsCoorientation F S) {f : Z → Y}
    {a b : Z → ℝ} {z : Z} (ha : IsHeightAt S f a z) (hb : IsHeightAt S f b z) : SameOrder z a b :=
  let ⟨φ, hφ, hz⟩ := hS.exists_mem_source (f z)
  (ha φ hφ hz).trans (hb φ hφ hz).symm

/-- A function has the same order as a constant if it is constant near the point. -/
theorem sameOrder_zero_iff {a : Z → ℝ} {z : Z} :
    SameOrder z (fun _ => 0) a ↔ ∀ᶠ w in 𝓝 z, a w = a z := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually h,
      (continuous_const.prodMk continuous_id).continuousAt.eventually h] with w h1 h2
    exact le_antisymm (not_lt.1 fun h => lt_irrefl _ (h2.2 h))
      (not_lt.1 fun h => lt_irrefl _ (h1.2 h))
  · filter_upwards [h.prodMk_nhds h] with w hw
    simp [hw.1, hw.2]

theorem eq_iff_apply_zero {v w : EuclideanSpace ℝ (Fin 1)} : v = w ↔ v 0 = w 0 := by
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  ext i
  rwa [Subsingleton.elim i 0]

/-- A map runs in leaves if the constant functions are heights along it. -/
theorem IsCoorientation.isLeafMap_iff (hS : IsCoorientation F S) {f : Z → Y} (hf : Continuous f) :
    IsLeafMap F f ↔ ∀ z, IsHeightAt S f (fun _ => 0) z := by
  refine ⟨fun h z φ hφ hz => sameOrder_zero_iff.2 ?_, fun h z φ hφ hz => ?_⟩
  · filter_upwards [h z φ (hS.subset_charts hφ) hz] with w hw using by rw [hw]
  · obtain ⟨ψ, hψ, hz'⟩ := hS.exists_mem_source (f z)
    filter_upwards [sameOrder_zero_iff.1 (h z ψ hψ hz'), hf.continuousAt.eventually
      (eventually_snd_eq_iff hφ (hS.subset_charts hψ) hz hz')] with w h1 h2
    exact h2.2 (eq_iff_apply_zero.2 h1)

/-- A path crosses the leaves upwards if its parameter is a height. -/
theorem isUpPath_iff {a b : Y} {t : Path a b} :
    IsUpPath S t ↔ ∀ s, IsHeightAt S t (fun r => (r : ℝ)) s := by
  refine forall_congr' fun s => forall_congr' fun φ => forall_congr' fun hφ => forall_congr'
    fun hs => ⟨fun ⟨U, hU, h⟩ => ?_, fun h => ?_⟩
  · filter_upwards [prod_mem_nhds hU hU] with w hw
    exact (h.lt_iff_lt hw.1 hw.2).symm
  · obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.1 h
    exact ⟨U ∩ V, inter_mem hU hV, fun p hp q hq hpq =>
      (@h (p, q) ⟨hp.1, hq.2⟩).1 hpq⟩

/-! ### Boxes -/

/-- The map `β` is a *box*: it maps the product of a plane and a line onto an open part of the
space, the planes into leaves and the lines upwards. -/
structure IsBox (S : Set (HeightChart Y)) (β : EuclideanSpace ℝ (Fin 2) × ℝ → Y) : Prop where
  isOpenEmbedding : IsOpenEmbedding β
  isHeightAt : ∀ z, IsHeightAt S β Prod.snd z

/-- The line is homeomorphic to each of its bounded open intervals. -/
theorem exists_strictMono_isOpenEmbedding (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ g : ℝ → ℝ, StrictMono g ∧ IsOpenEmbedding g ∧ c ∈ range g ∧ range g ⊆ Metric.ball c r := by
  have h : IsOpenEmbedding fun x : ℝ => c + r * x :=
    ((Homeomorph.mulLeft₀ r hr.ne').trans (Homeomorph.addLeft c)).isOpenEmbedding
  refine ⟨fun v => c + r * (orderIsoIooNegOneOne ℝ v : ℝ), fun v w hvw => ?_,
    h.comp (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
      (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding), ?_, ?_⟩
  · have : (orderIsoIooNegOneOne ℝ v : ℝ) < orderIsoIooNegOneOne ℝ w :=
      (orderIsoIooNegOneOne ℝ).strictMono hvw
    simpa [hr] using this
  · obtain ⟨v, hv⟩ := (orderIsoIooNegOneOne ℝ).surjective ⟨0, by norm_num, by norm_num⟩
    exact ⟨v, by simp [hv]⟩
  · rintro _ ⟨v, rfl⟩
    have := (orderIsoIooNegOneOne ℝ v).2
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (abs_lt.2 this)

/-- Around every point there are small boxes. -/
theorem IsCoorientation.exists_isBox (hS : IsCoorientation F S) (y : Y) {W : Set Y} (hW : W ∈ 𝓝 y) :
    ∃ β, IsBox S β ∧ y ∈ range β ∧ range β ⊆ W := by
  obtain ⟨φ, hφ, hy⟩ := hS.exists_mem_source y
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (inter_mem
    (φ.open_target.mem_nhds (φ.map_source hy))
    ((φ.continuousAt_symm (φ.map_source hy)).preimage_mem_nhds (by rwa [φ.left_inv hy])))
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨q, hq, hqV⟩ := Metric.mem_nhds_iff.1
    (coordOne.continuous.continuousAt.preimage_mem_nhds (x := (φ y).2 0)
      (by rwa [coordOne_apply_zero]))
  obtain ⟨g, hg, hgo, ⟨v, hv⟩, hgr⟩ := exists_strictMono_isOpenEmbedding ((φ y).2 0) hq
  set P : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
    Prod.map (OpenPartialHomeomorph.univBall (φ y).1 r) (coordOne ∘ g) with hP
  have hPo : IsOpenEmbedding P :=
    ((OpenPartialHomeomorph.univBall _ r).isOpenEmbedding
      (OpenPartialHomeomorph.univBall_source _ r)).prodMap
        (coordOne.toHomeomorph.isOpenEmbedding.comp hgo)
  have hPr : ∀ w, P w ∈ φ.target ∩ φ.symm ⁻¹' W := fun w => by
    refine hUV ⟨hrU ?_, hqV (hgr (mem_range_self w.2))⟩
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    exact OpenPartialHomeomorph.map_source _ (by simp)
  have hφP : ∀ w, φ (φ.symm (P w)) = P w := fun w => φ.right_inv (hPr w).1
  have hc : Continuous (φ.symm ∘ P) :=
    φ.continuousOn_symm.comp_continuous hPo.continuous fun w => (hPr w).1
  refine ⟨φ.symm ∘ P, ⟨.of_continuous_injective_isOpenMap hc (fun a b hab => hPo.injective ?_)
    fun O hO => ?_, fun z => ?_⟩, ⟨(0, v), ?_⟩, range_subset_iff.2 fun w => (hPr w).2⟩
  · rw [← hφP a, ← hφP b]
    exact congrArg φ hab
  · rw [image_comp]
    exact φ.symm.isOpen_image_of_subset_source (hPo.isOpenMap O hO)
      (image_subset_iff.2 fun w _ => (hPr w).1)
  · refine (hS.isHeightAt_iff hc.continuousAt hφ (φ.map_target (hPr z).1)).2 ?_
    refine .of_forall fun w => ?_
    simp only [Function.comp_apply, hφP]
    exact (hg.lt_iff_lt (a := w.1.2) (b := w.2.2)).symm
  · rw [Function.comp_apply, ← φ.left_inv hy]
    refine congrArg φ.symm (Prod.ext (OpenPartialHomeomorph.univBall_apply_zero _ _) ?_)
    rw [hP, Prod.map_snd, Function.comp_apply, hv, coordOne_apply_zero]

namespace IsBox

variable {β : EuclideanSpace ℝ (Fin 2) × ℝ → Y} (hβ : IsBox S β)
include hβ

/-- A map into a box runs in leaves if its height is locally constant. -/
theorem isLeafMap_iff (hS : IsCoorientation F S) {f : Z → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hf : Continuous f) :
    IsLeafMap F (fun z => β (f z)) ↔ ∀ z, ∀ᶠ w in 𝓝 z, (f w).2 = (f z).2 := by
  refine (hS.isLeafMap_iff (f := fun z => β (f z))
    (hβ.isOpenEmbedding.continuous.comp hf)).trans (forall_congr' fun z => ?_)
  have h : IsHeightAt S (fun z => β (f z)) (fun z => (f z).2) z :=
    (hβ.isHeightAt (f z)).comp hf.continuousAt
  rw [← sameOrder_zero_iff (a := fun z => (f z).2)]
  exact ⟨fun h' => hS.sameOrder_of_isHeightAt h' h, fun h' => h.congr h'⟩

/-- A map into a box, in coordinates. -/
theorem exists_continuous_comp_eq {f : Z → Y} (hf : Continuous f) (h : ∀ z, f z ∈ range β) :
    ∃ g : Z → EuclideanSpace ℝ (Fin 2) × ℝ, Continuous g ∧ ∀ z, β (g z) = f z := by
  choose g hg using h
  exact ⟨g, hβ.isOpenEmbedding.isInducing.continuous_iff.2 (by rwa [show β ∘ g = f from funext hg]),
    hg⟩

/-- A connected map into a leaf inside a box has constant height. -/
theorem exists_leaf_comp_eq [PreconnectedSpace Z] [Nonempty Z] (hS : IsCoorientation F S)
    {f : Z → Y} (hf : Continuous f) (hl : IsLeafMap F f) (h : ∀ z, f z ∈ range β) :
    ∃ (g : Z → EuclideanSpace ℝ (Fin 2)) (v : ℝ), Continuous g ∧ ∀ z, β (g z, v) = f z := by
  obtain ⟨g, hg, he⟩ := hβ.exists_continuous_comp_eq hf h
  have hl' := (hβ.isLeafMap_iff hS hg).1 (by rwa [funext he])
  have : IsLocallyConstant fun z => (g z).2 := (IsLocallyConstant.iff_eventually_eq _).2 hl'
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  refine ⟨fun z => (g z).1, (g z₀).2, hg.fst, fun z => ?_⟩
  rw [← he z, ← this.apply_eq_of_preconnectedSpace z z₀]

/-- Two paths in a leaf with the same ends are homotopic in the leaf if they run in one box. -/
theorem isLeafHomotopic (hS : IsCoorientation F S) {a b : Y} {p q : Path a b} (hp : IsLeafMap F p)
    (hq : IsLeafMap F q) (hpβ : ∀ t, p t ∈ range β) (hqβ : ∀ t, q t ∈ range β) :
    IsLeafHomotopic F p q := by
  obtain ⟨f, v, hf, hfp⟩ := hβ.exists_leaf_comp_eq hS p.continuous hp hpβ
  obtain ⟨g, w, hg, hgq⟩ := hβ.exists_leaf_comp_eq hS q.continuous hq hqβ
  have h0 := hβ.isOpenEmbedding.injective
    ((hfp 0).trans (p.source.trans (q.source.symm.trans (hgq 0).symm)))
  have h1 := hβ.isOpenEmbedding.injective
    ((hfp 1).trans (p.target.trans (q.target.symm.trans (hgq 1).symm)))
  rw [Prod.mk.injEq] at h0 h1
  obtain ⟨h0, rfl⟩ := h0
  have hc : Continuous fun z : I × I => (AffineMap.lineMap (f z.2) (g z.2) (z.1 : ℝ), v) := by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  refine ⟨⟨⟨⟨fun z => β (AffineMap.lineMap (f z.2) (g z.2) (z.1 : ℝ), v),
    hβ.isOpenEmbedding.continuous.comp hc⟩, fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩, ?_⟩
  · simpa using hfp t
  · simpa using hgq t
  · rcases ht with rfl | rfl
    · simpa [h0] using hfp 0
    · simpa [h1.1] using hfp 1
  · exact (hβ.isLeafMap_iff hS hc).2 fun z => .of_forall fun w => rfl

end IsBox

end FurtherProofs.GraphManifold

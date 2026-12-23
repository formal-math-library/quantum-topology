/-
The foliation of codimension one that local heights define.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LocalHeights
import Canon.Lemmas.Topology.Pseudogroup.Transversal
import Mathlib.Topology.UnitInterval

/-!
# The foliation that local heights define

The charts whose last coordinate has the order of the heights form an atlas: between two of them the
last coordinate changes by an increasing homeomorphism of the line.

## Main statements

* `SameOrder.exists_homeomorph`: a function on a product with the line that has the order of the
  last coordinate is locally a homeomorphism of the line after that coordinate.
* `IsTautFoliation.exists_codimensionFoliation`: the heights of a taut foliation make the space a
  taut co-oriented foliation of codimension one.
-/

open Topology Set Filter Topology.Pseudogroup

noncomputable section

namespace FurtherProofs.GraphManifold

/-- Functions with the same order at a point order the points of a neighbourhood in the same way. -/
theorem SameOrder.exists_mem_nhds {X : Type*} [TopologicalSpace X] {x : X} {f g : X → ℝ}
    (h : SameOrder x f g) : ∃ U ∈ 𝓝 x, ∀ p ∈ U, ∀ q ∈ U, f p < f q ↔ g p < g q := by
  rwa [SameOrder, nhds_prod_eq, eventually_prod_self_iff'] at h

/-- A continuous function on a product with the line that has the order of the last coordinate is
locally a homeomorphism of the line after that coordinate. -/
theorem SameOrder.exists_homeomorph {E : Type*} [TopologicalSpace E] {f : E × ℝ → ℝ} {z : E × ℝ}
    (h : SameOrder z f Prod.snd) (hf : ∀ᶠ q in 𝓝 z, ContinuousAt f q) :
    ∃ g : ℝ ≃ₜ ℝ, ∀ᶠ q in 𝓝 z, f q = g q.2 := by
  obtain ⟨U, hU, hlt⟩ := h.exists_mem_nhds
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (inter_mem hU hf)
  obtain ⟨r, hr, hrB⟩ := (nhds_basis_Icc_pos z.2).mem_iff.1 hB
  set a := z.2 - r
  set b := z.2 + r
  have hab : a ≤ b := by grind
  have hI (t) (ht : t ∈ Icc a b) : (z.1, t) ∈ U ∩ {q | ContinuousAt f q} :=
    hAB ⟨mem_of_mem_nhds hA, hrB ht⟩
  have hle {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      f (z.1, s) ≤ f (z.1, t) :=
    not_lt.1 fun h => hst.not_gt ((hlt _ (hI t ht).1 _ (hI s hs).1).1 h)
  set p : ℝ → ℝ := fun t => projIcc a b hab t with hp
  have hpI (t) : p t ∈ Icc a b := (projIcc a b hab t).2
  set u : ℝ → ℝ := fun t => f (z.1, p t) + (t - p t) with hu
  have hcont : Continuous u := by
    refine continuous_iff_continuousAt.2 fun t => ContinuousAt.add ?_ (by fun_prop)
    exact ContinuousAt.comp (f := fun t => (z.1, p t)) (hI _ (hpI t)).2 (by fun_prop)
  have hmono : StrictMono u := fun s t hst => by
    have h1 : p s ≤ p t := monotone_projIcc hab hst.le
    have h2 : |p t - p s| ≤ |t - s| := abs_projIcc_sub_projIcc hab
    rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 hst.le)] at h2
    rcases h1.eq_or_lt with h | h
    · simp only [hu, h]
      linarith
    · have := (hlt _ (hI _ (hpI s)).1 _ (hI _ (hpI t)).1).2 h
      simp only [hu]
      linarith
  have hsurj : Function.Surjective u := by
    refine hcont.surjective
      (tendsto_atTop_mono (fun t => ?_)
        (tendsto_atTop_add_const_left _ (f (z.1, a) - b) tendsto_id))
      (tendsto_atBot_mono (fun t => ?_)
        (tendsto_atBot_add_const_left _ (f (z.1, b) - a) tendsto_id))
    · have := hle (left_mem_Icc.2 hab) (hpI t) (hpI t).1
      simp only [hu, id]
      linarith [(hpI t).2]
    · have := hle (hpI t) (right_mem_Icc.2 hab) (hpI t).2
      simp only [hu, id]
      linarith [(hpI t).1]
  refine ⟨(hmono.orderIsoOfSurjective u hsurj).toHomeomorph, ?_⟩
  filter_upwards [prod_mem_nhds hA (Icc_mem_nhds (sub_lt_self z.2 hr) (lt_add_of_pos_right z.2 hr))]
    with q hq
  have hq' : q ∈ U := (hAB ⟨hq.1, hrB hq.2⟩).1
  have h1 := hlt _ hq' _ (hI _ hq.2).1
  have h2 := hlt _ (hI _ hq.2).1 _ hq'
  simp only [lt_self_iff_false, iff_false, not_lt] at h1 h2
  simp only [OrderIso.coe_toHomeomorph, StrictMono.coe_orderIsoOfSurjective, hu, hp,
    projIcc_of_mem hab hq.2, sub_self, add_zero]
  exact h2.antisymm h1

variable {Y : Type*} [TopologicalSpace Y] {H : Y → Y → ℝ}

/-- The charts whose last coordinate has the order of the heights `H`. -/
def heightCharts (H : Y → Y → ℝ) :
    Set (OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin (3 - 1)) × EuclideanSpace ℝ (Fin 1))) :=
  {φ | ∀ y ∈ φ.source, SameOrder y (fun z => (φ z).2 0) (H y)}

/-- Where the heights define a foliation there is a chart whose last coordinate has their order. -/
theorem IsFoliatedAt.exists_heightChart {x : Y} (h : IsFoliatedAt H x) :
    ∃ φ ∈ heightCharts H, x ∈ φ.source := by
  obtain ⟨e, hx, he⟩ := h
  exact ⟨e.transHomeomorph (Complex.orthonormalBasisOneI.repr.toHomeomorph.prodCongr
    coordOne.toHomeomorph), he, hx⟩

variable {φ ψ : OpenPartialHomeomorph Y
  (EuclideanSpace ℝ (Fin (3 - 1)) × EuclideanSpace ℝ (Fin 1))}

/-- The change between two charts with the order of the heights keeps the order of the last
coordinate. -/
theorem sameOrder_symm_trans (hφ : φ ∈ heightCharts H) (hψ : ψ ∈ heightCharts H)
    {z : EuclideanSpace ℝ (Fin (3 - 1)) × EuclideanSpace ℝ (Fin 1)}
    (hz : z ∈ (φ.symm.trans ψ).source) :
    SameOrder z (fun q => ((φ.symm.trans ψ) q).2 0) fun q => q.2 0 := by
  refine ((hψ _ hz.2).trans (hφ _ (φ.map_target hz.1)).symm).comp (φ.continuousAt_symm hz.1)
    |>.trans (.of_eventuallyEq ?_)
  filter_upwards [φ.open_target.mem_nhds hz.1] with q hq
  simp [φ.right_inv hq]

/-- The change between two charts with the order of the heights sends slices to slices. -/
theorem symm_trans_mem_horizontal (hφ : φ ∈ heightCharts H) (hψ : ψ ∈ heightCharts H) :
    φ.symm.trans ψ ∈ horizontal (EuclideanSpace ℝ (Fin (3 - 1))) (EuclideanSpace ℝ (Fin 1)) := by
  intro z hz
  set k : EuclideanSpace ℝ (Fin (3 - 1)) × ℝ → _ := fun q => (q.1, coordOne q.2)
  have hk : Continuous k := by fun_prop
  have hkq (q) : k (q.1, q.2 0) = q := by rw [Prod.ext_iff]; exact ⟨rfl, coordOne_apply_zero _⟩
  have h := sameOrder_symm_trans hφ hψ hz
  rw [← hkq z] at h hz
  obtain ⟨g, hg⟩ := (h.comp hk.continuousAt).exists_homeomorph <| by
    filter_upwards [hk.continuousAt.eventually ((φ.symm.trans ψ).open_source.mem_nhds hz)] with q hq
    exact ((PiLp.continuous_apply 2 _ 0).comp continuous_snd).continuousAt.comp
      (((φ.symm.trans ψ).continuousAt hq).comp hk.continuousAt)
  refine ⟨(coordOne.symm.toHomeomorph.trans
    (g.trans coordOne.toHomeomorph)).toOpenPartialHomeomorph, mem_univ _, mem_univ _, ?_⟩
  have hm : Continuous fun q : EuclideanSpace ℝ (Fin (3 - 1)) × EuclideanSpace ℝ (Fin 1) =>
    (q.1, q.2 0) := by fun_prop
  filter_upwards [hm.continuousAt.eventually hg] with q hq
  rw [Function.comp_apply, hkq] at hq
  rw [← coordOne_apply_zero (((φ.symm.trans ψ) q).2), hq]
  rfl

variable {F : CodimensionFoliation 3 1 Y}

/-- A curve that crosses the leaves upwards is a closed transversal of a foliation whose charts
include those with the order of the heights. -/
theorem IsUpCurve.isClosedTransversal {γ : ℝ → Y} (hγ : IsUpCurve H γ)
    (hF : heightCharts H ⊆ F.charts) (h : ∀ t, IsFoliatedAt H (γ t)) : IsClosedTransversal F γ := by
  refine ⟨hγ.continuous, hγ.periodic, fun t => ?_⟩
  obtain ⟨φ, hφ, ht⟩ := (h t).exists_heightChart
  refine transverseAt_of_chart hγ.continuous.continuousAt (hF hφ) ht ?_
  obtain ⟨U, hU, hlt⟩ :=
    (((hφ _ ht).comp hγ.continuous.continuousAt).trans (hγ.sameOrder t)).exists_mem_nhds
  obtain ⟨δ, hδ, hδU⟩ := (nhds_basis_Ioo_pos t).mem_iff.1 hU
  exact ⟨δ, hδ, .inl fun a ha b hb => (hlt a (hδU ha) b (hδU hb)).2⟩

/-- A connected part of a leaf for the heights lies in one leaf of a foliation whose charts include
those with the order of the heights. -/
theorem IsLeafSet.mem_leaf {S : Set Y} (hS : IsLeafSet H S) (hF : heightCharts H ⊆ F.charts)
    (h : ∀ x ∈ S, IsFoliatedAt H x) {x y : Y} (hx : x ∈ S) (hy : y ∈ S) : y ∈ leaf F x := by
  refine hS.isPreconnected.induction₂ (fun x y => y ∈ leaf F x) (fun x hx => ?_)
    (fun _ _ _ _ _ _ => .trans _ _ _) (fun _ _ _ _ => .symm _ _) hx hy
  obtain ⟨φ, hφ, hxφ⟩ := (h x hx).exists_heightChart
  obtain ⟨U, hU, hlt⟩ := (hφ x hxφ).exists_mem_nhds
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hxφ)
  filter_upwards [hS.eventually_eq x hx, nhdsWithin_le_nhds hU,
    nhdsWithin_le_nhds (φ.open_source.mem_nhds hxφ),
    nhdsWithin_le_nhds ((φ.continuousAt hxφ).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))]
    with w hw hwU hwφ hwb
  refine mem_leaf_of_mem_box (hF hφ) hball hxφ hwφ (Metric.mem_ball_self hr) hwb ?_
  have h1 := hlt _ hwU _ (mem_of_mem_nhds hU)
  have h2 := hlt _ (mem_of_mem_nhds hU) _ hwU
  simp only [hw, lt_self_iff_false, iff_false, not_lt] at h1 h2
  rw [← coordOne_apply_zero (φ w).2, ← coordOne_apply_zero (φ x).2, h2.antisymm h1]

/-- The heights of a taut foliation make the space a taut co-oriented foliation of codimension
one. -/
theorem IsTautFoliation.exists_codimensionFoliation [T2Space Y] [SecondCountableTopology Y]
    (h : IsTautFoliation H ∅) :
    ∃ F : CodimensionFoliation 3 1 Y, IsCoorientable F ∧ IsTopologicallyTaut F := by
  have hH (x) : IsFoliatedAt H x := (h x (notMem_empty x)).1
  have hc (x) := (hH x).exists_heightChart
  set A : (horizontal (EuclideanSpace ℝ (Fin (3 - 1))) (EuclideanSpace ℝ (Fin 1))).Atlas Y :=
    ⟨heightCharts H, hc, fun _ hφ _ hψ => symm_trans_mem_horizontal hφ hψ⟩
  have hF : heightCharts H ⊆ A.toManifold.charts := A.charts_subset_charts_toManifold
  refine ⟨A.toManifold, ⟨_, hF, hc, fun φ hφ ψ hψ z hz => ?_⟩, fun x => ?_⟩
  · obtain ⟨U, hU, hlt⟩ := (sameOrder_symm_trans hφ hψ hz).exists_mem_nhds
    exact ⟨U, hU, fun p hp q hq => (hlt p hp q hq).2⟩
  · obtain ⟨S, γ, hS, hγ, hx, ⟨t, ht⟩, -⟩ := (h x (notMem_empty x)).2
    exact ⟨γ, hγ.isClosedTransversal hF fun t => hH _, t, hS.mem_leaf hF (fun x _ => hH x) hx ht⟩

end FurtherProofs.GraphManifold

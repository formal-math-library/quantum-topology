/-
A web outside the unit balls round two vertices.
-/
import Canon.Lemmas.FurtherProofs.TightWeb.Tripod
import Canon.Lemmas.Topology.CompactCurveEnds
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The arcs of a web with two vertices

A web with two vertices is a curve with six ends outside the unit balls round the vertices.

## Main definitions

* `FurtherProofs.TightWeb.arcs`: the web outside the balls.
* `FurtherProofs.TightWeb.arcEnd`: its six ends.

## Main results

* `FurtherProofs.TightWeb.isCurve_arcEnd`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff NNReal RealInnerProductSpace

namespace FurtherProofs.TightWeb

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N] {K V : Set N}
  {b : Bool → Space → N}

/-- A web without the open unit balls round two vertices. -/
def arcs (K : Set N) (b : Bool → Space → N) : Set N := K \ ⋃ s, b s '' ball 0 1

/-- The ends of the arcs on the unit spheres round two vertices. -/
def arcEnd (b : Bool → Space → N) (a : Bool × Fin 3) : N := b a.1 (tip a.2)

section

variable (hb : ∀ s, IsConeChart K V (b s)) (hd : Disjoint (range (b false)) (range (b true)))
include hb hd

omit [TopologicalSpace N] [ChartedSpace Space N] hb in
theorem eq_of_chart_eq {s s' : Bool} {x y : Space} (h : b s x = b s' y) : s = s' := by
  rcases s <;> rcases s'
  · rfl
  · exact absurd h (hd.ne_of_mem (mem_range_self x) (mem_range_self y))
  · exact absurd h.symm (hd.ne_of_mem (mem_range_self y) (mem_range_self x))
  · rfl

theorem chart_mem_arcs_iff {s : Bool} {x : Space} : b s x ∈ arcs K b ↔ x ∈ tripod ∧ 1 ≤ ‖x‖ := by
  have h1 : b s x ∈ K ↔ x ∈ tripod := by rw [← (hb s).preimage_web, mem_preimage]
  rw [arcs, mem_sdiff, h1, mem_iUnion, ← not_lt]
  refine and_congr_right fun _ ↦ not_congr ⟨?_, fun h ↦ ⟨s, x, by simpa using h, rfl⟩⟩
  rintro ⟨s', y, hy, h⟩
  obtain rfl := eq_of_chart_eq hd h
  obtain rfl := (hb s').isOpenEmbedding.injective h
  simpa using hy

theorem arcEnd_mem_arcs (a : Bool × Fin 3) : arcEnd b a ∈ arcs K b :=
  (chart_mem_arcs_iff hb hd).2
    ⟨mem_tripod_iff_exists.2 ⟨a.2, 1, zero_le_one, (one_smul _ _).symm⟩, (norm_tip _).ge⟩

theorem arcEnd_injective : Function.Injective (arcEnd b) := fun a a' h ↦ by
  have h1 := eq_of_chart_eq hd h
  obtain ⟨s, k⟩ := a
  obtain ⟨s', k'⟩ := a'
  obtain rfl : s = s' := h1
  exact Prod.ext rfl (tip_injective ((hb s).isOpenEmbedding.injective h))

theorem mem_range_arcEnd_iff {x : N} (hx : x ∈ arcs K b) :
    x ∈ range (arcEnd b) ↔ x ∈ ⋃ s, b s '' closedBall 0 1 := by
  rw [mem_iUnion]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.1, _, by simp [norm_tip], rfl⟩
  · rintro ⟨s, z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := (chart_mem_arcs_iff hb hd).1 hx
    obtain ⟨k, t, ht, rfl⟩ := mem_tripod_iff_exists.1 h1
    have h3 : ‖t • tip k‖ = 1 := le_antisymm (by simpa using hz) h2
    rw [norm_smul, norm_tip, mul_one, Real.norm_of_nonneg ht] at h3
    exact ⟨(s, k), by rw [h3, one_smul]; rfl⟩

/-- **The outside of the unit balls** round the vertices is a curve with six ends. -/
theorem isCurve_arcEnd [T2Space N] (hw : IsWeb K V) (hV : V = {b false 0, b true 0}) :
    OpenArc.IsCurve fun a ↦ (⟨arcEnd b a, arcEnd_mem_arcs hb hd a⟩ : arcs K b) := by
  have hmemB : ∀ x : arcs K b, (∃ a, ⟨arcEnd b a, arcEnd_mem_arcs hb hd a⟩ = x) ↔
      x.1 ∈ ⋃ s, b s '' closedBall 0 1 := fun x ↦ by
    rw [← mem_range_arcEnd_iff hb hd x.2]
    exact exists_congr fun a ↦ Subtype.ext_iff
  refine ⟨fun x hx ↦ ?_, fun ⟨s, k⟩ ↦ ?_⟩
  · rw [mem_range, hmemB] at hx
    have hB : IsClosed (⋃ s, b s '' closedBall 0 1) := isClosed_iUnion_of_finite fun s ↦
      ((isCompact_closedBall 0 1).image (hb s).isOpenEmbedding.continuous).isClosed
    have hxV : x.1 ∉ V := fun h ↦ hx (by
      rw [hV] at h
      rcases h with h | h <;> exact mem_iUnion.2 ⟨_, 0, by simp, h.symm⟩)
    obtain ⟨χ, hxχ, hx0, -, -, hχ⟩ := hw.exists_lineChart x.1 ⟨x.2.1, hxV⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (χ.isOpen_image_of_subset_source
      (χ.open_source.inter hB.isOpen_compl) inter_subset_left) 0 ⟨x.1, ⟨hxχ, hx⟩, hx0⟩
    set u : Space := EuclideanSpace.single 0 1
    have hmem : ∀ t : ℝ, |t| < ε → t • u ∈ χ.target ∧ χ.symm (t • u) ∈ arcs K b ∧
        χ.symm (t • u) ∉ ⋃ s, b s '' closedBall 0 1 := fun t ht ↦ by
      obtain ⟨y, ⟨hy, hyB⟩, hyt⟩ := hball (show t • u ∈ ball 0 ε by simpa [u, norm_smul])
      rw [← hyt, χ.left_inv hy]
      exact ⟨χ.map_source hy, ⟨(hχ y hy).2 (by simp [hyt, u]), fun h ↦ hyB
        (iUnion_mono (fun s ↦ image_mono ball_subset_closedBall) h)⟩, hyB⟩
    let c := OpenPartialHomeomorph.univBall (0 : ℝ) ε
    have hc : IsOpenEmbedding c := c.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
    have hcε : ∀ t, |c t| < ε := fun t ↦ by
      have := c.map_source (x := t) (by simp [c])
      rwa [OpenPartialHomeomorph.univBall_target _ hε, mem_ball_zero_iff] at this
    let g : ℝ → arcs K b := fun t ↦ ⟨χ.symm (c t • u), (hmem _ (hcε t)).2.1⟩
    have hχg : ∀ t, χ (g t).1 0 = c t := fun t ↦ by
      simp [g, χ.right_inv (hmem _ (hcε t)).1, u]
    have hg : IsOpenEmbedding g := by
      refine .of_continuous_injective_isOpenMap ?_ (fun s t hst ↦ hc.injective ?_) fun W hW ↦ ?_
      · exact (χ.continuousOn_symm.comp_continuous (by fun_prop (disch := exact hc.continuous))
          fun t ↦ (hmem _ (hcε t)).1).subtype_mk _
      · rw [← hχg, hst, hχg]
      · have : g '' W = Subtype.val ⁻¹' (χ.source ∩ χ ⁻¹' {z | z 0 ∈ c '' W}) := by
          ext y
          constructor
          · rintro ⟨t, ht, rfl⟩
            exact ⟨χ.map_target (hmem _ (hcε t)).1, t, ht, (hχg t).symm⟩
          · rintro ⟨hy, t, ht, hty⟩
            have hyu : χ y.1 = c t • u := by
              ext i
              have := (hχ y.1 hy).1 y.2.1
              fin_cases i <;> simp [u, this, hty]
            exact ⟨t, ht, Subtype.ext (by simp only [g, ← hyu, χ.left_inv hy])⟩
        rw [this]
        exact (χ.isOpen_inter_preimage ((hc.isOpenMap W hW).preimage (by fun_prop))).preimage
          continuous_subtype_val
    refine ⟨g, hg, ⟨0, Subtype.ext ?_⟩, ?_⟩
    · have : c 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
      simp only [g, this, zero_smul, ← hx0, χ.left_inv hxχ]
    · rintro _ ⟨t, rfl⟩
      exact fun h ↦ (hmem _ (hcε t)).2.2 ((hmemB _).1 h)
  · have hbs := (hb s).isOpenEmbedding
    have hnorm : ∀ t : ℝ≥0, ‖(1 + t : ℝ) • tip k‖ = 1 + t := fun t ↦ by
      rw [norm_smul, norm_tip, mul_one, Real.norm_of_nonneg (by positivity)]
    have hmem : ∀ t : ℝ≥0, b s ((1 + t : ℝ) • tip k) ∈ arcs K b := fun t ↦
      (chart_mem_arcs_iff hb hd).2 ⟨mem_tripod_iff_exists.2 ⟨k, _, by positivity, rfl⟩, by
        rw [hnorm]
        exact le_add_of_nonneg_right t.2⟩
    let h : ℝ≥0 → arcs K b := fun t ↦ ⟨b s ((1 + t : ℝ) • tip k), hmem t⟩
    have hh : IsOpenEmbedding h := by
      refine .of_continuous_injective_isOpenMap ?_ (fun t t' htt ↦ ?_) fun W hW ↦ ?_
      · exact Continuous.subtype_mk (by fun_prop (disch := exact hbs.continuous)) _
      · have := congrArg norm (hbs.injective (congrArg Subtype.val htt))
        rw [hnorm, hnorm] at this
        exact NNReal.eq (add_left_cancel this)
      · obtain ⟨W', hW', hWW⟩ := isOpen_induced_iff.1 hW
        have hWt : ∀ t : ℝ≥0, t ∈ W ↔ (t : ℝ) ∈ W' := fun t ↦ by
          rw [← hWW]
          rfl
        have : h '' W = Subtype.val ⁻¹' (b s '' {z | 0 < ⟪tip k, z⟫ ∧ ‖z‖ - 1 ∈ W'}) := by
          ext y
          constructor
          · rintro ⟨t, ht, rfl⟩
            refine mem_image_of_mem _ ⟨?_, ?_⟩
            · rw [real_inner_smul_right, inner_tip, if_pos rfl, mul_one]
              positivity
            · rwa [hnorm, add_sub_cancel_left, ← hWt]
          · rintro ⟨z, ⟨hz, hz'⟩, hzy⟩
            obtain ⟨h1, h2⟩ := (chart_mem_arcs_iff hb hd).1 (hzy ▸ y.2)
            obtain ⟨j, r, hr, rfl⟩ := mem_tripod_iff_exists.1 h1
            obtain rfl : k = j := by
              by_contra hkj
              rw [real_inner_smul_right, inner_tip, if_neg hkj] at hz
              linarith
            rw [norm_smul, norm_tip, mul_one, Real.norm_of_nonneg hr] at h2 hz'
            exact ⟨⟨r - 1, sub_nonneg.2 h2⟩, (hWt _).2 hz', Subtype.ext ((congrArg
              (fun r' : ℝ ↦ b s (r' • tip k)) (add_sub_cancel 1 r)).trans hzy)⟩
        rw [this]
        have hO : IsOpen {z | 0 < ⟪tip k, z⟫} :=
          isOpen_lt continuous_const (continuous_const.inner continuous_id)
        exact (hbs.isOpenMap _ (hO.inter (hW'.preimage
          (continuous_norm.sub continuous_const)))).preimage continuous_subtype_val
    refine ⟨h, hh, Subtype.ext (by simp [h, arcEnd]), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_compl_iff, mem_range, hmemB, mem_iUnion]
    rintro ⟨s', z, hz, h⟩
    obtain rfl := eq_of_chart_eq hd h
    rw [hbs.injective h, mem_closedBall_zero_iff, hnorm, add_le_iff_nonpos_right] at hz
    exact hz.not_gt ht

end

end FurtherProofs.TightWeb

/-
Circles of plane curves with nothing inside can be removed.
-/
import Canon.Lemmas.Jordan.SmoothDisc
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Groups

/-!
# Removing circles

A curve in the plane consists of the zeros of a smooth function.  A circle of it with nothing inside
disappears, if the function becomes larger or smaller near the disc which the circle bounds.

## Main results

* `FurtherProofs.SingularCube.IsPicture.exists_remove`
-/

open Set Filter Jordan
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.SingularCube

variable {o f : ℂ → ℝ} {C D K Z : Set ℂ}

/-- The function with the other sign. -/
theorem IsPicture.neg (hf : IsPicture o f) : IsPicture (-o) (-f) where
  contDiff := hf.contDiff.neg
  fderiv_ne_zero {z} hz := by
    rw [fderiv_neg, neg_ne_zero]
    exact hf.fderiv_ne_zero (neg_eq_zero.1 hz)
  eventuallyEq := hf.eventuallyEq.mono fun z hz => congrArg Neg.neg hz
  finite := by
    have h : (-f) ⁻¹' {0} = f ⁻¹' {0} := by
      ext z
      simp
    rw [h]
    exact hf.finite

/-- The circles of a curve without one of them. -/
theorem IsCircleOf.of_sdiff (hC : IsCircleOf Z C) (hD : IsCircleOf (Z \ C) D) : IsCircleOf Z D := by
  refine ⟨hD.isJordanCurve, hD.subset.trans sdiff_subset, ?_⟩
  have h : Z \ D = (Z \ C) \ D ∪ C := by
    ext z
    have h1 (hz : z ∈ C) := hC.subset hz
    have h2 (hz : z ∈ D) := (hD.subset hz).2
    simp only [Set.mem_sdiff, mem_union]
    tauto
  rw [h]
  exact hD.isClosed.union hC.isJordanCurve.isCompact.isClosed

/-- If a function is positive inside a circle of its zeros, it is negative outside near this
circle. -/
theorem IsPicture.eventually_neg_or_mem (hf : IsPicture o f) (hC : IsCircleOf (f ⁻¹' {0}) C)
    (h : ∀ z ∈ inside C, 0 < f z) {p : ℂ} (hp : p ∈ C) : ∀ᶠ z in 𝓝 p, f z < 0 ∨ z ∈ cell C := by
  obtain ⟨e, hpe, heU, hef, -, -⟩ := PlaneCurve.exists_chart hC.isClosed.isOpen_compl
    (fun h => h.2 hp) hf.contDiff.contDiffOn (hf.fderiv_ne_zero (hC.subset hp))
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hpe)
  have hN : e.source ∩ e ⁻¹' Metric.ball (e p) r ∈ 𝓝 p :=
    inter_mem (e.open_source.mem_nhds hpe)
      ((e.continuousAt hpe).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  -- the points with positive values near `p` lie inside
  have h1 : IsPreconnected (e.symm '' (Metric.ball (e p) r ∩ {q | 0 < q.1})) :=
    ((convex_ball _ _).inter (convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      0)).isPreconnected.image _ (e.continuousOn_symm.mono fun q hq => hrt hq.1)
  have h2 {z : ℂ} (hz : z ∈ e.source ∩ e ⁻¹' Metric.ball (e p) r) (hfz : 0 < f z) :
      z ∈ e.symm '' (Metric.ball (e p) r ∩ {q | 0 < q.1}) :=
    ⟨e z, ⟨hz.2, (hfz.trans_eq (hef z hz.1).symm : 0 < (e z).1)⟩, e.left_inv hz.1⟩
  obtain ⟨y, hyN, hy⟩ := mem_closure_iff_nhds.1
    (frontier_subset_closure (hC.isJordanCurve.frontier_inside.superset hp)) _ hN
  have h3 := subset_inside_of_isPreconnected h1 (disjoint_left.2 ?_) (h2 hyN (h y hy)) hy
  · filter_upwards [hN] with z hz
    rcases lt_trichotomy (f z) 0 with h0 | h0 | h0
    · exact .inl h0
    · exact .inr (.inr (by_contra fun hzC => heU hz.1 ⟨h0, hzC⟩))
    · exact .inr (.inl (h3 (h2 hz h0)))
  · rintro _ ⟨q, ⟨hq, hq0⟩, rfl⟩ hqC
    have h4 := hef _ (e.map_target (hrt hq))
    rw [e.right_inv (hrt hq), show f (e.symm q) = 0 from hC.subset hqC] at h4
    exact hq0.ne' h4

/-- The case of a positive function. -/
private theorem exists_remove_of_pos (hf : IsPicture o f) (hC : IsCircleOf (f ⁻¹' {0}) C)
    (h : ∀ z ∈ inside C, 0 < f z) (hK : IsClosed K) (hKC : Disjoint (cell C) K) :
    ∃ φ : ℂ → ℝ, IsPicture o (f + φ) ∧ (f + φ) ⁻¹' {0} = f ⁻¹' {0} \ C ∧
      Disjoint (tsupport φ) K ∧ φ ≤ 0 := by
  have hJ := hC.isJordanCurve
  set N := interior {z | f z < 0 ∨ z ∈ cell C} ∩ Kᶜ
  have hCN : cell C ⊆ N := fun z hz => by
    refine ⟨mem_interior_iff_mem_nhds.2 ?_, disjoint_left.1 hKC hz⟩
    rcases hz with hz | hz
    · filter_upwards [hJ.isOpen_inside.mem_nhds hz] with y hy using .inr (.inl hy)
    · exact hf.eventually_neg_or_mem hC h hz
  obtain ⟨χ, hχ, hχI, hχ1, L, hL, hLN, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    hJ.isCompact_cell (isOpen_interior.inter hK.isOpen_compl) hCN
  obtain ⟨l, hl⟩ := hJ.isCompact_cell.bddAbove_image hf.contDiff.continuous.continuousOn
  set φ : ℂ → ℝ := fun z => -(|l| + 1) * χ z
  have hφ (z : ℂ) : φ z = -(|l| + 1) * χ z := rfl
  have hφ' (z : ℂ) : φ z ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [abs_nonneg l]) (hχI z).1
  have hφ0 (z : ℂ) (hz : z ∉ L) : φ z = 0 := by rw [hφ, hχ0 z hz, mul_zero]
  have hN {z : ℂ} (hz : z ∈ N) : f z + φ z < 0 := by
    by_cases hzC : z ∈ cell C
    · rw [hφ, hχ1.self_of_nhdsSet z hzC]
      linarith [hl (mem_image_of_mem f hzC), le_abs_self l]
    · linarith [hφ' z, (interior_subset hz.1).resolve_right hzC]
  have hZ : (f + φ) ⁻¹' {0} = f ⁻¹' {0} \ C := by
    ext z
    constructor
    · intro hz
      have h1 : z ∉ N := fun h => (hN h).ne hz
      refine ⟨?_, fun h => h1 (hCN (subset_cell C h))⟩
      have h2 : f z + φ z = 0 := hz
      rwa [hφ0 z fun h => h1 (hLN h), add_zero] at h2
    · rintro ⟨hz, hzC⟩
      have h1 : z ∉ N := fun hzN => (interior_subset hzN.1).elim (fun h => h.ne hz)
        fun h' => h'.elim (fun h' => (h z h').ne' hz) hzC
      show f z + φ z = 0
      rw [hφ0 z fun h => h1 (hLN h), add_zero]
      exact hz
  refine ⟨φ, ⟨hf.contDiff.add (contDiff_const.mul hχ), fun {z} hz => ?_, ?_, ?_⟩, hZ, ?_, hφ'⟩
  · have h1 : f + φ =ᶠ[𝓝 z] f := by
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h => (hN (hLN h)).ne hz] with y hy
      rw [Pi.add_apply, hφ0 y hy, add_zero]
    rw [h1.fderiv_eq]
    exact hf.fderiv_ne_zero (hZ.subset hz).1
  · filter_upwards [hf.eventuallyEq, hL.compl_mem_cocompact] with z hz hzL
    rw [Pi.add_apply, hφ0 z hzL, add_zero, hz]
  · rw [hZ]
    exact hf.finite.subset fun D hD => hC.of_sdiff hD
  · exact disjoint_left.2 fun z hz hzK => (hLN (closure_minimal
      (fun y (hy : φ y ≠ 0) => by_contra fun h => hy (hφ0 y h)) hL.isClosed hz)).2 hzK

/-- **A circle with nothing inside can be removed** by a change of one sign near its cell. -/
theorem IsPicture.exists_remove (hf : IsPicture o f) (hC : IsCircleOf (f ⁻¹' {0}) C)
    (h : Disjoint (inside C) (f ⁻¹' {0})) (hK : IsClosed K) (hKC : Disjoint (cell C) K) :
    ∃ φ : ℂ → ℝ, IsPicture o (f + φ) ∧ (f + φ) ⁻¹' {0} = f ⁻¹' {0} \ C ∧
      Disjoint (tsupport φ) K ∧
      (φ ≤ 0 ∧ (∀ z ∈ inside C, 0 < f z) ∨ 0 ≤ φ ∧ ∀ z ∈ inside C, f z < 0) := by
  have h0 (z : ℂ) (hz : z ∈ inside C) : f z ≠ 0 := disjoint_left.1 h hz
  obtain h1 | h1 : (∀ z ∈ inside C, 0 < f z) ∨ ∀ z ∈ inside C, f z < 0 := by
    by_contra! ⟨⟨y, hy, hy'⟩, z, hz, hz'⟩
    obtain ⟨x, hx, hx'⟩ := hC.isJordanCurve.isConnected_inside.isPreconnected.intermediate_value
      hy hz hf.contDiff.continuous.continuousOn ⟨hy', hz'⟩
    exact h0 x hx hx'
  · obtain ⟨φ, h2, h3, h4, h5⟩ := exists_remove_of_pos hf hC h1 hK hKC
    exact ⟨φ, h2, h3, h4, .inl ⟨h5, h1⟩⟩
  · have h2 (g : ℂ → ℝ) : (-g) ⁻¹' {0} = g ⁻¹' {0} := by
      ext z
      simp
    obtain ⟨φ, h3, h4, h5, h6⟩ := exists_remove_of_pos hf.neg ((h2 f).symm ▸ hC)
      (fun z hz => neg_pos.2 (h1 z hz)) hK hKC
    have h7 : f + -φ = -(-f + φ) := by
      rw [neg_add, neg_neg]
    refine ⟨-φ, ?_, ?_, ?_, .inr ⟨neg_nonneg.2 h6, h1⟩⟩
    · rw [h7, ← neg_neg o]
      exact h3.neg
    · rw [h7, h2, h4, h2]
    · rwa [tsupport, Function.support_neg]

end FurtherProofs.SingularCube

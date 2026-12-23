/-
Circles of plane curves can be born.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Circles
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Saddle

/-!
# Births of circles

A curve in the plane consists of the zeros of a smooth function.  If it does not meet the cell of a
circle, this circle can be added to it by a change of one sign.

## Main results

* `FurtherProofs.SingularCube.IsPicture.exists_birth`
-/

open Set Filter Jordan
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.SingularCube

variable {o o' f h : ℂ → ℝ} {C : Set ℂ}

/-- The case of positive functions. -/
private theorem exists_birth_of_pos (hf : IsPicture o f) (hh : IsPicture o' h)
    (hC : IsCircleOf (h ⁻¹' {0}) C) (hi : ∀ z ∈ inside C, 0 < h z) (hCf : ∀ z ∈ cell C, 0 < f z) :
    ∃ g, IsPicture o g ∧ g ⁻¹' {0} = f ⁻¹' {0} ∪ C ∧ g ≤ f := by
  have hJ := hC.isJordanCurve
  set N := interior {z | h z < 0 ∨ z ∈ cell C} ∩ {z | 0 < f z}
  have hCN : cell C ⊆ N := fun z hz => by
    refine ⟨mem_interior_iff_mem_nhds.2 ?_, hCf z hz⟩
    rcases hz with hz | hz
    · filter_upwards [hJ.isOpen_inside.mem_nhds hz] with y hy using .inr (.inl hy)
    · exact hh.eventually_neg_or_mem hC hi hz
  obtain ⟨χ, hχ, hχI, hχ1, L, hL, hLN, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    hJ.isCompact_cell (isOpen_interior.inter (isOpen_lt continuous_const hf.contDiff.continuous))
      hCN
  -- a small multiple of the other function
  obtain ⟨ε, hε, hεL⟩ : ∃ ε > 0, ∀ z ∈ L, 0 ≤ f z + ε * h z := by
    obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn hh.contDiff.continuous.continuousOn
    rcases L.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun _ h => h.elim⟩
    obtain ⟨y, hy, hmin⟩ := hL.exists_isMinOn hne hf.contDiff.continuous.continuousOn
    have hy0 : 0 < f y := (hLN hy).2
    have hM0 : 0 < |M| + 1 := by positivity
    refine ⟨f y / (|M| + 1), div_pos hy0 hM0, fun z hz => ?_⟩
    have h1 : f y ≤ f z := hmin hz
    have h2 := (neg_le_of_abs_le ((hM z hz).trans (le_abs_self M)))
    have h3 : f y / (|M| + 1) * h z ≥ f y / (|M| + 1) * -|M| :=
      mul_le_mul_of_nonneg_left h2 (div_pos hy0 hM0).le
    have h4 : f y / (|M| + 1) * |M| ≤ f y := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hM0]
      nlinarith
    linarith
  set g : ℂ → ℝ := fun z => f z - χ z * (f z + ε * h z)
  have hg (z) : g z = (1 - χ z) * f z - ε * χ z * h z := by
    show f z - χ z * (f z + ε * h z) = _
    ring
  have hg0 {z} (hz : z ∉ L) : g z = f z := by
    rw [hg, hχ0 z hz]
    ring
  have hgC {z} (hz : z ∈ cell C) : g =ᶠ[𝓝 z] fun z => -ε * h z := by
    filter_upwards [mem_nhdsSet_iff_forall.1 hχ1 z hz] with y hy
    rw [hg, hy]
    ring
  have hgL {z} (hz : z ∈ L) (hzC : z ∉ cell C) : 0 < g z := by
    have h1 : 0 < f z := (hLN hz).2
    have h2 : h z < 0 := (interior_subset (hLN hz).1).resolve_right hzC
    rw [hg]
    rcases (hχI z).1.eq_or_lt with h3 | h3
    · rw [← h3]
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 (hχI z).2) h1.le, mul_pos (mul_pos hε h3) (neg_pos.2 h2)]
  have hZ : g ⁻¹' {0} = f ⁻¹' {0} ∪ C := by
    ext z
    by_cases hzC : z ∈ cell C
    · have h1 : g z = -ε * h z := (hgC hzC).self_of_nhds
      have h2 : z ∉ f ⁻¹' {0} := fun h => (hCf z hzC).ne' h
      have h3 : h z = 0 ↔ z ∈ C := ⟨fun h3 => hzC.resolve_left fun h4 => (hi z h4).ne' h3,
        fun h3 => hC.subset h3⟩
      rw [mem_union, or_iff_right h2, ← h3]
      show g z = 0 ↔ _
      rw [h1, mul_eq_zero, or_iff_right (neg_ne_zero.2 hε.ne')]
    · have h2 : z ∉ C := fun h => hzC (subset_cell C h)
      rw [mem_union, or_iff_left h2]
      show g z = 0 ↔ f z = 0
      by_cases hzL : z ∈ L
      · exact ⟨fun h => ((hgL hzL hzC).ne' h).elim, fun h => ((hLN hzL).2.ne' h).elim⟩
      · rw [hg0 hzL]
  have hCg : IsCircleOf (g ⁻¹' {0}) C := by
    refine ⟨hJ, hZ ▸ subset_union_right, ?_⟩
    rw [hZ, union_sdiff_right, Disjoint.sdiff_eq_left]
    · exact isClosed_singleton.preimage hf.contDiff.continuous
    · exact disjoint_left.2 fun z hz hzC => (hCf z (subset_cell C hzC)).ne' hz
  refine ⟨g, ⟨?_, fun {z} hz => ?_, ?_, ?_⟩, hZ, fun z => ?_⟩
  · exact hf.contDiff.sub (hχ.mul (hf.contDiff.add (contDiff_const.mul hh.contDiff)))
  · rcases hZ.subset hz with h1 | h1
    · have h2 : g =ᶠ[𝓝 z] f := by
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h2 => (hLN h2).2.ne' h1] with y hy
        exact hg0 hy
      rw [h2.fderiv_eq]
      exact hf.fderiv_ne_zero h1
    · rw [(hgC (subset_cell C h1)).fderiv_eq, fderiv_const_mul
        (hh.contDiff.differentiable (by simp) z)]
      exact smul_ne_zero (neg_ne_zero.2 hε.ne') (hh.fderiv_ne_zero (hC.subset h1))
  · filter_upwards [hf.eventuallyEq, hL.compl_mem_cocompact] with z hz hzL
    rw [hg0 hzL, hz]
  · refine (hf.finite.insert C).subset fun D hD => ?_
    by_cases hDC : D = C
    · exact .inl hDC
    · have h1 := hCg.sdiff_iff.2 ⟨hD, hDC⟩
      rw [hZ, union_sdiff_right, Disjoint.sdiff_eq_left] at h1
      · exact .inr h1
      · exact disjoint_left.2 fun z hz hzC => (hCf z (subset_cell C hzC)).ne' hz
  · by_cases hzL : z ∈ L
    · exact sub_le_self _ (mul_nonneg (hχI z).1 (hεL z hzL))
    · exact (hg0 hzL).le

/-- A continuous function without zeros on a connected set has one sign there. -/
private theorem pos_or_neg {s : Set ℂ} (hs : IsPreconnected s) (hf : Continuous f)
    (h0 : ∀ z ∈ s, f z ≠ 0) : (∀ z ∈ s, 0 < f z) ∨ ∀ z ∈ s, f z < 0 := by
  by_contra! ⟨⟨y, hy, hy'⟩, z, hz, hz'⟩
  obtain ⟨x, hx, hx'⟩ := hs.intermediate_value hy hz hf.continuousOn ⟨hy', hz'⟩
  exact h0 x hx hx'

/-- **A circle can be born** in a curve that does not meet its cell.  Here `h` is any function that
has the circle among its zeros. -/
theorem IsPicture.exists_birth (hf : IsPicture o f) (hh : IsPicture o' h)
    (hC : IsCircleOf (h ⁻¹' {0}) C) (hi : Disjoint (inside C) (h ⁻¹' {0}))
    (hCf : Disjoint (cell C) (f ⁻¹' {0})) :
    ∃ g, IsPicture o g ∧ g ⁻¹' {0} = f ⁻¹' {0} ∪ C ∧ (g ≤ f ∨ f ≤ g) := by
  have hJ := hC.isJordanCurve
  wlog h1 : ∀ z ∈ inside C, 0 < h z generalizing o' h
  · refine this hh.neg (by rwa [preimage_neg_zero]) (by rwa [preimage_neg_zero]) fun z hz => ?_
    exact neg_pos.2 ((pos_or_neg hJ.isConnected_inside.isPreconnected hh.contDiff.continuous
      fun z hz => disjoint_left.1 hi hz).resolve_left h1 z hz)
  wlog h2 : ∀ z ∈ cell C, 0 < f z generalizing o f
  · obtain ⟨g, hg, hg0, hgf⟩ := this hf.neg (by rwa [preimage_neg_zero]) fun z hz => neg_pos.2
      ((pos_or_neg (hJ.cell_eq_closure ▸ hJ.isConnected_inside.isPreconnected.closure)
        hf.contDiff.continuous fun z hz => disjoint_left.1 hCf hz).resolve_left h2 z hz)
    refine ⟨-g, by simpa using hg.neg, ?_, hgf.symm.imp (fun h => ?_) fun h => ?_⟩
    · rwa [preimage_neg_zero, ← preimage_neg_zero f]
    · simpa using neg_le_neg h
    · simpa using neg_le_neg h
  obtain ⟨g, hg, hg0, hgf⟩ := exists_birth_of_pos hf hh hC h1 h2
  exact ⟨g, hg, hg0, .inl hgf⟩

end FurtherProofs.SingularCube

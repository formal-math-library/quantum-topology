/-
Smooth maps with compact support in the open half plane are dense in the right-hand sides.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.OpenTests
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Smooth right-hand sides

The smooth maps with compact support in the open half plane, times the scale, are right-hand sides
for every weight, and they are dense.  So every right-hand side is the sum of one of them and of one
in a given closed subspace of finite codimension.

## Main definitions

* `ScaledHalfPlane.openTests`: the smooth maps with compact support in the open half plane.

## Main results

* `ScaledHalfPlane.memLp_of_openTests`, `ScaledHalfPlane.dense_openTests`
* `ScaledHalfPlane.exists_eq_add_openTests`: complements of subspaces of finite codimension.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace ScaledHalfPlane

/-- The smooth maps with compact support in the open half plane. -/
def openTests (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Submodule ℝ (ℂ → E) where
  carrier := {g | ContDiff ℝ ∞ g ∧ ∃ K ⊆ {z : ℂ | 0 < z.im}, IsCompact K ∧ ∀ z ∉ K, g z = 0}
  zero_mem' := ⟨contDiff_const, ∅, empty_subset _, isCompact_empty, fun _ _ => rfl⟩
  add_mem' := by
    rintro g g' ⟨hg, K, hK, hKc, hKg⟩ ⟨hg', K', hK', hKc', hKg'⟩
    refine ⟨hg.add hg', K ∪ K', union_subset hK hK', hKc.union hKc', fun z hz => ?_⟩
    rw [Pi.add_apply, hKg z fun h => hz (.inl h), hKg' z fun h => hz (.inr h), add_zero]
  smul_mem' := by
    rintro c g ⟨hg, K, hK, hKc, hKg⟩
    exact ⟨contDiff_const.smul hg, K, hK, hKc, fun z hz => by
      rw [Pi.smul_apply, hKg z hz, smul_zero]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Finset ℂ} {C : ℝ} {w : ℂ → ℝ}

/-- The product of a smooth map with compact support in the open half plane with a function that is
smooth there. -/
theorem smul_mem_openTests {g : ℂ → E} (hg : g ∈ openTests E) {r : ℂ → ℝ}
    (hr : ContDiffOn ℝ ∞ r {z | 0 < z.im}) : (fun z => r z • g z) ∈ openTests E := by
  obtain ⟨hg, K, hK, hKc, hKg⟩ := hg
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, K, hK, hKc, fun z hz =>
    (congrArg (r z • ·) (hKg z hz)).trans (smul_zero _)⟩
  by_cases hz : z ∈ K
  · exact (hr.contDiffAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (hK hz))).smul
      hg.contDiffAt
  · refine contDiffAt_const (c := (0 : E)).congr_of_eventuallyEq ?_
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hz] with y hy
    rw [hKg y hy, smul_zero]

/-- The scale is smooth inside the half plane. -/
theorem contDiffOn_scale (hX : IsMarking X) : ContDiffOn ℝ ∞ (scale X) {z | 0 < z.im} := fun _ hz =>
  (contDiffAt_scale hX.1 (subset_diff_of_pos hX subset_rfl hz).2).contDiffWithinAt

/-- Smooth maps with compact support in the open half plane are in `L⁴`, for every weight. -/
theorem memLp_of_openTests (hX : IsMarking X) (hw : IsWeight X C w) {g : ℂ → E}
    (hg : g ∈ openTests E) : MemLp g 4 (area X w) := by
  obtain ⟨hg, K, hK, hKc, hKg⟩ := hg
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hg.continuous.continuousOn
  have h1 : g = K.indicator g := by
    ext z
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, hKg z hz]
  rw [h1, memLp_indicator_iff_restrict hKc.measurableSet]
  have : IsFiniteMeasure ((area X w).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact area_lt_top hw hKc (subset_diff_of_pos hX hK)⟩
  exact .of_bound hg.continuous.aestronglyMeasurable M
    (ae_restrict_of_forall_mem hKc.measurableSet hM)

/-- Smooth maps with compact support in the open half plane, times the scale, are dense. -/
theorem dense_openTests (hX : IsMarking X) (hw : IsWeight X C w) :
    Dense {f : Lp E 4 (area X w) | ∃ g ∈ openTests E, f =ᵐ[area X w] fun z => scale X z • g z} := by
  refine fun f => Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨g, hg, hgc, hgs, hgm, hfg⟩ := exists_eLpNorm_sub_le_of_isOpen
    (isOpen_lt continuous_const Complex.continuous_im)
    (Measure.restrict_eq_self_of_ae_mem (ae_pos_area X w))
    (fun K hK hKc => area_lt_top hw hKc (subset_diff_of_pos hX hK)) (p := 4) (by simp) (Lp.memLp f)
    (ENNReal.ofReal_pos.2 (by positivity : 0 < ε / 3)).ne'
  -- smoothing keeps the support
  set m := (area X w (tsupport g)).toReal ^ (1 / 4 : ℝ)
  have hm : 0 ≤ m := by positivity
  obtain ⟨h, hh, hgh, hhs⟩ := hg.exists_contDiff_approx ⊤ (ε := fun _ => ε / 3 / (1 + m))
    continuous_const fun _ => by positivity
  have hh0 : h ∈ openTests E := ⟨hh, tsupport g, hgs, hgc, fun z hz =>
    Function.notMem_support.1 fun h => hz (subset_tsupport g (hhs h))⟩
  have h1 : eLpNorm (g - h) 4 (area X w) ≤ ENNReal.ofReal (ε / 3) := by
    refine (eLpNorm_sub_le_of_dist_bdd (area X w) (by simp) (isClosed_tsupport g).measurableSet
      (c := ε / 3 / (1 + m)) (by positivity) (fun z => (dist_comm _ _).trans_le (hgh z).le)
      (subset_tsupport g) (hhs.trans (subset_tsupport g))).trans ?_
    rw [ENNReal.toReal_ofNat, ← ENNReal.ofReal_toReal
      (area_lt_top hw hgc (subset_diff_of_pos hX hgs)).ne,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hhm := memLp_of_openTests hX hw hh0
  have hr : ContDiffOn ℝ ∞ (fun z => (scale X z)⁻¹) {z | 0 < z.im} := (contDiffOn_scale hX).inv
    fun z hz => (scale_pos hX.1 (subset_diff_of_pos hX subset_rfl hz).2).ne'
  refine ⟨hhm.toLp h, ⟨fun z => (scale X z)⁻¹ • h z, smul_mem_openTests hh0 hr, ?_⟩, ?_⟩
  · filter_upwards [hhm.coeFn_toLp, ae_mem_area X w] with z hz hzX
    rw [hz, smul_inv_smul₀ (scale_pos hX.1 hzX.2).ne']
  · have h2 : eLpNorm (⇑f - h) 4 (area X w) ≤ ENNReal.ofReal (ε / 3 + ε / 3) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ← sub_add_sub_cancel (⇑f) g h]
      exact (eLpNorm_add_le ((Lp.memLp f).1.sub hgm.1) (hgm.1.sub hhm.1) (by norm_num)).trans
        (add_le_add hfg h1)
    rw [dist_eq_norm, ← Lp.toLp_coeFn f (Lp.memLp f), ← MemLp.toLp_sub, Lp.norm_toLp]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) h2).trans_lt (by linarith)

/-- Every right-hand side is the sum of one in a given closed subspace of finite codimension and of
a smooth map with compact support in the open half plane, times the scale. -/
theorem exists_eq_add_openTests (hX : IsMarking X) (hw : IsWeight X C w)
    {R : Submodule ℝ (Lp E 4 (area X w))} (hR : IsClosed (R : Set (Lp E 4 (area X w))))
    [FiniteDimensional ℝ (Lp E 4 (area X w) ⧸ R)] (f : Lp E 4 (area X w)) :
    ∃ r ∈ R, ∃ g ∈ openTests E, f =ᵐ[area X w] fun z => r z + scale X z • g z := by
  let D : Submodule ℝ (Lp E 4 (area X w)) :=
    { carrier := {f | ∃ g ∈ openTests E, f =ᵐ[area X w] fun z => scale X z • g z}
      zero_mem' := ⟨0, zero_mem _, (Lp.coeFn_zero _ _ _).trans (.of_forall fun z =>
        (smul_zero _).symm)⟩
      add_mem' := by
        rintro f f' ⟨g, hg, h⟩ ⟨g', hg', h'⟩
        refine ⟨g + g', add_mem hg hg', ?_⟩
        filter_upwards [Lp.coeFn_add f f', h, h'] with z hz h h'
        rw [hz, Pi.add_apply, h, h', ← smul_add, Pi.add_apply]
      smul_mem' := by
        rintro c f ⟨g, hg, h⟩
        refine ⟨c • g, Submodule.smul_mem _ c hg, ?_⟩
        filter_upwards [Lp.coeFn_smul c f, h] with z hz h
        rw [hz, Pi.smul_apply, h, Pi.smul_apply, smul_comm] }
  have h : R ⊔ D = ⊤ := SetLike.coe_injective
    ((Submodule.isClosed_mono_of_finiteDimensional_quotient hR le_sup_left).closure_eq.symm.trans
      ((dense_openTests hX hw).mono (SetLike.coe_subset_coe.2 le_sup_right)).closure_eq)
  obtain ⟨r, hr, d, ⟨g, hg, hd⟩, rfl⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top (x := f))
  refine ⟨r, hr, g, hg, ?_⟩
  filter_upwards [Lp.coeFn_add r d, hd] with z hz h
  rw [hz, Pi.add_apply, h]

end ScaledHalfPlane

end

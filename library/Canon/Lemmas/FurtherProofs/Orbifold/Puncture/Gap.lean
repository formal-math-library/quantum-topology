/-
The slices of connections near the points which a four-orbifold is punctured at have a gap.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Curvature
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.GapTransform
import Canon.Lemmas.FurtherProofs.Orbifold.Universal.SliceGauge

/-!
# Connections near the points

On the new ends of a punctured four-orbifold the connections of the orbifold tend to a flat
connection.  If this has no parallel sections, then the covariant derivatives along the slices which
are near the points bound all sections.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.exists_flat`: some connection is constant
  and flat near the points.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.exists_hasGap`: near the points the
  slices of a connection have a gap.
-/

open scoped Matrix NNReal Quaternion Topology
open Filter
open FurtherProofs.InstantonKnot (norm_tailForm_le tailForm)
open FurtherProofs.InstantonKnot.QuaternionBundle (sliceForm)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M M' : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [TopologicalSpace M'] [OrbifoldSpace I M']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ ι : Type*} {N : κ → SliceDatum J}
  {N₀ : ι → SliceDatum J} {ε : κ → ℝ} {T : MetricFrame I M 4} {T' : MetricFrame I M' 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M} (p : Puncture W' W j q K)
  {A : M → FormSpace}

omit [I.Boundaryless] [J.Boundaryless] in
private theorem abs_matrix_le (y : M') (i k : Fin 4) : |p.matrix y i k| ≤ p.factor y := by
  have h1 := congrFun (congrFun (p.matrix_mul_transpose y) i) i
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
  refine abs_le_of_sq_le_sq (le_of_le_of_eq ?_ h1) (p.factor_pos y).le
  exact (sq _).trans_le (Finset.single_le_sum (f := fun k => p.matrix y i k * (p.matrix y)ᵀ k i)
    (fun k _ => mul_self_nonneg _) (Finset.mem_univ k))

/-- The slices of a connection near the points are connections. -/
theorem isConnection_slice_pull (hA : F.IsConnection A) (i : ι) {t : ℝ} (ht : 0 < t) :
    (N₀ i).bundle.IsConnection (sliceForm (W'.endAt (.inr i)).map t (p.pull A)) :=
  isConnection_slice (W'.endAt (.inr i)).isIdentification
    (fun y => ((W'.endAt (.inr i)).mem_source_map (t, y)).2 ((one_mul t).symm ▸ ht))
    (p.isConnection_pull hA)

/-- The slices of a connection are nearly flat near the points. -/
private theorem exists_norm_curvature_slice_le (hA : F.IsConnection A) (i : ι) : ∃ C, ∀ t > 0,
    ∀ a b y, ‖(N₀ i).bundle.curvature (sliceForm (W'.endAt (.inr i)).map t (p.pull A)) a b y‖ ≤
      C * Real.exp (-t) ^ 2 := by
  obtain ⟨r, hr⟩ := p.exists_factor_eq i
  obtain ⟨D, hD⟩ := p.isCompact.exists_bound_of_continuousOn
    hA.isSmooth_curvature.continuous_norm.continuousOn
  refine ⟨16 * (r ^ 2 * D), fun t ht a b y => ?_⟩
  have hs := ((W'.endAt (.inr i)).mem_source_map (t, y)).2 ((one_mul t).symm ▸ ht)
  have hj := p.apply_inr_mem i (t, y) ht
  have h1 := (p.isConnection_pull hA).1.isDiffAt ((W'.endAt (.inr i)).map (t, y))
  have h2 := curvature_comp (F' := (N₀ i).bundle.cylinder) (W'.endAt (.inr i)).isIdentification hs
    h1 a.succ b.succ
  have h3 := curvature_cylinder_succ (F := (N₀ i).bundle)
    (((W'.endAt (.inr i)).isIdentification.forms.isDiffAt_comp_iff hs).2 h1) a b
  refine (congrArg norm (h3.symm.trans h2)).trans_le ?_
  set z := (W'.endAt (.inr i)).map (t, y)
  have hf : p.factor z = r * Real.exp (-t) := hr (t, y) ht
  have h4 (k l : Fin 4) : ‖F.curvature A k l (j z)‖ ≤ D :=
    ((PiLp.norm_apply_le (WithLp.toLp 2 fun l => F.curvature A k l (j z)) l).trans
      (PiLp.norm_apply_le (WithLp.toLp 2 fun k => WithLp.toLp 2 fun l => F.curvature A k l (j z))
        k)).trans ((le_abs_self _).trans (hD _ hj))
  rw [p.curvature_pull hA, LinearIsometryEquiv.norm_map]
  refine (norm_sum_le_of_le _ fun k _ => norm_sum_le_of_le _ (n := fun _ => p.factor z ^ 2 * D)
    fun l _ => ?_).trans_eq ?_
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (mul_le_mul (p.abs_matrix_le z _ _) (p.abs_matrix_le z _ _) (abs_nonneg _)
      (p.factor_pos z).le) (h4 k l) (norm_nonneg _) (mul_self_nonneg _)
  · rw [hf]
    simp
    ring

/-- **Some connection is constant and flat near the points.** -/
theorem exists_flat : ∃ (A : M → FormSpace) (R : ℝ), F.IsConnection A ∧ 0 ≤ R ∧
    ∀ i, ∃ β, (N₀ i).bundle.IsConnection β ∧ (∀ a b y, (N₀ i).bundle.curvature β a b y = 0) ∧
      ∀ t > R, sliceForm (W'.endAt (.inr i)).map t (p.pull A) = β := by
  obtain ⟨A, R, hA, h⟩ := p.exists_static
  refine ⟨A, max R 0, hA, le_max_right _ _, fun i => ?_⟩
  obtain ⟨β, hβ⟩ := h i
  have h1 : ∀ t > max R 0, sliceForm (W'.endAt (.inr i)).map t (p.pull A) = β := fun t ht =>
    funext fun y => PiLp.ext fun m => congrArg (fun a : FormSpace => a m.succ)
      (hβ (t, y) _ ((le_max_left _ _).trans_lt ht) rfl)
  obtain ⟨C, hC⟩ := p.exists_norm_curvature_slice_le hA i
  refine ⟨β, ?_, fun a b y => ?_, h1⟩
  · have h2 := lt_add_one (max R 0)
    exact h1 _ h2 ▸ p.isConnection_slice_pull hA i ((le_max_right _ _).trans_lt h2)
  · have h2 : Tendsto (fun t => C * Real.exp (-t) ^ 2) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.pow 2).const_mul C
    refine norm_le_zero_iff.1 (ge_of_tendsto h2 ?_)
    filter_upwards [eventually_gt_atTop (max R 0)] with t ht
    exact h1 t ht ▸ hC t ((le_max_right _ _).trans_lt ht) a b y

omit [J.Boundaryless] in
/-- All connections are near each other near the points. -/
theorem exists_norm_slice_sub_le {B : M → FormSpace} (hA : F.IsConnection A)
    (hB : F.IsConnection B) (i : ι) : ∃ C, ∀ t > 0, ∀ y,
      ‖sliceForm (W'.endAt (.inr i)).map t (p.pull A) y -
        sliceForm (W'.endAt (.inr i)).map t (p.pull B) y‖ ≤ C * Real.exp (-t) := by
  obtain ⟨r, hr⟩ := p.exists_factor_eq i
  obtain ⟨D, hD⟩ := p.isCompact.exists_bound_of_continuousOn
    (hA.1.sub hB.1).continuous_norm.continuousOn
  refine ⟨r * D, fun t ht y => ?_⟩
  have hj := p.apply_inr_mem i (t, y) ht
  set z := (W'.endAt (.inr i)).map (t, y)
  have hf : p.factor z = r * Real.exp (-t) := hr (t, y) ht
  have h1 : ‖p.pull A z - p.pull B z‖ = p.factor z * ‖A (j z) - B (j z)‖ := by
    rw [← p.norm_formMap z (p.turn z).symm, map_sub]
    exact congrArg norm (add_sub_add_right_eq_sub _ _ _)
  refine (congrArg norm (map_sub (tailForm 3 ℍ[ℝ]) (p.pull A z) (p.pull B z)).symm).trans_le
    ((norm_tailForm_le _).trans ?_)
  rw [h1, mul_right_comm, ← hf]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hD _ hj)) (p.factor_pos z).le

/-- **Near the points the slices of a connection have a gap.** -/
theorem exists_hasGap [Finite ι] (h0 : ∀ i A y, (N₀ i).term.toFun A y = 0)
    (hN : ∀ i, (N₀ i).term.IsRegular) (hA : F.IsConnection A) :
    ∃ C : ℝ≥0, ∀ᶠ t in atTop, ∀ i, (N₀ i).bundle.HasGap (fun y => WithLp.toLp 2 fun m : Fin 3 =>
      p.pull A ((W'.endAt (.inr i)).map (t, y)) m.succ) C := by
  obtain ⟨B, R, hB, hR, h⟩ := p.exists_flat
  have h1 (i : ι) : ∃ c : ℝ≥0, ∀ᶠ t in atTop,
      (N₀ i).bundle.HasGap (sliceForm (W'.endAt (.inr i)).map t (p.pull A)) c := by
    obtain ⟨β, hβ, hflat, hs⟩ := h i
    obtain ⟨c, hc⟩ := (hN i).exists_hasGap ⟨hβ, fun a y => by rw [hflat, h0, zero_add]; rfl⟩
    obtain ⟨C, hC⟩ := p.exists_norm_slice_sub_le hA hB i
    have h2 : Tendsto (fun t => C * Real.exp (-t)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
    refine ⟨2 * c, ?_⟩
    filter_upwards [h2.eventually_le_const (u := (((4 * (c + 1))⁻¹ : ℝ≥0) : ℝ)) (by positivity),
      eventually_gt_atTop R] with t ht hRt
    refine hc.of_norm_sub_le (δ := (4 * (c + 1))⁻¹) (fun K hK => hβ.1.memLp_restrict _ hK)
      (p.isConnection_slice_pull hA i (hR.trans_lt hRt)).1.stronglyMeasurable.aestronglyMeasurable
      (fun y => hs t hRt ▸ (hC t (hR.trans_lt hRt) y).trans ht) ?_
    rw [← mul_assoc, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (mul_le_mul_right le_self_add _) zero_le
  choose c hc using h1
  obtain ⟨C, hC⟩ := Finite.exists_le c
  exact ⟨C, (eventually_all.2 hc).mono fun t ht i => (ht i).mono (hC i)⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture

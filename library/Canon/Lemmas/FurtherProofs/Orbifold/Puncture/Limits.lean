/-
Limits of connections over punctured four-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.DecayingLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.EndCut
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.LimitClass
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Solutions

/-!
# Limits over punctured four-orbifolds

On the ends of a four-orbifold which stand for the points where it is a cone all smooth connections
tend to the same flat connections.  On the other ends the limits are the same with these points and
without them.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.exists_pull_mem_withLimits`: classes.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.exists_pull_mem_near`: connections.
-/

open scoped Quaternion Topology
open Filter MeasureTheory
open FurtherProofs.InstantonKnot (formMap)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M M' : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [TopologicalSpace M'] [OrbifoldSpace I M']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ ι : Type*} {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J}
  {ε : κ → ℝ} {T : MetricFrame I M 4} {T' : MetricFrame I M' 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M} (p : Puncture W' W j q K)

/-- Two smooth connections approach one another on the new ends. -/
private theorem exists_norm_pull_sub_le {A B : M → FormSpace} (hA : F.IsConnection A)
    (hB : F.IsConnection B) (i : ι) : ∃ D : ℝ, ∀ (z : ℝ × (N₀ i).Slice) y, 0 < z.1 →
      (W'.endAt (.inr i)).map z = y → ‖p.pull A y - p.pull B y‖ ≤ D * Real.exp (-z.1) := by
  obtain ⟨r, hr⟩ := p.exists_factor_eq i
  obtain ⟨C, hC⟩ := p.isCompact.exists_bound_of_continuousOn
    (hA.1.sub hB.1).continuous_norm.continuousOn
  refine ⟨r * C, fun z y hz hy => ?_⟩
  have h1 : j y ∈ K := hy ▸ p.apply_inr_mem i z hz
  have h2 : p.factor y = r * Real.exp (-z.1) := hy ▸ hr z hz
  have h3 : ‖A (j y) - B (j y)‖ ≤ C := (norm_norm _).symm.trans_le (hC _ h1)
  rw [pull, pull, add_sub_add_right_eq_sub, ← map_sub, p.norm_formMap, mul_right_comm, ← h2]
  exact mul_le_mul_of_nonneg_left h3 (p.factor_pos y).le

omit [I.Boundaryless] in
/-- The entries of the matrices between the frames. -/
private theorem abs_matrix_le (y : M') (k l : Fin 4) : |p.matrix y k l| ≤ p.factor y := by
  have h1 := congrFun (congrFun (p.matrix_mul_transpose y) k) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, ← sq] at h1
  exact abs_le_of_sq_le_sq (h1 ▸ Finset.single_le_sum (f := fun l => p.matrix y k l ^ 2)
    (fun l _ => sq_nonneg _) (Finset.mem_univ l)) (p.factor_pos y).le

/-- The curvature of a smooth connection decays on the new ends. -/
theorem exists_norm_curvature_le {A : M → FormSpace} (hA : F.IsConnection A) (i : ι) :
    ∃ D : ℝ, ∀ (z : ℝ × (N₀ i).Slice) y, 0 < z.1 → (W'.endAt (.inr i)).map z = y → ∀ k l,
      ‖F'.curvature (p.pull A) k l y‖ ≤ D * Real.exp (-z.1) ^ 2 := by
  obtain ⟨r, hr⟩ := p.exists_factor_eq i
  obtain ⟨C, hC⟩ := p.isCompact.exists_bound_of_continuousOn
    hA.isSmooth_curvature.continuous_norm.continuousOn
  refine ⟨16 * r ^ 2 * C, fun z y hz hy k l => ?_⟩
  have h1 : j y ∈ K := hy ▸ p.apply_inr_mem i z hz
  have h2 : p.factor y = r * Real.exp (-z.1) := hy ▸ hr z hz
  have h3 (a b : Fin 4) : ‖F.curvature A a b (j y)‖ ≤ C :=
    (PiLp.norm_apply_le (WithLp.toLp 2 fun b => F.curvature A a b (j y)) b).trans
      ((PiLp.norm_apply_le (WithLp.toLp 2 fun a => WithLp.toLp 2 fun b =>
        F.curvature A a b (j y)) a).trans ((norm_norm _).symm.trans_le (hC _ h1)))
  rw [p.curvature_pull hA, LinearIsometryEquiv.norm_map]
  have h4 (a b : Fin 4) : ‖(p.matrix y k a * p.matrix y l b) • F.curvature A a b (j y)‖ ≤
      p.factor y ^ 2 * C := by
    have hc := (p.factor_pos y).le
    rw [norm_smul, Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (mul_le_mul (p.abs_matrix_le y k a) (p.abs_matrix_le y l b) (abs_nonneg _) hc)
      (h3 a b) (norm_nonneg _) (mul_nonneg hc hc)
  refine (norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun b _ => h4 a b).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, h2]
  ring

variable [J.Boundaryless]

/-- **Flat connections on the new ends.** -/
theorem isCritical {A : M → FormSpace} (hA : F.IsConnection A) {R : ℝ} {i : ι}
    (h0 : ∀ A y, (N₀ i).term.toFun A y = 0) {β : (N₀ i).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hβ : ∀ (z : ℝ × (N₀ i).Slice) y, R < z.1 → (W'.endAt (.inr i)).map z = y →
      p.pull A y = liftForm (β z.2)) : (N₀ i).term.IsCritical β := by
  have hA' := p.isConnection_pull hA
  have h1 {t : ℝ} (ht : max R 0 < t) : (W'.toEnd (.inr i)).slice (p.pull A) t = β :=
    funext fun y => PiLp.ext fun l =>
      congrArg (fun v : FormSpace => v l.succ) (hβ (t, y) _ ((le_max_left _ _).trans_lt ht) rfl)
  have h2 {t : ℝ} (ht : max R 0 < t) : 0 < (W'.toEnd (.inr i)).toEnd.sign * t := by
    show 0 < 1 * t
    linarith [le_max_right R 0]
  have h3 : (N₀ i).bundle.IsConnection β := h1 (lt_add_one _) ▸
    (W'.toEnd (.inr i)).isConnection_slice hA' (h2 (lt_add_one _))
  obtain ⟨D, hD⟩ := p.exists_norm_curvature_le hA i
  refine ⟨h3, fun k y => ?_⟩
  have key {t : ℝ} (ht : max R 0 < t) :
      ‖(N₀ i).bundle.curvature β (k + 1) (k + 2) y‖ ≤ D * Real.exp (-t) ^ 2 := by
    have h4 : (fun z : ℝ × (N₀ i).Slice => liftForm (β z.2)) =ᶠ[𝓝 (t, y)]
        p.pull A ∘ (W'.endAt (.inr i)).map := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (x := (t, y)) ht]
        with z hz using (hβ z _ ((le_max_left _ _).trans_lt hz) rfl).symm
    have h5 := End.curvature_map (e := W'.toEnd (.inr i)) (p := (t, y)) hA' (h2 ht) h4
      (k + 1).succ (k + 2).succ
    have h6 := curvature_cylinder_succ (h3.path.isConnection_pathForm.1.isDiffAt (t, y))
      (k + 1) (k + 2)
    exact (congrArg norm (h5.trans h6)).symm.trans_le
      (hD (t, y) _ ((le_max_right _ _).trans_lt ht) rfl _ _)
  have h4 : Tendsto (fun t => D * Real.exp (-t) ^ 2) atTop (𝓝 0) := by
    simpa using (((Real.tendsto_exp_neg_atTop_nhds_zero).pow 2).const_mul D)
  rw [h0, PiLp.zero_apply, add_zero]
  exact norm_le_zero_iff.1 (ge_of_tendsto h4 ((eventually_gt_atTop _).mono fun t ht => key ht))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M'] [BorelSpace M'] [Finite κ]
  [Finite ι]

/-- **The limits on the new ends** are the same for all smooth connections. -/
private theorem hasLimitClass {A B : M → FormSpace} (hA : F.IsConnection A)
    (hB : F.IsConnection B) {R : ℝ} {i : ι} {β : {b // (N₀ i).term.IsCritical b}}
    (hβ : ∀ (z : ℝ × (N₀ i).Slice) y, R < z.1 → (W'.endAt (.inr i)).map z = y →
      p.pull B y = liftForm (β.1 z.2)) :
    (N₀ i).HasLimitClass 1 (p.pull A ∘ (W'.endAt (.inr i)).map) ⟦β⟧ := by
  obtain ⟨D, hD⟩ := p.exists_norm_pull_sub_le hA hB i
  have hI := (W'.endAt (.inr i)).isIdentification.toIsIdentification
  have hs := (p.isConnection_pull hA).1.sub (p.isConnection_pull hB).1
  have h0 {z : ℝ × (N₀ i).Slice} (hz : max R 0 < 1 * z.1) : R < z.1 ∧ 0 < z.1 :=
    max_lt_iff.1 (hz.trans_eq (one_mul _))
  have h1 {z : ℝ × (N₀ i).Slice} (hz : max R 0 < 1 * z.1) :
      p.pull A ((W'.endAt (.inr i)).map z) - p.pull B ((W'.endAt (.inr i)).map z) =
        (p.pull A ∘ (W'.endAt (.inr i)).map) z - liftForm (β.1 z.2) :=
    congrArg (_ - ·) (hβ z _ (h0 hz).1 rfl)
  have h2 : MemLp (fun y => p.pull A y - p.pull B y) 2
      (T'.volume.restrict (W'.endAt (.inr i)).map.target) := by
    have hc : Continuous fun y => Real.exp (-1 * W'.time y) :=
      Real.continuous_exp.comp (continuous_const.mul W'.isEndSystem.contMDiff.continuous)
    have h3 := (memLp_two_iff_integrable_sq (μ := T'.volume) hc.aestronglyMeasurable).2
      ((W'.isEndSystem.integrable_exp two_pos).congr (.of_forall fun y => by
        simp only [sq, ← Real.exp_add]
        ring_nf))
    refine ((h3.restrict _).const_mul |D|).mono' hs.stronglyMeasurable.aestronglyMeasurable
      ((ae_restrict_mem (W'.endAt (.inr i)).map.open_target.measurableSet).mono fun y hy => ?_)
    have h4 := (W'.endAt (.inr i)).map.map_target hy
    have h5 : W'.time ((W'.endAt (.inr i)).map ((W'.endAt (.inr i)).map.symm y)) =
        1 * ((W'.endAt (.inr i)).map.symm y).1 := W'.isEndSystem.apply_map (.inr i) _ h4
    have h6 : 0 < 1 * ((W'.endAt (.inr i)).map.symm y).1 :=
      ((W'.endAt (.inr i)).mem_source_map _).1 h4
    rw [(W'.endAt (.inr i)).map.right_inv hy, one_mul] at h5
    rw [one_mul] at h6
    rw [h5, neg_one_mul]
    exact (hD _ y h6 ((W'.endAt (.inr i)).map.right_inv hy)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le)
  rw [← hI.map_restrict] at h2
  refine ⟨β, 1, max R 0, |D|, rfl, le_max_right _ _, fun z hz =>
    ⟨⟨isSmooth_one.isSmoothAt z, norm_one⟩, ?_⟩, ?_⟩
  · rw [gaugeTransform_one]
    exact (congrArg norm (h1 hz)).symm.trans_le ((hD z _ (h0 hz).2 rfl).trans
      ((mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (abs_nonneg D) (Real.exp_le_one_iff.2 (by linarith [(h0 hz).2])))))
  · rw [gaugeTransform_one]
    refine ((h2.comp_of_map hI.aemeasurable).mono_measure (Measure.restrict_mono (fun z hz => ?_)
      le_rfl)).ae_eq ?_
    · exact ((W'.endAt (.inr i)).mem_source_map z).2 ((le_max_right _ _).trans_lt hz)
    · filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const
        (measurable_const.mul measurable_fst))] with z hz using h1 hz

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [T2Space M']

/-- **The limits over a punctured four-orbifold.** -/
theorem exists_pull_mem_withLimits (h0 : ∀ i A y, (N₀ i).term.toFun A y = 0) :
    ∃ r : ∀ i, (N₀ i).CriticalClass, ∀ s A, F.IsConnection A →
      (A ∈ W.withLimits s ↔ p.pull A ∈ W'.withLimits (Sum.rec s r)) := by
  obtain ⟨B, R, hB, hβ⟩ := p.exists_static
  choose β hβ using hβ
  refine ⟨fun i => ⟦⟨β i, p.isCritical hB (h0 i) (hβ i)⟩⟧, fun s A hA => ?_⟩
  rw [W.mem_withLimits_iff_forall hA, W'.mem_withLimits_iff_forall (p.isConnection_pull hA)]
  have h1 (k : κ) (z : ℝ × (N k).Slice) := p.pull_map_inl (A := A) (k := k) (z := z)
  refine ⟨fun h => Sum.rec (fun k => (h k).congr fun z hz => (h1 k z hz).symm)
    fun i => p.hasLimitClass hA hB (hβ i), fun h k => (h (.inl k)).congr (h1 k)⟩

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [T2Space M'] in
/-- **Connections which tend exponentially to their limits** do so without the points. -/
theorem exists_pull_mem_near (h0 : ∀ i A y, (N₀ i).term.toFun A y = 0) :
    ∃ r : ∀ i, {b // (N₀ i).term.IsCritical b}, ∀ (s : ∀ k, {b // (N k).term.IsCritical b})
      (A : M → FormSpace) (δ C R : ℝ), F.IsConnection A → 0 < δ →
        (∀ k (z : ℝ × (N k).Slice), R < ε k * z.1 →
          ‖A ((W.endAt k).map z) - liftForm ((s k).1 z.2)‖ ≤ C * Real.exp (-δ * (ε k * z.1))) →
            p.pull A ∈ W'.near (Sum.rec s r) := by
  obtain ⟨B, R₀, hB, hβ⟩ := p.exists_static
  choose β hβ using hβ
  refine ⟨fun i => ⟨β i, p.isCritical hB (h0 i) (hβ i)⟩, fun s A δ C R hA hδ h => ?_⟩
  choose D hD using fun i => p.exists_norm_pull_sub_le hA hB i
  obtain ⟨D₀, hD₀⟩ := (Set.finite_range D).bddAbove
  have key {a x t : ℝ} (ha : a ≤ |C| + |D₀|) (hx : min δ 1 ≤ x) (ht : 0 ≤ t) :
      a * Real.exp (-x * t) ≤ (|C| + |D₀|) * Real.exp (-min δ 1 * t) :=
    mul_le_mul ha (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by positivity)
  refine (W'.mem_near_of_exp (p.isConnection_pull hA) dense_univ (C := |C| + |D₀|)
    (R := max (max R R₀) 0) (lt_min hδ one_pos) ?_).2
  rintro (k | i) z hz -
  · obtain ⟨h1, h2⟩ := max_lt_iff.1 (hz : _ < ε k * z.1)
    exact (congrArg (‖· - _‖) (p.pull_map_inl h2)).trans_le ((h k z (max_lt_iff.1 h1).1).trans
      (key ((le_abs_self C).trans (le_add_of_nonneg_right (abs_nonneg _))) (min_le_left δ 1) h2.le))
  · obtain ⟨h1, h2⟩ := max_lt_iff.1 (hz : _ < 1 * z.1)
    have h3 := hD i z _ (h2.trans_eq (one_mul _)) rfl
    rw [show p.pull B ((W'.endAt (.inr i)).map z) = liftForm (β i z.2) from
      hβ i z _ ((max_lt_iff.1 h1).2.trans_eq (one_mul _)) rfl,
      show -z.1 = -1 * (1 * z.1) by ring] at h3
    exact h3.trans (key ((hD₀ ⟨i, rfl⟩).trans ((le_abs_self D₀).trans
      (le_add_of_nonneg_left (abs_nonneg C)))) (min_le_right δ 1) h2.le)

end FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture

/-
Complex structures of the sections over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EvolutionFredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexFields

/-!
# Complex structures over a cylinder

A field of complex structures on the fibres of a bundle over a closed manifold acts on the sections
over the cylinder.  Evolution operators are complex linear if the operators over the slices are so.

## Main definitions

* `FurtherProofs.InstantonKnot.IsComplexField.jetsI`: the structure on sections of class `L²_1`.
* `FurtherProofs.InstantonKnot.IsComplexField.lpI`: the structure on square integrable sections.

## Main result

* `FurtherProofs.InstantonKnot.IsComplexField.evolution_jetsI`: evolution operators.
-/

open scoped Manifold ContDiff RealInnerProductSpace NNReal ENNReal BoundedContinuousFunction
open Set Manifold MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {Y : N → V →L[ℝ] V} {u : ℝ × N → V}
  {β : Fin n → V →L[ℝ] V}

namespace IsComplexField

variable (hY : IsComplexField F β Y)

include hY in
private theorem isSmooth_cylinder (hu : F.cylinder.IsSmooth u) :
    F.cylinder.IsSmooth fun p => Y p.2 (u p) := fun k => by
  let b := stdOrthonormalBasis ℝ V
  have h1 (l) := (MetricBundle.contMDiffOn_turn_comp (Y := fun x => (Y x).toLinearMap)
    (fun _ hu => hY.isSmooth hu) k (b l)).comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ)).contMDiffOn (s := T.cylinder.source k)
        fun p hp => hp
  have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ (fun p : ℝ × N =>
      ∑ l, ⟪b l, F.cylinder.read k u p⟫ • F.turn k p.2 (Y p.2 ((F.turn k p.2).symm (b l))))
      (T.cylinder.source k) := contMDiffOn_finsetSum fun l _ =>
    ((innerSL ℝ (b l)).contMDiff.comp_contMDiffOn (hu k)).smul (h1 l)
  refine h2.congr fun p _ => ?_
  have h3 : u p = (F.turn k p.2).symm (F.cylinder.read k u p) :=
    ((F.turn k p.2).symm_apply_apply (u p)).symm
  show F.turn k p.2 (Y p.2 (u p)) = _
  conv_lhs => rw [h3, ← b.sum_repr (F.cylinder.read k u p)]
  simp only [map_sum, map_smul, b.repr_apply_apply]

include hY in
private theorem cylinder_deriv_zero (hu : F.cylinder.IsSmooth u) (p : ℝ × N) :
    F.cylinder.deriv 0 (fun p => Y p.2 (u p)) p = Y p.2 (F.cylinder.deriv 0 u p) :=
  (MetricBundle.cylinder_deriv_zero ((hY.isSmooth_cylinder hu).isDiffAt p)).trans
    ((Y p.2).hasFDerivAt.comp_hasDerivAt p.1
      (MetricBundle.hasDerivAt_cylinder (hu.isDiffAt p))).deriv

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]

include hY in
private theorem exists_isJetField :
    ∃ C, MetricBundle.IsJetField F.cylinder F.cylinder (fun p => Y p.2) C := by
  obtain ⟨R, -, hR, hd⟩ := MetricBundle.exists_deriv_field (T' := T) (F := F) (F' := F) (Y := Y)
    (S := fun _ => 1) (fun i x => by simp [Matrix.one_apply]) (fun _ _ => stronglyMeasurable_const)
    (fun _ _ => ⟨1, fun _ _ i l => by rw [Matrix.one_apply]; split_ifs <;> simp⟩)
    fun _ hu => hY.isSmooth hu
  obtain ⟨B, hB⟩ := hR univ isCompact_univ
  have hD {u : ℝ × N → V} (hu : F.cylinder.IsSmooth u) (p : ℝ × N) (i : Fin (n + 1)) :
      ‖F.cylinder.deriv i (fun p => Y p.2 (u p)) p‖ ≤
        ‖F.cylinder.gradient u p‖ + |B| * ‖u p‖ := by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [hY.cylinder_deriv_zero hu, hY.norm_apply]
      exact (PiLp.norm_apply_le (F.cylinder.gradient u p) 0).trans
        (le_add_of_nonneg_right (by positivity))
    · have h2 := (hd p.2 (fun y => u (p.1, y)) ((hu.slice p.1).isDiffAt p.2)).2 i
      rw [MetricBundle.cylinder_deriv_succ ((hY.isSmooth_cylinder hu).isDiffAt p), h2]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
          Finset.mem_univ, if_true]
        rw [← MetricBundle.cylinder_deriv_succ (hu.isDiffAt p), hY.norm_apply]
        exact PiLp.norm_apply_le (F.cylinder.gradient u p) i.succ
      · exact (R i p.2).le_of_opNorm_le ((hB _ (mem_univ _) i).trans (le_abs_self B)) _
  set C := √((n + 1 : ℕ) : ℝ) * (1 + |B|)
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.2 (by simp)) (by simp)
  have hC' : 1 ≤ C.toNNReal := Real.one_le_toNNReal.2 hC
  have hC0 : (C.toNNReal : ℝ) = C := Real.coe_toNNReal _ (one_pos.le.trans hC)
  refine ⟨C.toNNReal, ?_, hC', fun hu => hY.isSmooth_cylinder hu, fun p => ?_, fun {u} p hu => ?_⟩
  · refine Measure.le_iff.2 fun s _ => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left zero_le (by exact_mod_cast hC')
  · exact ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _) fun q =>
      (hY.norm_apply _ q).le.trans (le_mul_of_one_le_left (norm_nonneg _) (hC.trans_eq hC0.symm))
  · rw [hC0, mul_assoc]
    refine MetricBundle.norm_le_of_forall (by positivity) fun i => (hD hu p i).trans ?_
    nlinarith [norm_nonneg (u p), norm_nonneg (F.cylinder.gradient u p), abs_nonneg B,
      mul_nonneg (abs_nonneg B) (norm_nonneg (F.cylinder.gradient u p))]

variable [I.Boundaryless]
  {b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

/-- The complex structure of the sections of class `L²_1` over the cylinder. -/
def jetsI : F.cylinder.jets →L[ℝ] F.cylinder.jets :=
  hY.exists_isJetField.choose_spec.exists_jetMap.choose

theorem isJet_jetsI {K : F.cylinder.jets} (hu : F.cylinder.IsJet K.1 u) :
    F.cylinder.IsJet (hY.jetsI K).1 fun p => Y p.2 (u p) :=
  hY.exists_isJetField.choose_spec.exists_jetMap.choose_spec.2.1 K u hu

theorem coeFn_jetValue_jetsI (K : F.cylinder.jets) : F.cylinder.jetValue (hY.jetsI K)
    =ᵐ[T.cylinder.volume] fun p => Y p.2 (F.cylinder.jetValue K p) :=
  hY.exists_isJetField.choose_spec.exists_jetMap.choose_spec.2.2 K

/-- The complex structure of the square integrable sections over the cylinder. -/
def lpI : Lp V 2 T.cylinder.volume →L[ℝ] Lp V 2 T.cylinder.volume :=
  F.sliceTerm (.const ℝ hY.term)

theorem jetValue_jetsI (K : F.cylinder.jets) :
    F.cylinder.jetValue (hY.jetsI K) = hY.lpI (F.cylinder.jetValue K) := by
  refine MetricBundle.jets_induction (F := F.cylinder)
    (P := fun K => F.cylinder.jetValue (hY.jetsI K) = hY.lpI (F.cylinder.jetValue K))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun K u _ hu => ?_) K
  refine F.sliceEquiv.injective (Lp.ext ?_)
  have h1 := (hY.isJet_jetsI hu).isSmooth.coeFn_sliceEquiv (hY.isJet_jetsI hu).fst_ae_eq
  filter_upwards [h1, F.coeFn_sliceEquiv_sliceTerm (.const ℝ hY.term) (F.cylinder.jetValue K),
    hu.isSmooth.coeFn_sliceEquiv hu.fst_ae_eq] with t h2 h3 h4
  exact h2.trans (((hY.term_coe _).symm.trans (congrArg hY.term h4.symm)).trans h3.symm)

omit [MeasurableSpace N] [BorelSpace N] in
private theorem coe_add_apply {h : IsParallelSymbol F F β}
    {B : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hB : hY.IsLinearTerm h B) {v w v' w' : SmoothSection F} (hv : v' = hY.sections v)
    (hw : w' = hY.sections w) :
    ((w' + h.operator v' : SmoothSection F) : Completion (SmoothSection F)) + B v' =
      hY.term (((w + h.operator v : SmoothSection F) : Completion (SmoothSection F)) + B v) := by
  subst hv hw
  rw [Completion.coe_add, Completion.coe_add, add_assoc, add_assoc, map_add, hY.term_coe,
    add_comm (h.operator _ : Completion (SmoothSection F)), hB v, add_comm (B v)]

/-- **Evolution operators** are complex linear if those over the slices are so. -/
theorem evolution_jetsI (h : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hb : ∀ t, hY.IsLinearTerm h (b t)) (K : F.cylinder.jets) :
    F.evolution β b (hY.jetsI K) = hY.lpI (F.evolution β b K) := by
  refine MetricBundle.jets_induction (F := F.cylinder)
    (P := fun K => F.evolution β b (hY.jetsI K) = hY.lpI (F.evolution β b K))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun K u _ hu => ?_) K
  refine F.sliceEquiv.injective (Lp.ext ?_)
  have h4 := h.coeFn_sliceEquiv_evolution (B := b) hs hcl (hY.isJet_jetsI hu)
  have h5 := h.coeFn_sliceEquiv_evolution (B := b) hs hcl hu
  filter_upwards [h4, F.coeFn_sliceEquiv_sliceTerm (.const ℝ hY.term) (F.evolution β b K), h5]
    with t h1 h2 h3
  refine h1.trans (Eq.trans ?_ (h2.trans (congrArg hY.term h3)).symm)
  exact hY.coe_add_apply (hb t) (DFunLike.ext _ _ fun _ => rfl) (DFunLike.ext _ _ fun x =>
    hY.cylinder_deriv_zero hu.isSmooth (t, x))

end IsComplexField

end FurtherProofs.InstantonKnot

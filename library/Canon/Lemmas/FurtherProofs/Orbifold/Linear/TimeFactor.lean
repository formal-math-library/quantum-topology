/-
Products of sections over a cylinder with continuous functions of the time.
-/
import Canon.Lemmas.MeasureTheory.FieldMulL
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.TimeOperator

/-!
# Products with functions of the time

Square integrable sections over the cylinder of a closed orbifold are square integrable functions of
the time.  So the product with a bounded continuous function of the time is a slice term.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.coeFn_sliceTerm_smul`
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace ENNReal
open Set MeasureTheory UniformSpace

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {c : ℝ →ᵇ ℝ}

omit [I.Boundaryless] [T2Space N] [CompactSpace N] in
/-- The product with a function of the time. -/
private theorem memLp_top_smul (T : MetricFrame I N n) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] (c : ℝ →ᵇ ℝ) :
    MemLp (fun p : ℝ × N => c p.1 • ContinuousLinearMap.id ℝ V) ∞ T.cylinder.volume :=
  memLp_top_of_bound ((c.continuous.comp continuous_fst).aestronglyMeasurable.smul_const _) ‖c‖
    (ae_of_all _ fun p => by
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
        (c.norm_coe_le_norm p.1))

/-- **The product with a function of the time** is a slice term. -/
theorem coeFn_sliceTerm_smul (hb : ∀ t x, b t x = c t • x) (f : Lp V 2 T.cylinder.volume) :
    F.sliceTerm b f =ᵐ[T.cylinder.volume] fun p => c p.1 • f p := by
  set M := fieldMulL T.cylinder.volume _ (memLp_top_smul T V c)
  suffices h : F.sliceTerm b f = M f by
    rw [h]
    exact coeFn_fieldMulL _ f
  have hd := (denseRange_jetValue F.cylinder).comp denseRange_smoothJet
    F.cylinder.jetValue.continuous
  refine hd.induction_on f (isClosed_eq (F.sliceTerm b).continuous M.continuous) fun u => ?_
  refine hd.eq_of_inner_left (𝕜 := ℝ) fun w => ?_
  have hu := isJet_smoothJet u
  have hw := isJet_smoothJet w
  set f := F.cylinder.jetValue (F.cylinder.smoothJet u)
  set g := F.cylinder.jetValue (F.cylinder.smoothJet w)
  have hfg : (fun p => ⟪M f p, g p⟫) =ᵐ[T.cylinder.volume] fun p => c p.1 * ⟪u.1 p, w.1 p⟫ := by
    filter_upwards [coeFn_fieldMulL (memLp_top_smul T V c) f, hu.fst_ae_eq, hw.fst_ae_eq]
      with p h1 h2 h3
    refine (congrArg₂ (⟪·, ·⟫) (h1.trans (congrArg (c p.1 • ·) h2)) h3).trans ?_
    exact real_inner_smul_left _ _ _
  have hi := (L2.integrable_inner (𝕜 := ℝ) (M f) g).congr hfg
  have h0 : ∫ p, c p.1 * ⟪u.1 p, w.1 p⟫ ∂T.cylinder.volume =
      ∫ t, c t * ∫ x, ⟪u.1 (t, x), w.1 (t, x)⟫ ∂T.volume := by
    rw [T.volume_cylinder] at hi ⊢
    rw [integral_prod _ hi]
    exact integral_congr_ae (ae_of_all _ fun t =>
      integral_const_mul (c t) fun x => ⟪u.1 (t, x), w.1 (t, x)⟫)
  refine (F.sliceEquiv.inner_map_map _ _).symm.trans (Eq.trans ?_
    (((L2.inner_def (𝕜 := ℝ) (M f) g).trans (integral_congr_ae hfg)).trans h0).symm)
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sliceEquiv_sliceTerm b f, hu.isSmooth.coeFn_sliceEquiv hu.fst_ae_eq,
    hw.isSmooth.coeFn_sliceEquiv hw.fst_ae_eq] with t h1 h2 h3
  refine (congrArg₂ (⟪·, ·⟫) (h1.trans ((hb _ _).trans (congrArg (c t • ·) h2))) h3).trans ?_
  rw [real_inner_smul_left, Completion.inner_coe, SmoothSection.inner_def]
  rfl

end FurtherProofs.Orbifold.MetricBundle

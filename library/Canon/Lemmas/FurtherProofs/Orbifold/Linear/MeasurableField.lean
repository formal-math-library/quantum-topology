/-
Multiplication with measurable fields of endomorphisms over a closed manifold.
-/
import Canon.Lemmas.MeasureTheory.FieldMulL
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.OrderZero
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.TimeOperator

/-!
# Measurable fields of endomorphisms

A bounded measurable field of endomorphisms of a bundle over a closed slice acts on the square
integrable sections.  Over the cylinder the field does not depend on the time, and it acts pointwise
there, too.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.exists_fieldTerm`.
-/

open scoped NNReal RealInnerProductSpace BoundedContinuousFunction
open MeasureTheory UniformSpace Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [OrbifoldSpace I X]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {T : MetricFrame I X n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The square integrable sections are the completion of the smooth ones. -/
private theorem SmoothSection.exists_completion_eq_toLp (F : MetricBundle T V) :
    ∃ e : Completion (SmoothSection F) ≃ₗᵢ[ℝ] Lp V 2 T.volume,
      ∀ φ : SmoothSection F, e φ = SmoothSection.toLp F φ :=
  ⟨(LinearEquiv.refl ℝ (SmoothSection F)).extendOfIsometry Completion.toComplₗᵢ.toLinearMap
    (SmoothSection.toLp F).toLinearMap Completion.denseRange_coe SmoothSection.denseRange_toLp
      fun φ => ((SmoothSection.toLp F).norm_map φ).trans (Completion.norm_coe φ).symm,
    fun φ => LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ φ⟩

/-- **Measurable fields of endomorphisms** act on the square integrable sections over a slice. -/
theorem MetricBundle.exists_fieldTerm (F : MetricBundle T V) {Y : X → V →L[ℝ] V}
    (hY : AEStronglyMeasurable Y T.volume) {C : ℝ≥0} (hC : ∀ᵐ x ∂T.volume, ‖Y x‖ ≤ C) :
    ∃ b : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F), ‖b‖ ≤ C ∧
      (∀ f : Lp V 2 T.cylinder.volume, F.sliceTerm (.const ℝ b) f =ᵐ[T.cylinder.volume]
        fun p => Y p.2 (f p)) ∧
      ((∀ᵐ x ∂T.volume, ∀ p q, ⟪Y x p, q⟫ = ⟪p, Y x q⟫) → ∀ u v, ⟪b u, v⟫ = ⟪u, b v⟫) := by
  have hY' : MemLp Y ⊤ T.volume := memLp_top_of_bound hY C hC
  obtain ⟨e, he⟩ := SmoothSection.exists_completion_eq_toLp F
  set K := fieldMulL T.volume Y hY'
  have hK (f : Lp V 2 T.volume) : K f =ᵐ[T.volume] fun x => Y x (f x) := coeFn_fieldMulL hY' f
  set b := e.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L K ∘L
    e.toContinuousLinearEquiv.toContinuousLinearMap
  have hb (u v : Completion (SmoothSection F)) :
      ⟪b u, v⟫ = ∫ x, ⟪Y x (e u x), e v x⟫ ∂T.volume := by
    have h1 : e (b u) = K (e u) := e.apply_symm_apply _
    rw [← e.inner_map_map, h1, L2.inner_def]
    exact integral_congr_ae ((hK (e u)).mono fun x hx => by simp only [hx])
  refine ⟨b, b.opNorm_le_bound C.2 fun u => ?_, fun f => ?_, fun hs u v => ?_⟩
  · refine (e.symm.norm_map _).trans_le ((Lp.norm_le_mul_norm_of_ae_le_mul ?_).trans_eq
      (congrArg ((C : ℝ) * ·) (e.norm_map u)))
    filter_upwards [hK (e u), hC] with x hx hx'
    exact hx ▸ (Y x).le_of_opNorm_le hx' _
  · have hm : T.cylinder.volume = Measure.prod volume T.volume := T.volume_cylinder
    have hZ : MemLp (fun p : ℝ × X => Y p.2) ⊤ T.cylinder.volume := by
      rw [hm]
      exact memLp_top_of_bound hY.comp_snd C (Measure.quasiMeasurePreserving_snd.ae hC)
    have hd := F.cylinder.denseRange_jetValue.comp F.cylinder.denseRange_smoothJet
      F.cylinder.jetValue.continuous
    suffices h : F.sliceTerm (.const ℝ b) = fieldMulL _ _ hZ from h ▸ coeFn_fieldMulL hZ f
    refine DFunLike.coe_injective (hd.equalizer (ContinuousLinearMap.continuous _)
      (ContinuousLinearMap.continuous _) (funext fun w => hd.eq_of_inner_left ℝ fun w' => ?_))
    have hw := MetricBundle.isJet_smoothJet w
    have hw' := MetricBundle.isJet_smoothJet w'
    have h1 : (fun p => ⟪fieldMulL _ _ hZ (F.cylinder.jetValue (F.cylinder.smoothJet w)) p,
        F.cylinder.jetValue (F.cylinder.smoothJet w') p⟫) =ᵐ[T.cylinder.volume]
          fun p => ⟪Y p.2 (w.1 p), w'.1 p⟫ := by
      filter_upwards [coeFn_fieldMulL hZ _, hw.fst_ae_eq, hw'.fst_ae_eq] with p h1 h2 h3
      rw [h1]
      exact congrArg₂ (fun q q' => ⟪Y p.2 q, q'⟫) h2 h3
    have h2 : ∫ p, ⟪Y p.2 (w.1 p), w'.1 p⟫ ∂T.cylinder.volume =
        ∫ t, ∫ x, ⟪Y x (w.1 (t, x)), w'.1 (t, x)⟫ ∂T.volume := by
      have h2 := (L2.integrable_inner (𝕜 := ℝ) _ _).congr h1
      rw [hm] at h2 ⊢
      exact integral_prod _ h2
    simp only [Function.comp_apply]
    rw [← F.sliceEquiv.inner_map_map, L2.inner_def, L2.inner_def, integral_congr_ae h1, h2]
    refine integral_congr_ae ?_
    filter_upwards [F.coeFn_sliceEquiv_sliceTerm (.const ℝ b) _,
      hw.isSmooth.coeFn_sliceEquiv (f := F.cylinder.jetValue _) hw.fst_ae_eq,
      hw'.isSmooth.coeFn_sliceEquiv (f := F.cylinder.jetValue _) hw'.fst_ae_eq] with t h3 h4 h5
    rw [h3, h4, h5, BoundedContinuousFunction.const_apply, hb]
    refine integral_congr_ae ?_
    filter_upwards [(hw.isSmooth.path t).coeFn_toLp, (hw'.isSmooth.path t).coeFn_toLp] with x h6 h7
    rw [he, he, h6, h7]
    rfl
  · rw [hb, real_inner_comm, hb]
    refine integral_congr_ae (hs.mono fun x hx => ?_)
    beta_reduce
    rw [hx, real_inner_comm]

end FurtherProofs.Orbifold

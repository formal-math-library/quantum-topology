/-
Solutions of equations of Dirac type over orbifolds under isometries of the fibres.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.WeakJet
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Leaves

/-!
# Solutions which are carried over

Let a homeomorphism of two orbifolds preserve the volume, and let isometries of the fibres carry the
sections of two bundles over the one to sections over the other one.  If they carry an operator of
first order to one with the same symbol, up to terms of order zero, then they carry solutions of
equations to solutions.  This follows from the weak form of the equations.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.IsCarried`: such isometries.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.IsCarried.exists_isSolutionAlong`: solutions.
-/

open scoped Manifold ContDiff ENNReal
open Set MeasureTheory
open FurtherProofs.PropertyP (ConvergesLocally IsDiracSymbol convergesInMean_finsetSum)

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace
open ContinuousLinearMap (adjoint)

/-- The mean square of the sum of a measurable function and a square integrable one. -/
private theorem integral_norm_add_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : Type*}
    [NormedAddCommGroup W] {v w : Ω → W} (hv : AEStronglyMeasurable v μ) (hw : MemLp w 2 μ) :
    ∫ x, ‖v x + w x‖ ^ 2 ∂μ ≤ 2 * (∫ x, ‖v x‖ ^ 2 ∂μ + ∫ x, ‖w x‖ ^ 2 ∂μ) := by
  have h0 (a b : W) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans add_sq_le
  by_cases hi : Integrable (fun x => ‖v x + w x‖ ^ 2) μ
  · have h1 : Integrable (fun x => ‖w x‖ ^ 2) μ := hw.integrable_norm_pow two_ne_zero
    have h2 : Integrable (fun x => ‖v x‖ ^ 2) μ :=
      ((hi.add h1).const_mul 2).mono' (hv.norm.pow 2) (ae_of_all _ fun x => by
        simpa using h0 (v x + w x) (-w x))
    rw [← integral_add h2 h1, ← integral_const_mul]
    exact integral_mono hi ((h2.add h1).const_mul 2) fun x => h0 (v x) (w x)
  · rw [integral_undef hi]
    positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X']
  [MeasurableSpace X'] [BorelSpace X'] {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The isometries `P` and `Q` of the fibres along the homeomorphism `j` carry the operator with the
symbol `γ` on `F'` to that on `G'`, up to the bounded field `b`. -/
structure IsCarried (G : MetricBundle T' V) (G' : MetricBundle T' W) (F : MetricBundle T V)
    (F' : MetricBundle T W) (γ : Fin n → V →L[ℝ] W) (j : X' ≃ₜ X) (P : X' → V ≃ₗᵢ[ℝ] V)
    (Q : X' → W ≃ₗᵢ[ℝ] W) (b : X' → V →L[ℝ] W) : Prop where
  measurePreserving : MeasurePreserving j T'.volume T.volume
  isBoundedCutoff {θ : X' → ℝ} : T'.IsBoundedCutoff θ → T.IsBoundedCutoff (θ ∘ j.symm)
  measurable_left : AEStronglyMeasurable (fun x => (P x : V →L[ℝ] V)) T'.volume
  measurable_right : AEStronglyMeasurable (fun x => (Q x : W →L[ℝ] W)) T'.volume
  measurable_field : AEStronglyMeasurable b T'.volume
  exists_norm_le : ∃ C, ∀ x, ‖b x‖ ≤ C
  exists_eq {ψ : X' → W} : G'.IsSmooth ψ → ∃ φ : X → W, F'.IsSmooth φ ∧ ∀ x, ψ x = Q x (φ (j x)) ∧
    ∑ i, adjoint (γ i) (G'.deriv i ψ x) =
      P x (∑ i, adjoint (γ i) (F'.deriv i φ (j x))) - adjoint (b x) (ψ x)
  contMDiffOn {Y : X → V →L[ℝ] W} : (∀ k p, ContMDiffOn I 𝓘(ℝ, W) ∞
      (fun y => F'.cover.turn k y (Y (proj y) ((F.cover.turn k y).symm p))) (T.cover.source k)) →
    ∀ k p, ContMDiffOn I' 𝓘(ℝ, W) ∞ (fun y => G'.cover.turn k y
      ((Q (proj y) (Y (j (proj y)) ((P (proj y)).symm ((G.cover.turn k y).symm p)))) -
        b (proj y) ((G.cover.turn k y).symm p))) (T'.cover.source k)

variable {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {f : X → V}
  {k : X → W} [I.Boundaryless] [T2Space X]

/-- The derivatives of sections of local class `L²_1` in the weak sense. -/
theorem IsLocalJet.isWeakSolution {g : X → PiLp 2 fun _ : Fin n => V} (h : F.IsLocalJet f g)
    (hF : IsParallelSymbol F F' γ) : F'.IsWeakSolution γ f fun x => ∑ i, γ i (g x i) := by
  obtain ⟨w, hw, h1, h2⟩ := h
  have h3 : ConvergesLocally 2 T.volume (fun m x => ∑ i, γ i (F.deriv i (w m) x))
      fun x => ∑ i, γ i (g x i) := fun K hK =>
    convergesInMean_finsetSum Finset.univ fun i => (h2 i K hK).clm (γ i)
  exact IsWeakSolution.of_convergesLocally (fun m => hF.isWeakSolution (hw m)) h1.of_two h3.of_two

/-- The integrals in the weak form of an equation exist. -/
private theorem integrable_inner {ψ : X → W} (hψ : F'.IsSmooth ψ) (hc : HasCompactSupport ψ)
    (hf : ∀ K : Set X, IsCompact K → MemLp f 1 (T.volume.restrict K))
    (hk : ∀ K : Set X, IsCompact K → MemLp k 1 (T.volume.restrict K)) :
    Integrable (fun x => innerSL ℝ (ψ x) (k x)) T.volume ∧ Integrable (fun x =>
      innerSL ℝ (∑ i, adjoint (γ i) (F'.deriv i ψ x)) (f x)) T.volume := by
  have h1 : MemLp (fun x => ∑ i, adjoint (γ i) (F'.deriv i ψ x)) ∞ T.volume :=
    memLp_finsetSum _ fun i _ => (adjoint (γ i)).comp_memLp' (hψ.memLp_deriv ∞ hc i)
  have h2 : HasCompactSupport fun x => ∑ i, adjoint (γ i) (F'.deriv i ψ x) :=
    HasCompactSupport.intro hc fun x hx => by simp [deriv_eq_zero_of_notMem_tsupport _ hx]
  exact ⟨(InstantonKnot.tendsto_integral_bilin (innerSL ℝ) (hψ.memLp ∞ hc) hc
    fun K hK => .const (hk K hK)).1, (InstantonKnot.tendsto_integral_bilin (innerSL ℝ) h1 h2
      fun K hK => .const (hf K hK)).1⟩

namespace IsCarried

variable [I'.Boundaryless] [T2Space X'] {G : MetricBundle T' V} {G' : MetricBundle T' W}
  {j : X' ≃ₜ X} {P : X' → V ≃ₗᵢ[ℝ] V} {Q : X' → W ≃ₗᵢ[ℝ] W} {b : X' → V →L[ℝ] W}
  (h : IsCarried G G' F F' γ j P Q b)
include h

omit [I.Boundaryless] [T2Space X] [I'.Boundaryless] [T2Space X'] in
/-- Square integrable sections are carried over. -/
private theorem memLp_apply (hf : MemLp f 2 T.volume) :
    MemLp (fun x => P x (f (j x))) 2 T'.volume :=
  (hf.comp_measurePreserving h.measurePreserving).of_le
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (h.measurable_left.prodMk (hf.1.comp_measurePreserving h.measurePreserving)))
    (ae_of_all _ fun x => ((P x).norm_map _).le)

omit [I.Boundaryless] [T2Space X] [I'.Boundaryless] [T2Space X'] in
/-- The term of order zero is square integrable. -/
private theorem memLp_field (hf : MemLp f 2 T.volume) :
    MemLp (fun x => b x (P x (f (j x)))) 2 T'.volume :=
  let ⟨_, hC⟩ := h.exists_norm_le
  (h.memLp_apply hf).of_le_mul (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (h.measurable_field.prodMk (h.memLp_apply hf).1))
      (ae_of_all _ fun x => (b x).le_of_opNorm_le (hC x) _)

omit [I.Boundaryless] [I'.Boundaryless] [T2Space X'] in
/-- Sections which are square integrable on compact sets are carried over. -/
private theorem memLp_restrict (hk : ∀ K : Set X, IsCompact K → MemLp k 2 (T.volume.restrict K))
    {K : Set X'} (hK : IsCompact K) : MemLp (fun x => Q x (k (j x))) 2 (T'.volume.restrict K) := by
  have hK' := hK.image j.continuous
  have h1 := h.measurePreserving.restrict_preimage hK'.measurableSet
  rw [preimage_image_eq _ j.injective] at h1
  have h2 := (hk _ hK').comp_measurePreserving h1
  exact h2.of_le (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (h.measurable_right.restrict.prodMk h2.1)) (ae_of_all _ fun x => ((Q x).norm_map _).le)

/-- **Weak solutions** are carried over. -/
private theorem isWeakSolution (hf : MemLp f 2 T.volume)
    (hk : ∀ K : Set X, IsCompact K → MemLp k 2 (T.volume.restrict K))
    (hw : F'.IsWeakSolution γ f k) : G'.IsWeakSolution γ (fun x => P x (f (j x)))
      fun x => Q x (k (j x)) + b x (P x (f (j x))) := by
  refine isWeakSolution_iff.2 fun ψ hψ hc => ?_
  obtain ⟨φ, hφ, h1⟩ := h.exists_eq hψ
  have hφc : HasCompactSupport φ :=
    HasCompactSupport.intro (hc.isCompact.image j.continuous) fun y hy => by
      have h2 := (h1 (j.symm y)).1
      rw [image_eq_zero_of_notMem_tsupport fun h => hy ⟨_, h, j.apply_symm_apply y⟩,
        j.apply_symm_apply] at h2
      exact (Q _).injective (h2.symm.trans (map_zero _).symm)
  obtain ⟨i1, i2⟩ := integrable_inner (γ := γ) hφ hφc
    (MetricFrame.memLp_one_restrict fun K _ => hf.restrict K) (MetricFrame.memLp_one_restrict hk)
  obtain ⟨i3, i4⟩ := integrable_inner (γ := γ) (k := fun x => Q x (k (j x)) + b x (P x (f (j x))))
    hψ hc
    (MetricFrame.memLp_one_restrict fun K _ => (h.memLp_apply hf).restrict K)
    (MetricFrame.memLp_one_restrict fun K hK =>
      (h.memLp_restrict hk hK).add ((h.memLp_field hf).restrict K))
  have h2 := isWeakSolution_iff.1 hw φ hφ hφc
  rw [eq_neg_iff_add_eq_zero, ← integral_add i1 i2,
    ← h.measurePreserving.integral_comp j.measurableEmbedding] at h2
  rw [eq_neg_iff_add_eq_zero, ← integral_add i3 i4]
  refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans h2
  simp only [innerSL_apply_apply, (h1 x).2, inner_sub_left, inner_add_right,
    ContinuousLinearMap.adjoint_inner_left, LinearIsometryEquiv.inner_map_map]
  nth_rw 1 [(h1 x).1]
  rw [LinearIsometryEquiv.inner_map_map]
  ring

/-- **Solutions are carried over.** -/
theorem exists_isSolutionAlong (hF : IsParallelSymbol F F' γ) (hG : IsParallelSymbol G G' γ)
    (hγ : IsDiracSymbol γ) {Z : X → Set X} {g : X → PiLp 2 fun _ : Fin n => V}
    (hs : F.IsSolutionAlong F' γ Z f g) (hf : MemLp f 2 T.volume) :
    ∃ (f' : Lp V 2 T'.volume) (g' : X' → PiLp 2 fun _ : Fin n => V),
      G.IsSolutionAlong G' γ (fun x => j ⁻¹' Z (j x)) f' g' ∧
        ∀ᵐ x ∂T'.volume, f' x = P x (f (j x)) := by
  have hk (K : Set X) (hK : IsCompact K) :
      MemLp (fun x => ∑ i, γ i (g x i)) 2 (T.volume.restrict K) :=
    memLp_finsetSum Finset.univ fun i _ =>
      (γ i).comp_memLp' (memLp_piLp_iff.1 (hs.isLocalJet.memLp_deriv hK) i)
  obtain ⟨g', h1, h2⟩ := (h.isWeakSolution hf hk
    (hs.isLocalJet.isWeakSolution hF)).exists_isLocalJet hG hγ
      (fun K _ => (h.memLp_apply hf).restrict K)
        fun K hK => (h.memLp_restrict hk hK).add ((h.memLp_field hf).restrict K)
  have hf' := (h.memLp_apply hf).coeFn_toLp
  set f' := (h.memLp_apply hf).toLp
  refine ⟨f', g', ⟨h1.congr hf'.symm (ae_eq_refl _), ?_, ?_⟩, hf'⟩
  · obtain ⟨Y, hY, h3⟩ := hs.exists_field
    refine ⟨fun x => (Q x : W →L[ℝ] W) ∘L Y (j x) ∘L ((P x).symm : V →L[ℝ] V) - b x,
      h.contMDiffOn hY, fun U hU hZ => ?_⟩
    have h4 := h.measurePreserving.quasiMeasurePreserving.ae (h3 (j '' U) (j.isOpenMap U hU)
      fun y => disjoint_left.2 fun z hz => ?_)
    · filter_upwards [h4, h2, hf'] with x h5 h6 h7 hx
      have h8 := congrArg (Q x) (h5 (mem_image_of_mem _ hx))
      rw [map_add, map_zero] at h8
      rw [h6, h7]
      simpa [add_assoc, add_left_comm] using h8
    · rintro ⟨x, hx, rfl⟩
      exact disjoint_left.1 (hZ (j.symm y)) (by rwa [mem_preimage, j.apply_symm_apply]) hx
  · obtain ⟨C, hC⟩ := hs.exists_integral_le
    obtain ⟨B, hB⟩ := h.exists_norm_le
    refine ⟨2 * (C + B ^ 2), fun θ hθ hθZ => ?_⟩
    have h3 : MemLp (fun x => θ x • f' x) 2 T'.volume :=
      (Lp.memLp (lpSmul V hθ f')).ae_eq (coeFn_lpSmul hθ f')
    have h4 : AEStronglyMeasurable (fun x => θ x • Q x (∑ i, γ i (g (j x) i))) T'.volume :=
      hθ.contMDiff.continuous.aestronglyMeasurable.smul
        (MetricFrame.aestronglyMeasurable_of_isCompact fun K hK => h.memLp_restrict hk hK)
    have hB' (x : X') : ‖θ x • b x (f' x)‖ ≤ B * ‖θ x • f' x‖ := by
      rw [← map_smul]
      exact (b x).le_of_opNorm_le (hB x) _
    have h5 : MemLp (fun x => θ x • b x (f' x)) 2 T'.volume :=
      h3.of_le_mul (hθ.contMDiff.continuous.aestronglyMeasurable.smul
        (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          (h.measurable_field.prodMk (Lp.aestronglyMeasurable f')))) (ae_of_all _ hB')
    have h6 := hC _ (h.isBoundedCutoff hθ) fun x y hy => hθZ (j.symm x) (j.symm y) (by
      simpa using hy)
    rw [← h.measurePreserving.integral_comp j.measurableEmbedding,
      ← h.measurePreserving.integral_comp j.measurableEmbedding] at h6
    have h7 : ∫ x, ‖θ x • b x (f' x)‖ ^ 2 ∂T'.volume ≤
        B ^ 2 * ∫ x, ‖θ x • f' x‖ ^ 2 ∂T'.volume := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        ((h3.integrable_norm_pow two_ne_zero).const_mul _) (ae_of_all _ fun x => ?_)
      exact (pow_le_pow_left₀ (norm_nonneg _) (hB' x) 2).trans_eq (mul_pow _ _ _)
    have h8 : ∫ x, ‖θ x • Q x (∑ i, γ i (g (j x) i))‖ ^ 2 ∂T'.volume ≤
        C * ∫ x, ‖θ x • f' x‖ ^ 2 ∂T'.volume := by
      refine (le_of_eq ?_).trans (h6.trans_eq (congrArg (C * ·) (integral_congr_ae ?_)))
      · simp only [norm_smul, LinearIsometryEquiv.norm_map, Function.comp_apply,
          Homeomorph.symm_apply_apply]
      · filter_upwards [hf'] with x hx
        simp [norm_smul, hx]
    refine (le_of_eq (integral_congr_ae ?_)).trans ((integral_norm_add_sq_le h4 h5).trans ?_)
    · filter_upwards [h2, hf'] with x hx hx'
      rw [hx, hx', smul_add]
    · linarith

end IsCarried

end FurtherProofs.Orbifold.MetricBundle

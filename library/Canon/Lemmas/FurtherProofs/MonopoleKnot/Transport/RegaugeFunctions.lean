/-
Functions of class L²_1 in turned frames.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.RegaugeEquation

/-!
# Functions in turned frames

If the frames at the points of a Riemannian manifold are turned, then the functions of class `L²_1`
stay the same, and so do the norms of their derivatives.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.regauge_trivial`: the trivial bundle in turned frames.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_jetEquiv_regauge`: functions of class `L²_1`.
-/

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {S : M → Matrix (Fin n) (Fin n) ℝ}
  (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
  (hm : ∀ i j, Measurable[borel M] fun x => S x i j)

/-- The trivial bundle is trivial in turned frames. -/
theorem regauge_trivial (hU : ∀ k p, @Measurable M V (borel M) (borel V)
    fun x => (trivial T V).turn k x ((LinearIsometryEquiv.refl ℝ V).symm p)) :
    (trivial T V).regauge hS hm (fun _ => .refl ℝ V) hU = trivial (T.regauge S hS hm) V := by
  unfold regauge trivial
  congr 1
  funext k i x
  simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ V] [BoundarylessManifold I M] [T2Space M]

/-- **Functions of class `L²_1` in turned frames.** -/
theorem exists_jetEquiv_regauge :
    ∃ a : (trivial T V).jets ≃L[ℝ] (trivial (T.regauge S hS hm) V).jets,
      (∀ (K : (trivial T V).jets) w, (trivial T V).IsJet K.1 w →
        (trivial (T.regauge S hS hm) V).IsJet (a K).1 w) ∧
      (∀ K, (trivial (T.regauge S hS hm) V).jetValue (a K) =ᵐ[(T.regauge S hS hm).volume]
        (trivial T V).jetValue K) ∧
      ∀ K, ∀ᵐ x ∂(T.regauge S hS hm).volume,
        ‖(trivial (T.regauge S hS hm) V).jetGradient (a K) x‖ =
          ‖(trivial T V).jetGradient K x‖ := by
  have hU (k : T.Index) (p : V) : @Measurable M V (borel M) (borel V)
    fun x => (trivial T V).turn k x ((LinearIsometryEquiv.refl ℝ V).symm p) :=
      @measurable_const _ _ (borel V) (borel M) _
  have h1 := (trivial T V).isJetField_regauge hS hm (fun _ => .refl ℝ V) hU
  have h2 := (trivial T V).isJetField_regauge_symm hS hm (fun _ => .refl ℝ V) hU
  have h3 (w : M → V) (x : M) :=
    (trivial T V).norm_gradient_regauge hS hm (fun _ => .refl ℝ V) hU w x
  rw [regauge_trivial] at h1 h2 h3
  obtain ⟨a, -, -, h4, -, h5⟩ := h1.exists_jetEquiv h2 (fun _ _ => rfl) fun _ _ => rfl
  have hv := T.volume_regauge hS hm
  have hae {Q : M → Prop} (hQ : ∀ᵐ x ∂T.volume, Q x) : ∀ᵐ x ∂(T.regauge S hS hm).volume, Q x := by
    rwa [hv]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Lp (PiLp 2 fun _ : Fin n => V) 2 T.volume →L[ℝ]
      Lp (PiLp 2 fun _ : Fin n => V) 2 (T.regauge S hS hm).volume,
      ∀ f, Ψ f =ᵐ[(T.regauge S hS hm).volume] f := by
    rw [hv]
    exact ⟨.id ℝ _, fun f => .rfl⟩
  obtain ⟨N, hN, hN'⟩ : ∃ N : Lp (PiLp 2 fun _ : Fin n => V) 2 (T.regauge S hS hm).volume →
      Lp ℝ 2 (T.regauge S hS hm).volume, Continuous N ∧
        ∀ f, N f =ᵐ[(T.regauge S hS hm).volume] fun x => ‖f x‖ :=
    ⟨_, lipschitzWith_one_norm.continuous_compLp norm_zero,
      lipschitzWith_one_norm.coeFn_compLp norm_zero⟩
  have h6 (K : (trivial T V).jets) : N ((trivial (T.regauge S hS hm) V).jetGradient (a K)) =
      N (Ψ ((trivial T V).jetGradient K)) := by
    refine jets_induction (P := fun K => N ((trivial (T.regauge S hS hm) V).jetGradient (a K)) =
      N (Ψ ((trivial T V).jetGradient K))) (isClosed_eq
        (hN.comp ((jetGradient _).continuous.comp a.continuous))
          (hN.comp (Ψ.continuous.comp (jetGradient _).continuous))) (fun K w _ hK => Lp.ext ?_) K
    filter_upwards [hN' ((trivial (T.regauge S hS hm) V).jetGradient (a K)),
      hN' (Ψ ((trivial T V).jetGradient K)), hΨ ((trivial T V).jetGradient K),
      (h4 K w hK).snd_ae_eq, hae hK.snd_ae_eq] with x h6 h7 h8 h9 h10
    rw [h6, h7, h8]
    exact (congrArg norm h9).trans ((h3 w x).trans (congrArg norm h10).symm)
  refine ⟨a, h4, h5, fun K => ?_⟩
  filter_upwards [hN' ((trivial (T.regauge S hS hm) V).jetGradient (a K)),
    hN' (Ψ ((trivial T V).jetGradient K)), hΨ ((trivial T V).jetGradient K)] with x h7 h8 h9
  rw [← h7, h6, h8, h9]

end FurtherProofs.InstantonKnot.MetricBundle

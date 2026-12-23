/-
The resolvent of the Laplacian on the sections of a metric bundle over a closed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ClosedField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CurvatureBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothJet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Pairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.AdjointBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Weitzenbock

/-!
# The resolvent of the Laplacian

On a closed four-manifold the equation `f - Δ f = g` for sections of a metric bundle has a smooth
solution for every smooth `g`.  The representation of Riesz gives a weak solution.  By the formula
of Weitzenböck the image of this solution under an operator of Dirac type solves an equation of
first order, so both are smooth.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.exists_sub_laplacian_eq`: the solution.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory Module
open FurtherProofs.MonopoleKnot (laplacian sum_adjoint_deriv isSmoothAt_laplacian)
open FurtherProofs.PropertyP (IsDiracSymbol IsExhaustion)
open FurtherProofs.InstantonKnot.MetricBundle

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W}

omit [CompactSpace M] in
/-- Smooth fields of linear maps preserve the local classes. -/
theorem MetricBundle.MemLoc.field {Z : M → V →L[ℝ] W}
    (hZ : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Z x (u x)) {f : M → V} {m : ℕ}
    (h : F.MemLoc m f) : F'.MemLoc m fun x => Z x (f x) := fun k => by
  have := T.sigmaCompactSpace_piece k
  refine ((h k).clm_field (A := fun x : T.piece k => (F'.turn k x : W →L[ℝ] W) ∘L Z x ∘L
    ((F.turn k x).symm : V →L[ℝ] V)) (contMDiff_clm_of_apply fun p => ?_)).congr_ae
      (ae_of_all _ fun x => ?_)
  · exact (contMDiffOn_turn_comp (Y := fun x => (Z x : V →ₗ[ℝ] W)) hZ k p).comp_contMDiff
      contMDiff_subtype_val fun x => x.2
  · exact congrArg (fun p => F'.turn k x (Z x p)) ((F.turn k x).symm_apply_apply (f x))

namespace IsParallelSymbol

variable {γ : Fin 4 → V →L[ℝ] W} (h : IsParallelSymbol F F' γ)
include h

omit [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [CompactSpace M] [SigmaCompactSpace M] in
/-- The image of a smooth section under an operator of first order. -/
theorem isSmooth_sum {u : M → V} (hu : F.IsSmooth u) :
    F'.IsSmooth fun x => ∑ i, γ i (F.deriv i u x) :=
  (congrArg F'.IsSmooth (funext fun _ => symbolMap_apply γ _)).mp
    ((isParallelSymbol_iff.1 h).isSmooth (isSmooth_gradient hu))

variable (hγ : IsDiracSymbol γ)

include hγ in
omit [SigmaCompactSpace M] in
/-- The curvature term in the formula of Weitzenböck. -/
private theorem exists_curvatureTerm : ∃ S : M → V →L[ℝ] V,
    (∀ u, F.IsSmooth u → F.IsSmooth fun x => S x (u x)) ∧ MemLp S ∞ T.volume ∧
      ∀ u, F.IsSmooth u → ∀ x,
        ∑ i, (γ i).adjoint (F'.deriv i (fun y => ∑ j, γ j (F.deriv j u y)) x) =
          laplacian F u x + S x (u x) := by
  set S : M → V →L[ℝ] V := fun x =>
    ∑ i, ∑ j, (1 / 2 : ℝ) • (γ i).adjoint ∘L γ j ∘L F.curvatureMap i j x
  have h1 (u : M → V) (hu : F.IsSmooth u) (x : M) :
      ∑ i, (γ i).adjoint (F'.deriv i (fun y => ∑ j, γ j (F.deriv j u y)) x) =
        laplacian F u x + S x (u x) := by
    rw [sum_adjoint_deriv h hγ (hu.isSmoothAt x)]
    simp [S, Finset.smul_sum]
  have h2 (u : M → V) (hu : F.IsSmooth u) : F.IsSmooth fun x => S x (u x) := by
    have h4 : F.IsSmooth fun x =>
        ∑ i, (γ i).adjoint (F'.deriv i (fun y => ∑ j, γ j (F.deriv j u y)) x) := by
      refine (congrArg F.IsSmooth (funext fun x => ?_)).mp
        (h.adjoint.isSmooth_sum (h.isSmooth_sum hu)).neg
      simp
    refine (congrArg F.IsSmooth (funext fun x => ?_)).mp (h4.sub (isSmooth_iff.2 fun x =>
      isSmoothAt_laplacian (hu.isSmoothAt x)))
    rw [h1 u hu, add_sub_cancel_left]
  exact ⟨S, h2, memLp_top_field h2, h1⟩

/-- **The formula of Weitzenböck** for sections of class `L²_1`. -/
private theorem inner_diracOperator_diracOperator {S : M → V →L[ℝ] V}
    (hSs : ∀ u, F.IsSmooth u → F.IsSmooth fun x => S x (u x)) (hS : MemLp S ∞ T.volume)
    (hu : ∀ u, F.IsSmooth u → ∀ x,
      ∑ i, (γ i).adjoint (F'.deriv i (fun y => ∑ j, γ j (F.deriv j u y)) x) =
        laplacian F u x + S x (u x)) (J K : F.jets) :
    ⟪F.diracOperator γ 0 J, F.diracOperator γ 0 K⟫ +
      ⟪fieldMulL T.volume S hS (F.jetValue J), F.jetValue K⟫ =
        ⟪F.jetGradient J, F.jetGradient K⟫ := by
  refine jets_induction (isClosed_eq (((F.diracOperator γ 0).continuous.inner continuous_const).add
    (((fieldMulL T.volume S hS).continuous.comp F.jetValue.continuous).inner continuous_const))
      (F.jetGradient.continuous.inner continuous_const)) (fun J u _ hJ => ?_) J
  refine jets_induction (isClosed_eq ((continuous_const.inner (F.diracOperator γ 0).continuous).add
    (continuous_const.inner F.jetValue.continuous))
      (continuous_const.inner F.jetGradient.continuous)) (fun K w _ hK => ?_) K
  have hu1 := hJ.isSmooth
  have hw := hK.isSmooth
  have hi {f : M → ℝ} (hf : Continuous f) : Integrable f T.volume :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have h4 : F.IsSmooth (laplacian F u) := isSmooth_iff.2 fun x =>
    isSmoothAt_laplacian (hu1.isSmoothAt x)
  have h5 := h.integral_inner hw (h.isSmooth_sum hu1) (.inl (HasCompactSupport.of_compactSpace _))
  have h6 := F.integral_inner_divergence hw (isSmooth_gradient hu1)
    (.inl (HasCompactSupport.of_compactSpace _))
  have h7 := integral_add (hi (hw.contMDiff_inner h4).continuous)
    (hi (hw.contMDiff_inner (hSs u hu1)).continuous)
  simp only [hu u hu1, inner_add_right] at h5
  have e1 : ⟪F.diracOperator γ 0 J, F.diracOperator γ 0 K⟫ =
      ∫ x, ⟪∑ i, γ i (F.deriv i w x), ∑ i, γ i (F.deriv i u x)⟫ ∂T.volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hJ.coeFn_diracOperator γ, hK.coeFn_diracOperator γ] with x h1 h2
    rw [h1, h2, real_inner_comm]
  have e2 : ⟪fieldMulL T.volume S hS (F.jetValue J), F.jetValue K⟫ =
      ∫ x, ⟪w x, S x (u x)⟫ ∂T.volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fieldMulL hS (F.jetValue J), hJ.fst_ae_eq, hK.fst_ae_eq] with x h1 h2 h3
    rw [h1, real_inner_comm]
    exact congrArg₂ (fun p q => ⟪p, S x q⟫) h3 h2
  have e3 : ⟪F.jetGradient J, F.jetGradient K⟫ =
      ∫ x, ⟪F.gradient w x, F.gradient u x⟫ ∂T.volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hJ.snd_ae_eq, hK.snd_ae_eq] with x h1 h2
    rw [real_inner_comm]
    exact congrArg₂ (fun p q => ⟪p, q⟫) h2 h1
  refine (congrArg₂ (· + ·) e1 e2).trans (Eq.trans ?_ e3.symm)
  rw [h5, h7]
  simp only [laplacian]
  linarith

include hγ in
/-- The resolvent for the source of an operator of Dirac type. -/
private theorem exists_sub_laplacian_eq {g : M → V} (hg : F.IsSmooth g) :
    ∃ f, F.IsSmooth f ∧ ∀ x, f x - laplacian F f x = g x := by
  rcases isEmpty_or_nonempty M with hM | _
  · exact ⟨g, hg, hM.elim⟩
  have : CompleteSpace F.jets := completeSpace_jets
  obtain ⟨S, hSs, hS, hu⟩ := h.exists_curvatureTerm hγ
  obtain ⟨G, hG⟩ := hg.exists_isJet (HasCompactSupport.of_compactSpace _)
  set J : F.jets :=
    (InnerProductSpace.toDual ℝ F.jets).symm (innerSL ℝ (F.jetValue G) ∘L F.jetValue)
  have h1 (K : F.jets) : ⟪F.jetValue J, F.jetValue K⟫ + ⟪F.jetGradient J, F.jetGradient K⟫ =
      ⟪F.jetValue G, F.jetValue K⟫ := by
    have h2 : ⟪J, K⟫ = ⟪F.jetValue G, F.jetValue K⟫ := InnerProductSpace.toDual_symm_apply
    exact h2
  obtain ⟨N, hN⟩ := F'.exists_isCurvatureBound
  obtain ⟨K, hK, hK'⟩ := h.exists_jet_of_weakSolution hγ T.isExhaustion_zero hN (B := 0)
    (p := F.diracOperator γ 0 J)
    (q := F.jetValue G - F.jetValue J - fieldMulL T.volume S hS (F.jetValue J)) fun L => by
      have h2 := h.inner_diracOperator_diracOperator hSs hS hu J L
      rw [inner_sub_left, inner_sub_left]
      linarith [h1 L]
  have h3 : ∀ᵐ x ∂T.volume, ∑ i, γ i (F.jetGradient J x i) = F'.jetValue K x := by
    rw [hK]
    filter_upwards [coeFn_diracOperator_zero (γ := γ) J] with x hx using hx.symm
  have h4 : F'.diracOperator (fun i => -(γ i).adjoint) 0 K =ᵐ[T.volume]
      fun x => g x - F.jetValue J x - S x (F.jetValue J x) := by
    have h5 : F'.diracOperator (fun i => -(γ i).adjoint) 0 K = F'.formalAdjoint γ 0 K := by
      simp [formalAdjoint]
    rw [h5, hK']
    filter_upwards [Lp.coeFn_sub (F.jetValue G - F.jetValue J)
      (fieldMulL T.volume S hS (F.jetValue J)), Lp.coeFn_sub (F.jetValue G) (F.jetValue J),
      coeFn_fieldMulL hS (F.jetValue J), hG.fst_ae_eq] with x h6 h7 h8 h9
    rw [h6, Pi.sub_apply, h7, Pi.sub_apply, h8]
    exact congrArg (· - _ - _) h9
  have key (m : ℕ) : F.MemLoc (m + 1) (F.jetValue J) ∧ F'.MemLoc (m + 1) (F'.jetValue K) := by
    induction m with
    | zero => exact ⟨(isLocalJet_jet J).memLoc, (isLocalJet_jet K).memLoc⟩
    | succ m ih =>
      refine ⟨(isLocalJet_jet J).memLoc_succ T.finrank_eq h hγ (Z := 0)
        (fun x _ _ => isSmooth_zero.isSmoothAt x) (q := 0) ⟨by simp, by simp⟩ (by simpa using h3)
          ih.1 ih.2, (isLocalJet_jet K).memLoc_succ T.finrank_eq h.adjoint hγ.adjoint (Z := 0)
        (fun x _ _ => isSmooth_zero.isSmoothAt x) (q := 0) ⟨by simp, by simp⟩ ?_
          ih.2 (((hg.memLoc _).sub ih.1).sub (MemLoc.field hSs ih.1))⟩
      filter_upwards [coeFn_diracOperator_zero (γ := fun i => -(γ i).adjoint) K, h4] with x h5 h6
      rw [← h6, h5]
      simp
  obtain ⟨w, hw, hJw⟩ := exists_isSmooth_of_forall_memLoc fun m => (key m).1.of_le m.le_succ
  have h5 : F.IsJet J.1 w :=
    ⟨hw, hJw, ((isLocalJet_jet J).congr hJw (ae_eq_refl _)).ae_eq hw.isLocalJet⟩
  have h6 := h.isSmooth_sum hw
  have h7 : F'.jetValue K =ᵐ[T.volume] fun x => ∑ i, γ i (F.deriv i w x) :=
    hK ▸ h5.coeFn_diracOperator γ
  have h8 : F'.IsJet K.1 fun x => ∑ i, γ i (F.deriv i w x) :=
    ⟨h6, h7, ((isLocalJet_jet K).congr h7 (ae_eq_refl _)).ae_eq h6.isLocalJet⟩
  have h12 : F.IsSmooth fun x => w x - laplacian F w x :=
    hw.sub (isSmooth_iff.2 fun x => isSmoothAt_laplacian (hw.isSmoothAt x))
  refine ⟨w, hw, fun x => eqOn_of_ae_eq isOpen_univ (fun x _ => h12.isSmoothAt x)
    (fun x _ => hg.isSmoothAt x) ?_ (mem_univ x)⟩
  filter_upwards [h4, h8.coeFn_diracOperator fun i => -(γ i).adjoint, hJw] with x h9 h10 h11 _
  rw [h10, h11] at h9
  simp only [_root_.neg_apply, Finset.sum_neg_distrib, hu w hw] at h9
  linear_combination (norm := module) h9

end IsParallelSymbol

/-- **The resolvent of the Laplacian.**  On a closed four-manifold the equation `f - Δ f = g` has a
smooth solution. -/
theorem MetricBundle.exists_sub_laplacian_eq (F : MetricBundle T V) {g : M → V}
    (hg : F.IsSmooth g) : ∃ f, F.IsSmooth f ∧ ∀ x, f x - laplacian F f x = g x := by
  obtain ⟨L, hL, hL'⟩ := F.exists_isParallel_single
  obtain ⟨w, hw, hwg⟩ := F.isParallelSymbol_valueSymbol.adjoint.exists_sub_laplacian_eq
    isDiracSymbol_valueSymbol.adjoint (hL.isSmooth hg)
  refine ⟨fun x => w x 0, F.isParallel_values_proj.isSmooth hw, fun x => ?_⟩
  have h1 : F.gradient (fun y => w y 0) = fun y =>
      mapForm 4 (PiLp.projₗ 2 (fun _ : Fin 4 => V) 0) (F.values.gradient w y) :=
    funext fun y => PiLp.ext fun i => F.isParallel_values_proj.deriv (hw.isDiffAt y) i
  have h2 := F.isParallel_values_proj.divergence ((isSmooth_gradient hw).isDiffAt x)
  rw [laplacian, h1, h2]
  have h3 := congrArg (fun p : PiLp 2 fun _ : Fin 4 => V => p 0) (hwg x)
  simpa [hL', laplacian] using h3

end FurtherProofs.InstantonKnot

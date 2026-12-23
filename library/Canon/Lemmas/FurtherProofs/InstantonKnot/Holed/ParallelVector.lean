/-
Solutions of equations of Dirac type do not change along parallel vectors.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.AdjointPair
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothJet

/-!
# Derivatives along a parallel vector of the frame

Let a vector of the frame of a Riemannian manifold be parallel, and let the curvature of a bundle
vanish on it.  If the sign of the symbol of an operator of Dirac type is changed in the direction of
this vector, then the norms of the images stay the same.  So the sections in the kernel have the
derivative zero in this direction.  Nothing is asked of the curvature in other directions.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.IsParallelVector T j`: the `j`-th vector of the frame
  is parallel.

## Main result

* `FurtherProofs.InstantonKnot.IsParallelSymbol.inner_diracOperator_eq_zero`: the kernel and the
  cokernel.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (IsDiracSymbol IsExhaustion)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {j : Fin n}

/-- The `j`-th vector of the frame is parallel. -/
structure MetricFrame.IsParallelVector (T : MetricFrame I M n) (j : Fin n) : Prop where
  turn {k : T.Index} {x : M} (hk : x ∈ T.source k) (i : Fin n) :
    T.turn k x i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j
  connection {k : T.Index} {x : M} (hk : x ∈ T.source k) (i m : Fin n) :
    T.connection k i x j m = 0

/-- The gauges do not mix a parallel vector with the others. -/
theorem MetricFrame.IsParallelVector.turn_apply (hT : T.IsParallelVector j) {k : T.Index} {x : M}
    (hk : x ∈ T.source k) (i : Fin n) : T.turn k x j i = (1 : Matrix (Fin n) (Fin n) ℝ) j i := by
  have h := congrFun (congrFun (T.transpose_mul_turn k x) j) i
  simpa [Matrix.mul_apply, hT.turn hk, Matrix.one_apply] using h

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The component of a one-form along a parallel vector is a section. -/
theorem MetricFrame.IsParallelVector.isParallel_proj [CompleteSpace E] [FiniteDimensional ℝ V]
    (hT : T.IsParallelVector j) (F : MetricBundle T V) :
    IsParallel F.forms F (PiLp.projₗ 2 (fun _ : Fin n => V) j) where
  turn {k x} hk a := by
    refine Eq.trans ?_ (F.forms_turn_apply k x a j).symm
    simp [hT.turn_apply hk, Matrix.one_apply]
  form {k x} hk i a := by
    refine Eq.trans ?_ (F.forms_form_apply k i x a j).symm
    simp [hT.connection hk]

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {γ : Fin n → V →L[ℝ] W}

/-- A symbol with the opposite sign in one direction. -/
private def flipSymbol (γ : Fin n → V →L[ℝ] W) (j i : Fin n) : V →L[ℝ] W :=
  (if i = j then (-1 : ℝ) else 1) • γ i

private theorem isDiracSymbol_flipSymbol (hγ : IsDiracSymbol γ) (j : Fin n) :
    IsDiracSymbol (flipSymbol γ j) where
  inner_add_inner a b p q := by
    have h1 := hγ.inner_add_inner a b p q
    simp only [flipSymbol, smul_apply, real_inner_smul_left, real_inner_smul_right]
    rw [mul_left_comm, ← mul_add, ← mul_add, h1]
    split_ifs <;> simp_all
  surjective i q := by
    obtain ⟨p, hp⟩ := hγ.surjective i ((if i = j then (-1 : ℝ) else 1) • q)
    refine ⟨p, ?_⟩
    rw [flipSymbol, smul_apply, hp, smul_smul]
    split_ifs <;> simp

variable {F : MetricBundle T V} {F' : MetricBundle T W}

/-- The symbol of a parallel vector is parallel. -/
theorem IsParallelSymbol.isParallel (h : IsParallelSymbol F F' γ) (hT : T.IsParallelVector j) :
    IsParallel F F' (γ j).toLinearMap where
  turn {k x} hk p := by
    have h1 := h.turn hk j p
    simp only [hT.turn hk, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h1
    exact h1
  form {k x} hk i p := by
    simpa [T.connection_swap k i _ j, hT.connection hk] using h.form hk i j p

private theorem isParallelSymbol_flipSymbol (h : IsParallelSymbol F F' γ)
    (hT : T.IsParallelVector j) : IsParallelSymbol F F' (flipSymbol γ j) where
  turn {k x} hk i p := by
    have h1 (m : Fin n) : T.turn k x m i • flipSymbol γ j m (F.turn k x p) =
        (if i = j then (-1 : ℝ) else 1) • T.turn k x m i • γ m (F.turn k x p) := by
      by_cases hm : m = j
      · subst hm
        by_cases hi : i = m
        · simp [flipSymbol, hi]
        · simp [hT.turn_apply hk, Ne.symm hi]
      · by_cases hi : i = j
        · simp [flipSymbol, hi, hT.turn hk, hm]
        · simp [flipSymbol, hm, hi]
    rw [Finset.sum_congr rfl fun m _ => h1 m, ← Finset.smul_sum, ← h.turn hk, ← map_smul]
    rfl
  form {k x} hk i m p := by
    have h1 (l : Fin n) : T.connection k i x l m • flipSymbol γ j l p =
        (if m = j then (-1 : ℝ) else 1) • T.connection k i x l m • γ l p := by
      by_cases hl : l = j
      · simp [hl, hT.connection hk]
      · by_cases hm : m = j
        · simp [hm, T.connection_swap k i _ j, hT.connection hk]
        · simp [flipSymbol, hl, hm]
    rw [Finset.sum_congr rfl fun l _ => h1 l, ← Finset.smul_sum, flipSymbol, smul_apply, smul_apply,
      map_smul, h.form hk, smul_sub]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ W] (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
  (hT : T.IsParallelVector j) (hF : ∀ i x p, F.curvatureMap j i x p = 0)
include h hγ hT hF

/-- Both symbols give operators with the same norms. -/
private theorem norm_flipSymbol (J : F.jets) :
    ‖F.diracOperator (flipSymbol γ j) 0 J‖ = ‖F.diracOperator γ 0 J‖ := by
  refine MetricBundle.jets_induction (isClosed_eq (F.diracOperator _ 0).continuous.norm
    (F.diracOperator γ 0).continuous.norm) (fun J u hc hJ => ?_) J
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  have hu := hJ.isSmooth
  rw [PropertyP.norm_sq_eq_integral (hJ.coeFn_diracOperator _),
    PropertyP.norm_sq_eq_integral (hJ.coeFn_diracOperator _), h.integral_norm_sq hγ hu hc,
    (isParallelSymbol_flipSymbol h hT).integral_norm_sq (isDiracSymbol_flipSymbol hγ j) hu hc]
  refine congrArg (fun c => _ - c / 2) (integral_congr_ae (ae_of_all _ fun x => ?_))
  have h1 (i : Fin n) : F.extDeriv (F.gradient u) j i x = 0 := by
    rw [F.extDeriv_gradient (hu.isSmoothAt x), hF]
  have h2 (i : Fin n) : F.extDeriv (F.gradient u) i j x = 0 :=
    (neg_sub _ _).symm.trans (neg_eq_zero.2 (h1 i))
  simp only [inner_sum, ContinuousLinearMap.adjoint_inner_right]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : a = j
  · simp [ha, h1]
  · by_cases hb : b = j
    · simp [hb, h2]
    · simp [flipSymbol, ha, hb]

/-- **Solutions give elements of the cokernel**: the symbol of the parallel vector maps them to
sections which are orthogonal to the image. -/
theorem IsParallelSymbol.inner_diracOperator_eq_zero {J : F.jets} (hJ : F.diracOperator γ 0 J = 0)
    (K : F.jets) : ⟪(γ j).compLpL 2 T.volume (F.jetValue J), F.diracOperator γ 0 K⟫ = 0 := by
  have h1 : F.diracOperator (flipSymbol γ j) 0 J = 0 := by
    rw [← norm_eq_zero, norm_flipSymbol h hγ hT hF, hJ, norm_zero]
  refine MetricBundle.jets_induction (isClosed_eq (continuous_const.inner
    (F.diracOperator γ 0).continuous) continuous_const) (fun K w hc hK => ?_) K
  have h2 := (h.isParallel hT).isSmooth hK.isSmooth
  obtain ⟨L, hL⟩ := h2.exists_isJet (hc.comp_left (map_zero _))
  have h3 := (isParallelSymbol_flipSymbol h hT).inner_diracOperator (B := 0) J L
  rw [h1, inner_zero_left, MetricBundle.formalAdjoint, map_zero] at h3
  refine Eq.trans ?_ h3.symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(γ j).coeFn_compLpL (F.jetValue J), hK.coeFn_diracOperator γ,
    hL.coeFn_diracOperator fun i => -ContinuousLinearMap.adjoint (flipSymbol γ j i)] with x h4 h5 h6
  rw [h4, h5, h6, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [neg_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
    (h.isParallel hT).deriv (hK.isSmooth.isDiffAt x) i, ContinuousLinearMap.coe_coe]
  have h8 := hγ.inner_add_inner i j (F.jetValue J x) (F.deriv i w x)
  by_cases hi : i = j
  · subst hi
    simp [flipSymbol]
  · rw [if_neg hi] at h8
    simp only [flipSymbol, if_neg hi, one_smul]
    linarith

end FurtherProofs.InstantonKnot

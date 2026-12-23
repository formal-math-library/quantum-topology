/-
The extended Hessian depends smoothly on the pair, in every order.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Algebra
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.SmoothTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.TameTerm

/-!
# The dependence of the extended Hessian on the pair

Let `T` be minus the extended Hessian of the unperturbed Chern-Simons-Dirac functional at the zero
pair, a symmetric system of Dirac type on a closed framed three-manifold.  The extended Hessian at
another pair differs from it by terms of order zero: an algebraic one which is linear in the pair,
and the derivative of the perturbation.  So these terms depend smoothly on the pair in every order
of the scale of `T` from the second on.

## Main definitions

* `FurtherProofs.MonopoleKnot.freeOperator hn`: the operator `T`.
* `FurtherProofs.MonopoleKnot.pairTerm hn hq w`: the terms of order zero at the pair of a section.

## Main results

* `FurtherProofs.MonopoleKnot.solvableOperator_freeOperator`: solvability.
* `FurtherProofs.MonopoleKnot.isSmoothTerm_pairTerm`: smooth dependence on the pair.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold MeasureTheory MonopoleFloer UniformSpace Module
open FarTopology.InstantonClosed
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction linearizationCross)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- A family of bilinear maps, carried to another space. -/
private theorem exists_bilin {V V' P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {c : Y → V' →L[ℝ] V →L[ℝ] V} (hc : ContMDiff (𝓡 3) 𝓘(ℝ, V' →L[ℝ] V →L[ℝ] V) ∞ c)
    (S : P →L[ℝ] V') (T : P →L[ℝ] V) (T' : V →L[ℝ] P) : ∃ β : Y → P →L[ℝ] P →L[ℝ] P,
      ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P →L[ℝ] P) ∞ β ∧ ∀ y w v, β y w v = T' (c y (S w) (T v)) :=
  ⟨fun y => (ContinuousLinearMap.compL ℝ P V P T' ∘L (ContinuousLinearMap.compL ℝ P V V).flip T) ∘L
    c y ∘L S, contMDiff_const.clm_comp (hc.clm_comp contMDiff_const), fun _ _ _ => rfl⟩

variable [IsManifold (𝓡 3) ∞ Y]

section Dirac

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {P : Type} [NormedAddCommGroup P]
  [InnerProductSpace ℝ P] [FiniteDimensional ℝ P] {σ : Fin 3 → P →L[ℝ] P}
  (hσ : IsCliffordSystem σ) {A : Y → P →L[ℝ] P} (hA : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P) ∞ A)
  {D : End ℝ (FrameFields e.isFrame P)} (hD : ∀ u, ⇑(D u) = systemApply σ A e.toFun ⇑u)
  (hT : SolvableOperator D)

include hσ hA hD

/-- The orders of a system of Dirac type are the jet norms. -/
theorem isJetScale_of_diracType : IsJetScale hT where
  exists_norm_embed_le n := by
    obtain ⟨C, -, hC⟩ := exists_norm_shiftEquiv_pow_le_jetNorm hA hD hT n
    exact ⟨C, fun u => by simpa only [hT.norm_embed] using hC u⟩
  exists_jetNorm_le n := by
    obtain ⟨C, -, hC⟩ := exists_jetNorm_le_norm_shiftEquiv_pow hσ.skew hσ.clifford hA hD hT n
    exact ⟨C, fun u => by simpa only [hT.norm_embed] using hC u⟩

/-- The points of every order of a system of Dirac type are fields. -/
theorem hasSmoothCore_of_diracType : InstantonKnot.HasSmoothCore hT := fun _ hx =>
  exists_coe_eq_of_forall_mem_range hσ.skew hσ.clifford hA hD hT hx

end Dirac

section Operators

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hq : IsSmoothMap q)

/-- Minus the extended Hessian of the unperturbed functional at the zero pair. -/
def freeOperator : End ℝ (FrameFields he SpinorPair) :=
  -sliceOperator hn isSmoothMap_zero (x := 0) ⟨contMDiff_const, contMDiff_const⟩

/-- What the extended Hessian at the pair of the section `w` adds to that of the unperturbed
functional at the zero pair. -/
def pairTerm (w : FrameFields he SpinorPair) : End ℝ (FrameFields he SpinorPair) :=
  sliceOperator hn hq (isSmoothExtended_symm w.contMDiff).2 + freeOperator hn

end Operators

section Closed

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- The symbol of the free operator. -/
theorem isCliffordSystem_neg_sliceSymbol : IsCliffordSystem fun k => -sliceSymbol k where
  skew i p q := by
    simp only [neg_apply, inner_neg_left, inner_neg_right, isCliffordSystem_sliceSymbol.skew i p q]
  clifford i j p := by
    simp only [neg_apply, map_neg, neg_neg, isCliffordSystem_sliceSymbol.clifford i j p]

include hu hu0

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- The free operator is a system of Dirac type. -/
theorem exists_coe_freeOperator : ∃ A : Y → SpinorPair →L[ℝ] SpinorPair,
    ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ A ∧
      ∀ v, ⇑(freeOperator (he := e.isFrame) hn v) =
        systemApply (fun k => -sliceSymbol k) A e.toFun ⇑v := by
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  refine ⟨fun y => -sliceTerm u 0 e.isFrame y, (contMDiff_sliceTerm hu hu0 h0).neg, fun v => ?_⟩
  funext y
  have h1 := congrFun (coe_sliceOperator_zero hn h0 v) y
  simp only [systemApply] at h1 ⊢
  simp only [neg_apply, Finset.sum_neg_distrib, ← neg_add, ← h1]
  rfl

/-- The free operator is solvable. -/
theorem solvableOperator_freeOperator : SolvableOperator (freeOperator (he := e.isFrame) hn) := by
  obtain ⟨A, hA, hD⟩ := exists_coe_freeOperator (e := e) hu hu0 hn
  have hσ := isCliffordSystem_neg_sliceSymbol
  have hs := isSymmetric_sliceOperator hn isSmoothMap_zero (x := 0)
    ⟨contMDiff_const, contMDiff_const⟩ (isGradientOf_chernSimonsDirac e.isFrame u hu hu0)
  exact solvableOperator_of_diracType hσ.skew hσ.clifford hA hD fun v w =>
    (inner_neg_left _ _).trans ((congrArg Neg.neg (hs v w)).trans (inner_neg_right _ _).symm)

/-- The orders of the free operator are the jet norms. -/
theorem isJetScale_freeOperator (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) :
    IsJetScale hT := by
  obtain ⟨A, hA, hD⟩ := exists_coe_freeOperator (e := e) hu hu0 hn
  exact isJetScale_of_diracType isCliffordSystem_neg_sliceSymbol hA hD hT

/-- The points of every order are smooth sections. -/
theorem hasSmoothCore_freeOperator (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) :
    InstantonKnot.HasSmoothCore hT := by
  obtain ⟨A, hA, hD⟩ := exists_coe_freeOperator (e := e) hu hu0 hn
  exact hasSmoothCore_of_diracType isCliffordSystem_neg_sliceSymbol hA hD hT

variable [ConnectedSpace Y]

/-- The algebraic terms depend linearly on the pair, in every order from the second on. -/
theorem exists_isScaleBounded_pairTerm (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) :
    ∃ B : FrameFields e.isFrame SpinorPair →ₗ[ℝ] FrameFields e.isFrame SpinorPair →ₗ[ℝ]
        FrameFields e.isFrame SpinorPair, (∀ w, B w = pairTerm hn isSmoothMap_zero w) ∧
      ∀ n, 2 ≤ n → hT.IsScaleBounded₂ n n n B := by
  obtain ⟨β, hβ, hβ'⟩ := exists_bilin
    (SeibergWitten.contMDiff_linearizationCross_direction e.isFrame ⟨hu, hu0⟩)
    ((ContinuousLinearMap.fst ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ) ∘L valueTriple).prod
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ ∘L
        ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ) ∘L valueTriple)) valueTriple tripleValue
  have hB : ∀ w v : FrameFields e.isFrame SpinorPair,
      ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ fun y => β y (w y) (v y) := fun w v =>
    (hβ.clm_apply w.contMDiff).clm_apply v.contMDiff
  let B : FrameFields e.isFrame SpinorPair →ₗ[ℝ] FrameFields e.isFrame SpinorPair →ₗ[ℝ]
      FrameFields e.isFrame SpinorPair := LinearMap.mk₂ ℝ
    (fun w v => .mk e.isFrame (fun y => β y (w y) (v y)) (hB w v))
    (fun w w' v => FrameFields.ext' (funext fun y => by simp))
    (fun c w v => FrameFields.ext' (funext fun y => by simp))
    (fun w v v' => FrameFields.ext' (funext fun y => by simp))
    (fun c w v => FrameFields.ext' (funext fun y => by simp))
  refine ⟨B, fun w => LinearMap.ext fun v => FrameFields.ext' (funext fun y => ?_), fun n hn2 => ?_⟩
  · have hs : ∀ (x : MonopoleFloer.Field Y) (p : SpinorPair), sliceTerm u x e.isFrame y p =
        tripleValue (SeibergWitten.linearizationSymbol e.isFrame u y 0 0 (valueTriple p, 0)) +
          tripleValue (linearizationCross (direction e.isFrame u y) ((2 : ℝ) • x.2 y, x.1 y)
            (valueTriple p)) := fun x p => by
      rw [← map_add]
      exact congrArg tripleValue
        (SeibergWitten.linearizationSymbol_eq_add_cross e.isFrame u y _ _ _)
    have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
    have h1 := congrFun (coe_sliceOperator_zero hn (isSmoothExtended_symm w.contMDiff).2 v) y
    have h2 := congrFun (coe_sliceOperator_zero hn h0 v) y
    rw [systemApply, hs] at h1 h2
    have h3 : (pairTerm hn isSmoothMap_zero w v) y =
        sliceOperator hn isSmoothMap_zero (isSmoothExtended_symm w.contMDiff).2 v y -
          sliceOperator hn isSmoothMap_zero h0 v y := (sub_eq_add_neg _ _).symm
    have h4 : linearizationCross (direction e.isFrame u y)
        ((2 : ℝ) • (0 : MonopoleFloer.Field Y).2 y, (0 : MonopoleFloer.Field Y).1 y) = 0 := by
      rw [show ((2 : ℝ) • (0 : MonopoleFloer.Field Y).2 y, (0 : MonopoleFloer.Field Y).1 y) =
        (0 : ℍ[ℝ] × (Fin 3 → ℝ)) from Prod.ext (smul_zero _) rfl, map_zero]
    rw [h3, h1, h2, h4, zero_apply, map_zero, add_zero, add_sub_add_left_eq_sub,
      add_sub_cancel_left]
    exact hβ' _ _ _
  · obtain ⟨K, hK0, hK⟩ := exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin
      (ContinuousLinearMap.id ℝ (SpinorPair →L[ℝ] SpinorPair)) n hn2
    obtain ⟨M, hM0, hM⟩ := exists_jetNorm_clm_le e.isFrame n hβ
    have h := isJetScale_freeOperator hu hu0 hn hT
    obtain ⟨N, hN⟩ := h.exists_norm_embed_le n
    obtain ⟨R, hR⟩ := h.exists_jetNorm_le n
    refine ⟨|N| * (K * (M * |R| * |R|)), fun w v => ?_⟩
    have hj : ∀ w : FrameFields e.isFrame SpinorPair,
        jetNorm e.toFun n ⇑w ≤ |R| * ‖(hT.shiftEquiv ^ n) w‖ := fun w => by
      rw [← hT.norm_embed]
      exact (hR w).trans (mul_le_mul_of_nonneg_right (le_abs_self R) (norm_nonneg _))
    have h0 : ∀ w : FrameFields e.isFrame SpinorPair, 0 ≤ jetNorm e.toFun n ⇑w := fun w =>
      jetNorm_nonneg _ _
    have h1 : jetNorm e.toFun n ⇑(B w v) ≤ K * (M * jetNorm e.toFun n ⇑w * jetNorm e.toFun n ⇑v) :=
      (hK _ (hβ.clm_apply w.contMDiff) _ v.contMDiff).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hM _ w.contMDiff) (h0 v)) hK0)
    rw [← hT.norm_embed]
    calc ‖hT.embed n (B w v)‖ ≤ |N| * jetNorm e.toFun n ⇑(B w v) :=
          (hN _).trans (mul_le_mul_of_nonneg_right (le_abs_self N) (h0 _))
      _ ≤ |N| * (K * (M * (|R| * ‖(hT.shiftEquiv ^ n) w‖) * (|R| * ‖(hT.shiftEquiv ^ n) v‖))) := by
          refine mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left ?_ hK0))
            (abs_nonneg N)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hj w) hM0) (hj v) (h0 v) (by positivity)
      _ = _ := by ring

/-- **The extended Hessian depends smoothly on the pair** in every order from the second on. -/
theorem isSmoothTerm_pairTerm (hq : IsTame e.isFrame u q)
    (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) :
    IsSmoothTerm hT (pairTerm hn hq.isSmoothMap) where
  isSymmetric w := by
    obtain ⟨L, hL⟩ := exists_isGradientOf_gradient hu hu0 hq
    exact (isSymmetric_sliceOperator hn _ _ hL).add hT.isSymmetric
  exists_lift n hn2 := by
    obtain ⟨B, hB, hBn⟩ := exists_isScaleBounded_pairTerm hu hu0 hn hT
    obtain ⟨Λ, hΛ, h⟩ := exists_contDiff_perturbationOperator (isJetScale_freeOperator hu hu0 hn hT)
      hq hn2
    refine ⟨fun w => SolvableOperator.scaleMap₂ (hBn n hn2) w + Λ w,
      (SolvableOperator.scaleMap₂ (hBn n hn2)).contDiff.add hΛ, fun w v => ?_⟩
    rw [add_apply, SolvableOperator.scaleMap₂_embed, h, ← map_add, hB, pairTerm, pairTerm,
      sliceOperator_eq_add hn hq.isSmoothMap, ← LinearMap.add_apply, add_right_comm]

end Closed

end FurtherProofs.MonopoleKnot

/-
Bootstrapping for the gauge given by eigenfunctions of the twisted Dirac operator.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.FurtherTheory.EmptyLink.TwistedEigenfunctions

/-!
# Bootstrapping in the gauge of eigenfunctions

On a closed framed three-manifold let `C` be a quaternionic one-form and `φ a` finitely many
quaternionic functions with sum `1` which solve `∑ i, uᵢ (e i φ - φ Cᵢ + ½ (div e i) φ) = μ a φ`.
If the curvature of `C` is as regular as `C`, all of them are of every class `L²_m`: the sum of
the equations expresses `∑ i, uᵢ Cᵢ` by the functions, and with the curvature this gives an elliptic
equation for each component of `C`.

* `FurtherTheory.EmptyLink.memFrameL2Sobolev_of_system`: the regularity.
-/

open Set MeasureTheory Module Manifold Manifold.FrameHodge InstantonFloer.Closed
open FurtherProofs.PropertyP
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherTheory.EmptyLink

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {k : ℕ}

/-- A continuously differentiable function is as regular as the elliptic expression in its
derivatives and one derivative more. -/
theorem memFrameL2Sobolev_succ_of_sum_deriv {m : ℕ} {f h : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 f) (hh : MemFrameL2Sobolev e.isFrame m h)
    (hfh : ∀ᵐ x ∂frameVolume e.toFun, ∑ i, unitMul i (e.deriv i f x) = h x) :
    MemFrameL2Sobolev e.isFrame (m + 1) f := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have hf2 : MemLp f 2 (frameVolume e.toFun) :=
    hf.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact memFrameL2Sobolev_succ_of_isWeakSolution inner_unitMul unitMul_comp hf2 hh
    ((isWeakSolution_of_isWeakFrameDeriv unitMul (hf2.locallyIntegrable one_le_two) fun i =>
      isWeakFrameDeriv_frameDeriv e.isFrame i hf).congr (ae_eq_refl _) hfh)

omit [T2Space M] [CompactSpace M] in
/-- The curvature of a quaternionic one-form on two fields of the frame is as regular as the dual
of the curvature. -/
theorem memFrameL2Sobolev_curvature {m : ℕ} {C : Form M}
    (hKm : ∀ i, MemFrameL2Sobolev e.isFrame m (starCurvature e C i)) (i j : Fin 3) :
    MemFrameL2Sobolev e.isFrame m fun x => e.deriv i (C j) x - e.deriv j (C i) x -
      ∑ l, structureFunction e.isFrame i j l x • C l x + ⁅C i x, C j x⁆ := by
  set K : Fin 3 → Fin 3 → M → ℍ[ℝ] := fun i j x => e.deriv i (C j) x - e.deriv j (C i) x -
    ∑ l, structureFunction e.isFrame i j l x • C l x + ⁅C i x, C j x⁆
  have hanti : ∀ i j x, K i j x = (-1 : ℝ) • K j i x := fun i j x => by
    have hs : ∀ l, structureFunction e.isFrame i j l x = -structureFunction e.isFrame j i l x :=
      fun l => by
        simp only [structureFunction]
        rw [VectorField.mlieBracket_swap_apply, map_neg]
    simp only [K, hs, neg_smul, Finset.sum_neg_distrib, one_smul, Ring.lie_def]
    abel
  have hself : ∀ i, K i i = fun _ => 0 := fun i => funext fun x => by
    have h1 := hanti i i x
    rw [neg_one_smul, eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h1
    exact (smul_eq_zero.1 h1).resolve_left two_ne_zero
  have hneg : ∀ i, MemFrameL2Sobolev e.isFrame m (K (i + 2) (i + 1)) := fun i =>
    ((hKm i).const_smul (-1)).congr_ae (ae_of_all _ fun x => (hanti _ _ x).symm)
  have h0 : MemFrameL2Sobolev e.isFrame m fun _ : M => (0 : ℍ[ℝ]) := memFrameL2Sobolev_zero _ m
  show MemFrameL2Sobolev e.isFrame m (K i j)
  fin_cases i <;> fin_cases j
  exacts [hself 0 ▸ h0, hKm 2, hneg 1, hneg 2, hself 1 ▸ h0, hKm 0, hKm 1, hneg 0, hself 2 ▸ h0]

/-- **One step of the bootstrapping.** -/
theorem memFrameL2Sobolev_succ_of_system {n m : ℕ} (hm : 3 ≤ m) {C : Form M} {φ : Fin n → M → ℍ[ℝ]}
    {μ : Fin n → ℝ} (hC : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 (C i))
    (hφ : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 (φ a))
    (h : ∀ a x, twistedDiracAt e.isFrame C x (φ a x, fun i => e.deriv i (φ a) x) = μ a • φ a x)
    (h1 : ∀ x, ∑ a, φ a x = 1) (hCm : ∀ i, MemFrameL2Sobolev e.isFrame m (C i))
    (hφm : ∀ a, MemFrameL2Sobolev e.isFrame m (φ a))
    (hKm : ∀ i, MemFrameL2Sobolev e.isFrame m (starCurvature e C i)) :
    (∀ i, MemFrameL2Sobolev e.isFrame (m + 1) (C i)) ∧
      ∀ a, MemFrameL2Sobolev e.isFrame (m + 1) (φ a) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hdiv : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (frameDivergence e.isFrame i) := fun i =>
    ContMDiff.sum fun j _ => contMDiff_structureFunction e.isFrame j i j
  -- the functions
  have hφ' : ∀ a, MemFrameL2Sobolev e.isFrame (m + 1) (φ a) := fun a => by
    refine memFrameL2Sobolev_succ_of_sum_deriv (hφ a) (((hφm a).const_smul (μ a)).add
      (MemFrameL2Sobolev.sum Finset.univ fun i _ => MemFrameL2Sobolev.clm_comp
        ((memFrameL2Sobolev_mul hE hm le_rfl (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hφm a) (hCm i)).add
          ((hφm a).clm_field
            (A := fun x => (-frameDivergence e.isFrame i x / 2) • ContinuousLinearMap.id ℝ ℍ[ℝ])
            (((hdiv i).neg.div_const 2).smul contMDiff_const))) (unitMul i)))
      (ae_of_all _ fun x => ?_)
    rw [← h a x, twistedDiracAt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_add]
    refine congrArg _ ?_
    simp only [ContinuousLinearMap.mul_apply', _root_.smul_apply, ContinuousLinearMap.id_apply,
      neg_div, neg_smul]
    abel
  refine ⟨fun j => ?_, hφ'⟩
  -- the sum of the equations
  set G : M → ℍ[ℝ] := fun x => ∑ i, unitMul i (C i x)
  have hGφ : ∀ x, G x = ∑ i, unitMul i ((frameDivergence e.isFrame i x / 2) • (1 : ℍ[ℝ])) +
      ∑ a, (-μ a) • φ a x := fun x => by
    have hd : ∀ i, ∑ a, e.deriv i (φ a) x = 0 := fun i => by
      have h2 := frameDeriv_finsetSum e.toFun i Finset.univ (f := φ) (x := x) fun a _ =>
        (hφ a x).mdifferentiableAt one_ne_zero
      rw [funext h1, frameDeriv_fun_const] at h2
      exact h2.symm
    have h3 : ∑ a, twistedDiracAt e.isFrame C x (φ a x, fun i => e.deriv i (φ a) x) =
        ∑ i, unitMul i ((frameDivergence e.isFrame i x / 2) • (1 : ℍ[ℝ])) - G x := by
      simp only [twistedDiracAt]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hd, ← Finset.sum_mul,
        ← Finset.smul_sum, h1, ← map_sub]
      refine congrArg _ ?_
      rw [one_mul]
      abel
    simp only [h, neg_smul, Finset.sum_neg_distrib] at h3 ⊢
    rw [h3]
    abel
  have hG1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 G := ContMDiff.sum fun i _ =>
    (unitMul i).contDiff.comp_contMDiff (hC i)
  have hGm : MemFrameL2Sobolev e.isFrame (m + 1) G := by
    refine ((MemFrameL2Sobolev.sum Finset.univ fun i _ => MemFrameL2Sobolev.clm_comp
      (memFrameL2Sobolev_of_contMDiff e.isFrame _ (((hdiv i).div_const 2).smul
        (contMDiff_const (c := (1 : ℍ[ℝ]))))) (unitMul i)).add
        (MemFrameL2Sobolev.sum Finset.univ fun a _ => (hφ' a).const_smul (-μ a))).congr_ae
          (ae_of_all _ fun x => (hGφ x).symm)
  have hw : ∀ i, IsWeakFrameDeriv e.isFrame i G (e.deriv i G) := fun i =>
    isWeakFrameDeriv_frameDeriv e.isFrame i hG1
  refine memFrameL2Sobolev_succ_of_sum_deriv (hC j) ((hGm.of_isWeakFrameDeriv (hw j)).add
    (MemFrameL2Sobolev.sum Finset.univ fun i _ => MemFrameL2Sobolev.clm_comp
      (((memFrameL2Sobolev_curvature hKm i j).add (MemFrameL2Sobolev.sum Finset.univ fun l _ =>
        (hCm l).clm_field
          (A := fun x => structureFunction e.isFrame i j l x • ContinuousLinearMap.id ℝ ℍ[ℝ])
          ((contMDiff_structureFunction e.isFrame i j l).smul contMDiff_const))).add
        ((memFrameL2Sobolev_mul hE hm le_rfl (ContinuousLinearMap.mul ℝ ℍ[ℝ] -
          (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip) (hCm i) (hCm j)).const_smul (-1))) (unitMul i)))
    (ae_of_all _ fun x => ?_)
  have hdG : e.deriv j G x = ∑ i, unitMul i (e.deriv j (C i) x) :=
    (frameDeriv_finsetSum e.toFun j Finset.univ (f := fun i y => unitMul i (C i y)) fun i _ =>
      ((unitMul i).contDiff.comp_contMDiff (hC i)).mdifferentiableAt one_ne_zero).trans
      (Finset.sum_congr rfl fun i _ => frameDeriv_clm_apply e.toFun j (unitMul i)
        ((hC i x).mdifferentiableAt one_ne_zero))
  rw [hdG, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_add]
  refine congrArg _ ?_
  simp only [_root_.sub_apply, ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply,
    _root_.smul_apply, ContinuousLinearMap.id_apply, neg_one_smul, Ring.lie_def]
  abel

/-- **The bootstrapping.**  If the curvature of the one-form `C` is as regular as `C`, then `C` is
of every class `L²_m`. -/
theorem memFrameL2Sobolev_of_system {n : ℕ} (hk : 3 ≤ k) {C : Form M} {φ : Fin n → M → ℍ[ℝ]}
    {μ : Fin n → ℝ} (hC : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 (C i))
    (hφ : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 (φ a))
    (h : ∀ a x, twistedDiracAt e.isFrame C x (φ a x, fun i => e.deriv i (φ a) x) = μ a • φ a x)
    (h1 : ∀ x, ∑ a, φ a x = 1) (hCk : ∀ i, MemFrameL2Sobolev e.isFrame k (C i))
    (hφk : ∀ a, MemFrameL2Sobolev e.isFrame k (φ a))
    (hK : ∀ m, k ≤ m → (∀ i, MemFrameL2Sobolev e.isFrame m (C i)) →
      ∀ i, MemFrameL2Sobolev e.isFrame m (starCurvature e C i)) (m : ℕ) (i : Fin 3) :
    MemFrameL2Sobolev e.isFrame m (C i) := by
  have H : ∀ l : ℕ, (∀ i, MemFrameL2Sobolev e.isFrame (k + l) (C i)) ∧
      ∀ a, MemFrameL2Sobolev e.isFrame (k + l) (φ a) := by
    intro l
    induction l with
    | zero => exact ⟨hCk, hφk⟩
    | succ l ih =>
      exact memFrameL2Sobolev_succ_of_system (hk.trans (Nat.le_add_right k l)) hC hφ h h1 ih.1 ih.2
        (hK _ (Nat.le_add_right k l) ih.1)
  exact memFrameL2Sobolev_mono (Nat.le_add_left m k) ((H m).1 i)

end FurtherTheory.EmptyLink

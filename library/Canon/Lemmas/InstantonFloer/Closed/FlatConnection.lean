/-
Flat connections in a frame as connections with values in matrices, and the reducible ones on
manifolds with perfect fundamental group.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.Gauge.Holonomy.PerfectGroup
import Canon.Lemmas.Gauge.QuaternionMatrixInverse
import Canon.Lemmas.Manifold.FrameForm
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# Flat connections in a frame

A connection given by its quaternion components in a frame is a connection of `Gauge` with values
in `su(2)`; its curvature on `e (a + 1), e (a + 2)` is the matrix of `starCurvature e A a`.

* `InstantonFloer.Closed.isFlat_gaugeConnection`: a connection with `*F_A = 0` is flat.
* `InstantonFloer.Closed.exists_eq_gaugeTransform_zero`: over a perfect fundamental group a flat
  connection that is not irreducible is gauge equivalent to the trivial connection.
* `InstantonFloer.Closed.exists_eq_gaugeTransform_zero_of_simplyConnected`: over a simply connected
  manifold every flat connection is gauge equivalent to the trivial connection.
-/

open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator
open Set
open Matrix (specialUnitaryGroup)
open Quaternion (toMatrix toMatrixCLM ofMatrixCLM)

set_option maxSynthPendingDepth 3

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The derivative along the frame commutes with a continuous linear map. -/
theorem deriv_clm_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : ℍ[ℝ] →L[ℝ] W)
    {f : M → ℍ[ℝ]} {x : M} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) f x) (a : Fin 3) :
    Manifold.frameDeriv e.toFun a (fun y => L (f y)) x = L (e.deriv a f x) := by
  simp only [OrientedFrame.deriv, Manifold.frameDeriv]
  change mfderiv (𝓡 3) 𝓘(ℝ, W) (L ∘ f) x _ = _
  rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt hf, mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]
  rfl

variable {e} {A : Form M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The matrices of the components of a connection are smooth. -/
theorem IsConnection.contMDiff_toMatrix (hA : IsConnection A) (a : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ fun y => toMatrix (A a y) :=
  toMatrixCLM.contDiff.comp_contMDiff (hA a).1

variable (e) in
/-- The connection with the components `A` in the frame, as a connection of `Gauge` with values in
`su(2)`. -/
def gaugeConnection (hA : IsConnection A) :
    Gauge.Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ) where
  toFun := Manifold.ofFrame e.isFrame fun a y => toMatrix (A a y)
  smooth' := Manifold.isSmoothForm_ofFrame e.isFrame hA.contMDiff_toMatrix
  mem_lieAlgebra' x v := by
    have hv : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    rw [hv, Manifold.ofFrame_apply]
    have hsum : ∑ k, e.isFrame.coeff k x (v 0) • toMatrix (A k x) =
        toMatrix (∑ k, e.isFrame.coeff k x (v 0) • A k x) := by
      simp only [map_sum, map_smul]
    rw [hsum]
    exact Quaternion.toMatrix_mem_lieAlgebra (Finset.sum_induction _ (fun q : ℍ[ℝ] => q.re = 0)
      (fun p q hp hq => by simp [hp, hq]) rfl fun k _ => by simp [(hA k).2 x])

/-- The value of the connection on a field of the frame. -/
@[simp] theorem gaugeConnection_apply_frame (hA : IsConnection A) (a : Fin 3) (x : M) :
    gaugeConnection e hA x ![e.toFun a x] = toMatrix (A a x) :=
  Manifold.ofFrame_apply_frame e.isFrame (fun a y => toMatrix (A a y)) a x

/-- The curvature of the connection is the matrix of `*F_A`. -/
theorem curvature_gaugeConnection (hA : IsConnection A) (a : Fin 3) (x : M) :
    (gaugeConnection e hA).curvature x ![e.toFun (a + 1) x, e.toFun (a + 2) x] =
      toMatrix (starCurvature e A a x) := by
  change Manifold.extDeriv (𝓡 3) (gaugeConnection e hA).toFun x ![_, _] +
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
      (gaugeConnection e hA).toFun (gaugeConnection e hA).toFun x ![_, _] = _
  rw [Manifold.wedgeOne_apply_one]
  change Manifold.extDeriv (𝓡 3) (Manifold.ofFrame e.isFrame fun a y => toMatrix (A a y)) x
    ![_, _] + _ = _
  rw [Manifold.extDeriv_ofFrame_apply e.isFrame hA.contMDiff_toMatrix]
  simp only [gaugeConnection_apply_frame, ContinuousLinearMap.mul_apply']
  have hd : ∀ b c, Manifold.frameDeriv e.toFun b (fun y => toMatrix (A c y)) x =
      toMatrix (e.deriv b (A c) x) := fun b c =>
    deriv_clm_comp e toMatrixCLM (((hA c).1 x).mdifferentiableAt (by simp)) b
  rw [hd, hd]
  simp only [starCurvature, map_add, map_sub, map_sum, map_smul, Ring.lie_def, map_mul]

/-- A two-form vanishing on the cyclic pairs of the frame vanishes. -/
theorem eq_zero_of_forall_frame_pair {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {x : M}
    (F : TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] W)
    (h : ∀ a : Fin 3, F ![e.toFun (a + 1) x, e.toFun (a + 2) x] = 0) : F = 0 := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine (e.isFrame.toBasisAt (mem_univ x)).ext_alternating fun v hv => ?_
  simp only [IsLocalFrameOn.toBasisAt_coe]
  have hswap : ∀ a : Fin 3, F ![e.toFun (a + 2) x, e.toFun (a + 1) x] = 0 := fun a => by
    have h1 := F.toAlternatingMap.map_swap ![e.toFun (a + 1) x, e.toFun (a + 2) x]
      (i := (0 : Fin 2)) (j := 1) (by decide)
    have e1 : (![e.toFun (a + 1) x, e.toFun (a + 2) x] ∘ Equiv.swap (0 : Fin 2) 1) =
        ![e.toFun (a + 2) x, e.toFun (a + 1) x] := by
      funext i
      fin_cases i <;> simp
    rw [e1] at h1
    exact h1.trans (neg_eq_zero.2 (h a))
  have hrw : (fun i => e.toFun (v i) x) = ![e.toFun (v 0) x, e.toFun (v 1) x] := by
    funext i
    fin_cases i <;> rfl
  change F (fun i => e.toFun (v i) x) = 0
  rw [hrw]
  have hne : v 0 ≠ v 1 := fun hh => absurd (hv hh) (by decide)
  obtain ⟨a, ha⟩ : ∃ a : Fin 3,
      (v 0 = a + 1 ∧ v 1 = a + 2) ∨ (v 0 = a + 2 ∧ v 1 = a + 1) := by
    revert hne
    generalize v 0 = p
    generalize v 1 = q
    revert p q
    decide
  rcases ha with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
  exacts [h a, hswap a]

/-- A connection with vanishing `*F_A` is flat. -/
theorem isFlat_gaugeConnection (hA : IsConnection A) (h : starCurvature e A = 0) :
    (gaugeConnection e hA).IsFlat := fun x => eq_zero_of_forall_frame_pair (e := e) _ fun a => by
  rw [curvature_gaugeConnection hA, h]
  exact map_zero toMatrix

/-- A gauge transformation carries the connection of the components `A` to itself when it fixes
`A` in the frame. -/
theorem not_isIrreducible_gaugeConnection [PreconnectedSpace M] (hA : IsConnection A)
    (h : ¬ IsIrreducible e A) : ¬ (gaugeConnection e hA).IsIrreducible := by
  simp only [IsIrreducible, not_forall, not_or] at h
  obtain ⟨g, hg, hfix, hg1, hg2⟩ := h
  have hne : ∀ x, g x ≠ 0 := fun x h0 => by simpa [h0] using hg.2 x
  intro hirr
  let k : Gauge.GaugeTransformation (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ) :=
    { toFun := fun x => toMatrix (g x)
      smooth' := toMatrixCLM.contDiff.comp_contMDiff hg.1
      mem' := fun x => Quaternion.toMatrix_mem_specialUnitaryGroup (hg.2 x)
      isUnit' := fun x => (isUnit_iff_ne_zero.2 (hne x)).map toMatrix
      inverse_mem' := fun x => by
        rw [Quaternion.ringInverse_toMatrix (hne x)]
        exact Quaternion.toMatrix_mem_specialUnitaryGroup (by rw [norm_inv, hg.2, inv_one]) }
  have hk : k.Carries (gaugeConnection e hA) (gaugeConnection e hA) := by
    intro x v
    change gaugeConnection e hA x ![v] = Ring.inverse (toMatrix (g x)) * gaugeConnection e hA x ![v] *
      toMatrix (g x) + Ring.inverse (toMatrix (g x)) *
        NormedSpace.fromTangentSpace (toMatrix (g x))
          (mfderiv (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun y => toMatrix (g y)) x v)
    have hv : v = ∑ a, e.isFrame.coeff a x v • e.toFun a x :=
      (Module.Basis.sum_repr (e.isFrame.toBasisAt (mem_univ x)) v).symm.trans
        (Finset.sum_congr rfl fun a _ => by
          rw [e.isFrame.toBasisAt_coe]
          exact congrArg (· • e.toFun a x)
            (e.isFrame.coeff_apply_of_mem (mem_univ x) (fun _ => v) a).symm)
    conv_rhs => arg 2; arg 2; rw [hv, map_sum]
    change ∑ a, e.isFrame.coeff a x v • toMatrix (A a x) =
      _ * (∑ a, e.isFrame.coeff a x v • toMatrix (A a x)) * _ + _
    simp only [Finset.mul_sum, Finset.sum_mul, map_smul, map_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h0 := congrFun (congrFun hfix a) x
    simp only [gaugeTransform] at h0
    have hd := deriv_clm_comp e toMatrixCLM ((hg.1 x).mdifferentiableAt (by simp)) a
    rw [Quaternion.ringInverse_toMatrix (hne x)]
    conv_lhs => rw [← h0]
    rw [map_add, map_mul, map_mul, map_mul, smul_add]
    simp only [mul_smul_comm, smul_mul_assoc]
    exact congrArg _ (congrArg (_ • ·) (congrArg (_ * ·) hd.symm))
  obtain ⟨hl, hz⟩ := (hirr k).1 hk
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hg1
  have hconst : ∀ x, g x = g x₀ := fun x =>
    Quaternion.toMatrix_injective (hl.apply_eq_of_preconnectedSpace x x₀)
  have hcomm : ∀ q : ℍ[ℝ], ‖q‖ = 1 → g x₀ * q = q * g x₀ := fun q hq =>
    Quaternion.toMatrix_injective (by
      rw [map_mul, map_mul]
      exact hz x₀ _ (Quaternion.toMatrix_mem_specialUnitaryGroup hq))
  obtain ⟨qi, hqi⟩ : ∃ q : ℍ[ℝ], q = ⟨0, 1, 0, 0⟩ := ⟨_, rfl⟩
  have hni : ‖qi‖ = 1 := by
    have := Quaternion.normSq_eq_norm_mul_self qi
    rw [Quaternion.normSq_def', hqi] at this
    simp only at this
    rw [← hqi] at this
    nlinarith [norm_nonneg qi]
  obtain ⟨qj, hqj⟩ : ∃ q : ℍ[ℝ], q = ⟨0, 0, 1, 0⟩ := ⟨_, rfl⟩
  have hnj : ‖qj‖ = 1 := by
    have := Quaternion.normSq_eq_norm_mul_self qj
    rw [Quaternion.normSq_def', hqj] at this
    simp only at this
    rw [← hqj] at this
    nlinarith [norm_nonneg qj]
  have hi := hcomm _ hni
  have hj := hcomm _ hnj
  have c1 := congrArg (fun q : ℍ[ℝ] => q.imJ) hi
  have c2 := congrArg (fun q : ℍ[ℝ] => q.imK) hi
  have c3 := congrArg (fun q : ℍ[ℝ] => q.imK) hj
  simp only [Quaternion.imJ_mul, Quaternion.imK_mul] at c1 c2 c3
  simp [hqi, hqj] at c1 c2 c3
  have hn := Quaternion.normSq_eq_norm_mul_self (g x₀)
  rw [hg.2, Quaternion.normSq_def'] at hn
  have hI : (g x₀).imI = 0 := by linarith
  have hJ : (g x₀).imJ = 0 := by linarith
  have hK : (g x₀).imK = 0 := by linarith
  rw [hI, hJ, hK] at hn
  have hre : (g x₀).re = 1 ∨ (g x₀).re = -1 := sq_eq_one_iff.1 (by linarith)
  rcases hre with hre | hre
  · exact hx₀ (Quaternion.ext _ _ hre hI hJ hK)
  · refine hg2 (funext fun x => (hconst x).trans ?_)
    exact Quaternion.ext _ _ (by simpa using hre) (by simpa using hI) (by simpa using hJ)
      (by simpa using hK)

/-- A flat connection whose connection of `Gauge` is not irreducible is gauge equivalent to the
trivial one over a perfect fundamental group. -/
theorem exists_eq_gaugeTransform_zero_of_gaugeConnection [T2Space M] [CompactSpace M]
    [ConnectedSpace M] {x₀ : M} (hπ : _root_.commutator (FundamentalGroup M x₀) = ⊤)
    (hA : IsConnection A) (hflat : starCurvature e A = 0)
    (hirr : ¬ (gaugeConnection e hA).IsIrreducible) :
    ∃ g ∈ gaugeGroup M, A = gaugeTransform e g 0 := by
  obtain ⟨k, hk⟩ := Gauge.exists_carries_trivial_of_not_isIrreducible hπ
    (isFlat_gaugeConnection hA hflat) hirr
  refine ⟨fun x => ofMatrixCLM (k x), ⟨ofMatrixCLM.contDiff.comp_contMDiff k.smooth', fun x =>
    Quaternion.norm_ofMatrixCLM (k.mem' x)⟩, ?_⟩
  funext a x
  have hne : ofMatrixCLM (k x) ≠ 0 := fun h0 => by
    simpa [h0] using Quaternion.norm_ofMatrixCLM (k.mem' x)
  apply Quaternion.toMatrix_injective
  have h := hk x (e.toFun a x)
  rw [gaugeConnection_apply_frame] at h
  have hfun : (fun y => toMatrix (ofMatrixCLM (k y))) = k.toFun :=
    funext fun y => Quaternion.toMatrix_ofMatrixCLM (k.mem' y)
  have hd := deriv_clm_comp e toMatrixCLM
    ((ofMatrixCLM.contDiff.comp_contMDiff k.smooth' x).mdifferentiableAt (by simp)) a
  refine h.trans ?_
  simp only [gaugeTransform, Pi.zero_apply, mul_zero, zero_mul, zero_add]
  rw [map_mul, ← Quaternion.ringInverse_toMatrix hne, Quaternion.toMatrix_ofMatrixCLM (k.mem' x)]
  have hz : (Gauge.Connection.trivial (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)) x ![e.toFun a x] =
      0 := rfl
  rw [hz, mul_zero, zero_mul, zero_add]
  refine congrArg (Ring.inverse (k x) * ·) (Eq.trans ?_ hd)
  change _ = Manifold.frameDeriv e.toFun a (fun y => toMatrix (ofMatrixCLM (k y))) x
  rw [hfun]
  rfl

/-- **Reducible flat connections are trivial over a perfect fundamental group.** -/
theorem exists_eq_gaugeTransform_zero [T2Space M] [CompactSpace M] [ConnectedSpace M] {x₀ : M}
    (hπ : _root_.commutator (FundamentalGroup M x₀) = ⊤) (hA : IsConnection A)
    (hflat : starCurvature e A = 0) (hirr : ¬ IsIrreducible e A) :
    ∃ g ∈ gaugeGroup M, A = gaugeTransform e g 0 :=
  exists_eq_gaugeTransform_zero_of_gaugeConnection hπ hA hflat
    (not_isIrreducible_gaugeConnection hA hirr)

/-- **Flat connections over a simply connected manifold are trivial.** -/
theorem exists_eq_gaugeTransform_zero_of_simplyConnected [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] (hA : IsConnection A) (hflat : starCurvature e A = 0) :
    ∃ g ∈ gaugeGroup M, A = gaugeTransform e g 0 := by
  obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := M)
  refine exists_eq_gaugeTransform_zero_of_gaugeConnection (x₀ := x₀) ?_ hA hflat fun hirr => ?_
  · exact eq_top_iff.2 fun a _ => by rw [Subsingleton.elim a 1]; exact one_mem _
  · obtain ⟨τ, hτ⟩ := Gauge.exists_isTransport _ (isFlat_gaugeConnection hA hflat)
    obtain ⟨γ, δ, h⟩ := (hτ.isIrreducible_iff (isFlat_gaugeConnection hA hflat) x₀).1 hirr
    exact h (by rw [Subsingleton.elim γ δ])

end InstantonFloer.Closed

end

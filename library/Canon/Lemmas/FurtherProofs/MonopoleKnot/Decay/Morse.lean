/-
Regular monopole functionals without reducible critical points are Morse functionals.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Region

/-!
# Regular functionals are Morse functionals

Over a pair without spinor where the gradient vanishes lie the reducible critical points: the
eigenspinors of the Hessian.  As there are always eigenspinors, a functional without reducible
critical points has no such zeros.

## Main results

* `SpectralFlow.RegularOperator.exists_eigenvector`: eigenvectors in invariant summands.
* `FurtherProofs.MonopoleKnot.exists_eigenspinor`: eigenspinors of the Hessian.
* `FurtherProofs.MonopoleKnot.IsStationary.isMonopole`: without reducible critical points all
  zeros of the gradient are monopoles.
* `FurtherProofs.MonopoleKnot.isMorse_of_isIrreducible`: regular functionals without reducible
  critical points are Morse functionals.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module MonopoleFloer SeibergWitten
open FarTopology.InstantonClosed (FrameFields)
open Manifold.FrameHodge (frameDeriv_constant)

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- A regular operator has an eigenvector in each invariant summand that is not zero. -/
theorem RegularOperator.exists_eigenvector {T : End ℝ S} (hT : RegularOperator T)
    {P : Submodule ℝ S} (hP : ∀ v ∈ P, T v ∈ P) (hsum : ∀ v, ∃ p ∈ P, v - p ∈ Pᗮ) (hne : P ≠ ⊥) :
    ∃ (μ : ℝ), ∃ v ∈ P, ‖v‖ = 1 ∧ T v = μ • v := by
  suffices ∃ (μ : ℝ), ∃ v ∈ P, v ≠ 0 ∧ T v = μ • v from
    let ⟨μ, v, hv, hv0, h⟩ := this
    ⟨μ, ‖v‖⁻¹ • v, P.smul_mem _ hv, norm_smul_inv_norm hv0, by rw [map_smul, h, smul_comm]⟩
  by_contra! h
  obtain ⟨v, hv, hv0⟩ := P.ne_bot_iff.1 hne
  have key (μ : ℝ) (u : S) (hu : T u = μ • u) : u ∈ Pᗮ := by
    obtain ⟨p, hp, hup⟩ := hsum u
    have h1 : T p = μ • p := by
      have h2 : T p - μ • p = -(T (u - p) - μ • (u - p)) := by
        rw [map_sub, smul_sub, hu]
        abel
      have h3 : T p - μ • p ∈ P := P.sub_mem (hP p hp) (P.smul_mem μ hp)
      have h4 : ⟪T p - μ • p, T p - μ • p⟫ = 0 := by
        nth_rewrite 1 [h2]
        rw [inner_neg_left, inner_sub_left, hT.isSymmetric, real_inner_smul_left,
          ← real_inner_smul_right, ← inner_sub_right, real_inner_comm,
          hup _ (P.sub_mem (hP _ h3) (P.smul_mem μ h3)), neg_zero]
      exact sub_eq_zero.1 (inner_self_eq_zero.1 h4)
    by_cases hp0 : p = 0
    · rwa [hp0, sub_zero] at hup
    · exact absurd h1 (h μ p hp hp0)
  obtain ⟨m, hm, -, hmv⟩ := hT.exists_lt_norm_sub_of_orthogonal 0 (‖T v‖ / ‖v‖)
  have h1 := hmv v (Submodule.orthogonal_le (iSup₂_le fun μ _ u hu =>
    key μ u (mem_eigenspace_toPMap_iff.1 hu)) (P.le_orthogonal_orthogonal hv))
  rw [zero_smul, sub_zero] at h1
  exact ((div_lt_iff₀ (norm_pos_iff.2 hv0)).1 hm).not_ge h1

end SpectralFlow

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hx2 : x.2 = 0)
include hu hu0 hq hx hx2

/-- At a pair without spinor the gradient has no derivative along spinors in its form. -/
theorem fst_fieldDerivative_gradient {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
    (fieldDerivative (gradient he u q) ![((0, φ) : MonopoleFloer.Field Y)] x).1 = 0 := by
  have hn := contMDiff_direction he u hu hu0
  have hg : (fun _ => -1 : Y → ℂ) ∈ gaugeGroup Y := ⟨contMDiff_const, fun _ => by simp⟩
  funext y
  set f := fun s : ℝ => (gradient he u q (x + s • ((0, φ) : MonopoleFloer.Field Y))).1 y
  have hf : (fun s => f (-s)) = f := by
    funext s
    have h1 : IsSmoothField (x + s • ((0, φ) : MonopoleFloer.Field Y)) :=
      isSmoothField_slice (isSmoothFamily_add_smul hx ⟨contMDiff_const, hφ⟩) s
    have h2 := gradient_gaugeField_of_equivariant hu0 hn hg h1
      (apply_gaugeField_of_isTame hq hu0 hn hg h1)
    have h3 : gaugeField he u (fun _ => -1) (x + s • ((0, φ) : MonopoleFloer.Field Y)) =
        x + (-s) • ((0, φ) : MonopoleFloer.Field Y) := by
      refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
      · simp [gaugeField, frameDeriv_constant]
      · simp [gaugeField, hx2, spinorSMul]
    rw [h3] at h2
    exact congrFun (congrArg Prod.fst h2) y
  have h := deriv_comp_neg f 0
  rw [hf, neg_zero] at h
  exact self_eq_neg.1 h

/-- At a pair without spinor the extended Hessian carries spinors to spinors. -/
theorem pairHessian_spinor {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
    pairHessian he u q x (0, (0, φ)) = (0, (0, (fieldDerivative (gradient he u q)
      ![((0, φ) : MonopoleFloer.Field Y)] x).2)) := by
  have h (i : Fin 3) (y : Y) : frameDeriv e i (0 : Y → ℝ) y = 0 := frameDeriv_constant 0 i y
  refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun i => ?_)
    (funext fun y => ?_))
  · simp [pairHessian, orbitAdjoint, hx2, spinorSMul, frameDeriv_constant]
  · have h1 := congrFun (congrFun (fst_fieldDerivative_gradient hu hu0 hq hx hx2 hφ) y) i
    simp [pairHessian, orbitDirection, h, h1]
  · simp [pairHessian, orbitDirection]

/-- **Eigenspinors** of the Hessian at a pair without spinor. -/
theorem exists_eigenspinor [Nonempty Y] : ∃ (μ : ℝ) (φ : Y → ℍ[ℝ]),
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ ∧ ∫ y, ‖φ y‖ ^ 2 ∂frameVolume e = 1 ∧
      (fieldDerivative (gradient he u q) ![((0, φ) : MonopoleFloer.Field Y)] x).2 = μ • φ := by
  have hn := contMDiff_direction he u hu hu0
  have hT := solvableOperator_sliceOperator hq.smooth hx hq hu hu0 hn
  let P : Submodule ℝ (FrameFields he SpinorPair) :=
    { carrier := {v | ∀ y, (v y).fst = 0}
      add_mem' := fun hv hw y => by simp [FrameFields.coe_add, hv y, hw y]
      zero_mem' := fun y => by simp [FrameFields.coe_zero]
      smul_mem' := fun c v hv y => by simp [FrameFields.coe_smul, hv y] }
  have hP (v : FrameFields he SpinorPair) : v ∈ P ↔ ∀ y, (v y).fst = 0 := Iff.rfl
  have hsmooth (v : FrameFields he SpinorPair) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (v y).snd :=
    (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp v.contMDiff
  have hval {v : FrameFields he SpinorPair} (hv : v ∈ P) (y : Y) :
      sliceOperator hn hq.smooth hx v y = WithLp.toLp 2 (0, (fieldDerivative (gradient he u q)
        ![((0, fun y => (v y).snd) : MonopoleFloer.Field Y)] x).2 y) := by
    have h : extendedSection.symm ⇑v = (0, (0, fun y => (v y).snd)) := by
      refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_) rfl)
      · simp [extendedSection, hv y]
      · fin_cases k <;> simp [extendedSection, hv y]
    have h0 : imQ 0 = 0 := by simpa using imQ_smul 0 0
    have h1 := congrFun (coe_sliceOperator hn hq.smooth hx v) y
    rw [h, pairHessian_spinor hu hu0 hq hx hx2 (hsmooth v), extendedSection_apply] at h1
    exact h1.trans (by simp [h0])
  have hsum (v : FrameFields he SpinorPair) : ∃ p ∈ P, v - p ∈ Pᗮ := by
    refine ⟨.mk he (fun y => WithLp.toLp 2 (0, (v y).snd)) ((WithLp.prodContinuousLinearEquiv 2 ℝ
      ℍ[ℝ] ℍ[ℝ]).symm.contDiff.contMDiff.comp (contMDiff_const.prodMk_space (hsmooth v))),
        fun _ => rfl, fun w hw => ?_⟩
    rw [FrameFields.inner_def]
    refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans (integral_zero _ _)
    have h : ⟪w y, v y - WithLp.toLp 2 (0, (v y).snd)⟫ = 0 := by
      simp [WithLp.prod_inner_apply, hw y]
    exact h
  have hne : P ≠ ⊥ := by
    refine P.ne_bot_iff.2 ⟨.mk he (fun _ => WithLp.toLp 2 (0, 1)) contMDiff_const,
      fun _ => rfl, fun h => ?_⟩
    have h1 := congrArg (fun v : FrameFields he SpinorPair => (v (Classical.arbitrary Y)).snd) h
    simp at h1
  obtain ⟨μ, v, hv, hv0, hμ⟩ := hT.toRegularOperator.exists_eigenvector
    (fun v hv => (hP _).2 fun y => congrArg WithLp.fst (hval hv y)) hsum hne
  refine ⟨μ, fun y => (v y).snd, hsmooth v, ?_, funext fun y => ?_⟩
  · refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
      ((FrameFields.inner_def v v).symm.trans (by rw [real_inner_self_eq_norm_sq, hv0, one_pow]))
    have h : ⟪v y, v y⟫ = ‖(v y).snd‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq, WithLp.prod_norm_sq_eq_of_L2, hv y, norm_zero, sq, zero_mul,
        zero_add]
    exact h.symm
  · have h1 := hval hv y
    rw [hμ] at h1
    exact (congrArg WithLp.snd h1).symm

omit hu hu0 in
/-- At a pair without spinor the gradient on the blow-up is the Hessian on spinors. -/
theorem spinorGradient_eq_fieldDerivative {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
    spinorGradient he u q ⟨x.1, 0, φ⟩ =
      (fieldDerivative (gradient he u q) ![((0, φ) : MonopoleFloer.Field Y)] x).2 := by
  funext y
  have h0 (s : ℝ) : x + s • ((0, φ) : MonopoleFloer.Field Y) = (x.1, s • φ) :=
    Prod.ext (by simp) (by simp [hx2])
  have h1 := (hasDerivAt_timeDeriv (IsSmoothMap.isSmoothFamily hq.smooth (isSmoothFamily_add_smul hx
    (⟨contMDiff_const, hφ⟩ : IsSmoothField ((0, φ) : MonopoleFloer.Field Y)))) 0 y).2
  have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const (diracOperator he u x.1 φ y)).add h1
  simp only [h0] at h1 h2
  have h3 := h2.congr_of_eventuallyEq (f₁ := fun s : ℝ =>
    (gradient he u q (x + s • ((0, φ) : MonopoleFloer.Field Y))).2 y) (Filter.Eventually.of_forall
      fun s => by
        beta_reduce
        rw [h0]
        simp [MonopoleFloer.gradient, diracOperator_smul _ _ hφ])
  refine Eq.trans ?_ h3.deriv.symm
  simp [spinorGradient, blownPerturbation, h1.deriv]

omit hx hx2 in
/-- **Without reducible critical points all zeros of the gradient are monopoles.** -/
theorem IsStationary.isMonopole [Nonempty Y] (h : MonopoleKnot.IsIrreducible he u q)
    (hx : IsStationary he u q x) : IsMonopole he u q x := by
  obtain ⟨hx, h0⟩ := hx
  by_cases hx2 : x.2 = 0
  · obtain ⟨μ, φ, hφ, hφ1, hμ⟩ := exists_eigenspinor hu hu0 hq hx hx2
    have h1 := (spinorGradient_eq_fieldDerivative hq hx hx2 hφ).trans hμ
    have h2 : rate he u q ⟨x.1, 0, φ⟩ = μ := by
      simp [rate, h1, real_inner_smul_right, integral_const_mul, hφ1]
    have h3 : BlownUp.blowDown ⟨x.1, 0, φ⟩ = x := Prod.ext rfl (by simp [BlownUp.blowDown, hx2])
    refine absurd rfl (h ⟨x.1, 0, φ⟩ ⟨⟨⟨hx.1, hφ⟩, le_rfl, hφ1⟩, Prod.ext ?_ (Prod.ext ?_ ?_)⟩)
    · exact (congrArg (fun z => (MonopoleFloer.gradient he u q z).1) h3).trans
        (congrArg Prod.fst h0)
    · simp [blownGradient]
    · funext y
      simp [blownGradient, h1, h2]
  · exact ⟨⟨hx, h0⟩, hx2⟩

omit hx hx2 in
/-- **Regular functionals without reducible critical points are Morse functionals.** -/
theorem isMorse_of_isIrreducible [ConnectedSpace Y] (h : MonopoleKnot.IsIrreducible he u q)
    (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) : IsMorse he u q univ :=
  ⟨isRegion_univ, fun _ _ hx => (hx.isMonopole hu hu0 hq h).isMorseAt hu hu0 hq
    (hN _ (hx.isMonopole hu hu0 hq h).isCriticalPoint)⟩

end FurtherProofs.MonopoleKnot

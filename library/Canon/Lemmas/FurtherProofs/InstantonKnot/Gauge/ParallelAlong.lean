/-
Parallel frames of a bundle of quaternion algebras along curves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.IsomorphicSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Frame

/-!
# Parallel frames along curves

A frame along a curve is parallel for a connection if the form of the connection in the frame
vanishes.  Maps of bundles carry parallel frames to parallel frames, and two parallel frames along
one curve differ by a constant.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFormAt.map`: connections in frames under maps of
  bundles.
* `FurtherProofs.InstantonKnot.QuaternionBundle.apply_eq_of_isFormAt`: parallel frames which are
  related at one time.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **Connections in frames** under maps of bundles. -/
theorem IsFormAt.map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I' ∞ N] {T' : MetricFrame I' N n} {F' : QuaternionBundle T'}
    {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : N → Matrix (Fin n) (Fin n) ℝ}
    {b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : F'.IsBundleMap F j U B b) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {φ : P → N} {V : P → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {z : P}
    {L : P →L[ℝ] ℍ[ℝ]} (hj : φ z ∈ j.source) (hφ : MDifferentiableAt 𝓘(ℝ, P) I' φ z)
    (hV : F'.IsFormAt (fun y => formMap (B y) (U y).symm (A (j y)) + b y) φ V z L) :
    F.IsFormAt A (j ∘ φ) (fun s => (V s).trans (U (φ s))) z L where
  re_eq_zero := hV.re_eq_zero
  exists_hasFDerivAt {f} hf := by
    have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (F'.readMap F.toMetricBundle j U (T.index (j (φ z))) (T'.index (φ z)) (φ z)) :=
        contDiffAt_map_inverse _
    have h2 : F'.IsDiffAt (fun y => (U y).symm (f (j y))) (φ z) := by
      refine (((h1.comp_contMDiffAt (h.isCovered _ _ _ hj (T.mem_source_index _)
        (T'.mem_source_index _))).mdifferentiableAt (by simp)).clm_apply
          (MDifferentiableAt.comp _ hf ((h.contMDiffAt hj).mdifferentiableAt
            (by simp)))).congr_of_eventuallyEq (.of_forall fun y => ?_)
      simp [MetricBundle.readMap, MetricBundle.read, ContinuousLinearMap.inverse_equiv]
    obtain ⟨D, hD, h3⟩ := hV.exists_hasFDerivAt h2
    refine ⟨D, hD, fun w => (h3 w).trans ?_⟩
    rw [covAlong, h.covForm_eq hj hf, h.value_formMap hj, covAlong, mfderiv_comp z
      ((h.contMDiffAt hj).mdifferentiableAt (by simp)) hφ]
    rfl

variable {c : ℝ → M} {V V' : ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {t : ℝ}

/-- **Parallel frames** in terms of sections along the curve. -/
theorem isFormAt_zero_iff : F.IsFormAt A c V t 0 ↔ ∀ f : M → ℍ[ℝ], F.IsDiffAt f (c t) →
    HasDerivAt (fun s => (V s).symm (f (c s))) ((V t).symm (F.covAlong A f c t 1)) t := by
  refine ⟨fun h f hf => ?_, fun h => ⟨fun _ => rfl, fun {f} hf => ⟨_, (h f hf).hasFDerivAt,
    fun w => ?_⟩⟩⟩
  · obtain ⟨D, hD, h1⟩ := h.exists_hasFDerivAt hf
    have h2 := h1 1
    rw [zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_zero, add_zero] at h2
    exact h2 ▸ hD.hasDerivAt
  · have h2 : mfderiv 𝓘(ℝ, ℝ) I c t w = w • mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ) :=
      (congrArg (mfderiv 𝓘(ℝ, ℝ) I c t) (mul_one w).symm).trans
        (map_smul (mfderiv 𝓘(ℝ, ℝ) I c t) w _)
    rw [zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_zero, add_zero, covAlong, covAlong, h2,
      map_smul, map_smul]
    simp

/-- Two parallel frames differ by a constant near each time. -/
private theorem hasDerivAt_symm_apply (h : F.IsFormAt A c V t 0) (h' : F.IsFormAt A c V' t 0)
    (u : ℍ[ℝ]) : HasDerivAt (fun s => (V' s).symm (V s u)) 0 t := by
  set k := T.index (c t)
  let b := stdOrthonormalBasis ℝ ℍ[ℝ]
  let f l (x : M) : ℍ[ℝ] := (F.turn k x).symm (b l)
  have hf l : F.IsDiffAt (f l) (c t) :=
    (MetricBundle.isDiffAt_iff (T.mem_source_index _)).2 ((mdifferentiableAt_const
      (c := b l)).congr_of_eventuallyEq (.of_forall fun x => (F.turn k x).apply_symm_apply (b l)))
  have h1 (s : ℝ) : V s u = ∑ l, ⟪(V s).symm (f l (c s)), u⟫ • f l (c s) := by
    refine (F.turn k (c s)).injective ?_
    rw [map_sum]
    conv_lhs => rw [← b.sum_repr (F.turn k (c s) (V s u))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply,
      ← (F.turn k (c s)).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
      ← (V s).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
  have h2 {W : ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hW : F.IsFormAt A c W t 0) :
      HasDerivAt (fun s => (W s).symm (V s u)) ((W t).symm (∑ l, (⟪(V t).symm (f l (c t)), u⟫ •
        F.covAlong A (f l) c t 1 + ⟪(V t).symm (F.covAlong A (f l) c t 1), u⟫ • f l (c t)))) t := by
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun l _ => ((isFormAt_zero_iff.1 h _ (hf l)).inner
      ℝ (hasDerivAt_const t u)).smul (isFormAt_zero_iff.1 hW _ (hf l))).congr_of_eventuallyEq
        (.of_forall fun s => ?_) |>.congr_deriv ?_
    · beta_reduce
      conv_lhs => rw [h1]
      simp only [map_sum, map_smul]
      rfl
    · simp only [map_sum, map_add, map_smul, inner_zero_right, zero_add]
  have h3 := (h2 h).unique ((hasDerivAt_const t u).congr_of_eventuallyEq
    (.of_forall fun s => (V s).symm_apply_apply u))
  rw [LinearIsometryEquiv.map_eq_zero_iff] at h3
  have h4 := h2 h'
  rwa [h3, map_zero] at h4

/-- **Two parallel frames** which are related at one time are related at all times. -/
theorem apply_eq_of_isFormAt {a b : ℝ} (h : ∀ t ∈ Icc a b, F.IsFormAt A c V t 0)
    (h' : ∀ t ∈ Icc a b, F.IsFormAt A c V' t 0) {σ : ℍ[ℝ] → ℍ[ℝ]} (h0 : ∀ u, V a u = V' a (σ u))
    (ht : t ∈ Icc a b) (u : ℍ[ℝ]) : V t u = V' t (σ u) := by
  have h1 (s) (hs : s ∈ Icc a b) := hasDerivAt_symm_apply (h s hs) (h' s hs) u
  have h2 := constant_of_has_deriv_right_zero
    (fun s hs => (h1 s hs).continuousAt.continuousWithinAt)
      (fun s hs => (h1 s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht
  rwa [h0, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_eq] at h2

end FurtherProofs.InstantonKnot.QuaternionBundle

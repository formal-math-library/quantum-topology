/-
The equations of holomorphic sections of a line bundle on its circle bundle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Frames.FieldSum
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Chart
import Canon.Lemmas.FurtherTheory.Faithful.Operator.HamiltonianFrame

/-!
# The equations of holomorphic sections

Let `P` be a circle bundle with a connection over a manifold with a symplectic form and complex
structures.  In a Hamiltonian frame the functions on `P` that are holomorphic sections of the `k`-th
power of the line bundle are the solutions of finitely many equations of first order, whose
principal symbols have no common zero.

## Main results

* `FurtherTheory.Faithful.IsHamiltonianFrame.exists_lift_covDeriv`: the part of type `(0, 1)` of the
  covariant derivative.
* `FurtherTheory.Faithful.IsHamiltonianFrame.isComplexLinearOver_iff`: the equations.
-/

open Module Set QuantumRep.SUn Disproofs
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {m n : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  [IsManifold (𝓡 n) ∞ P] {ι : Type*} [Fintype ι] {r : ℝ → P → P} {π : P → M}
  {θ : Π p : P, TangentSpace (𝓡 n) p →L[ℝ] ℝ}
  {Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {H : ι → M → ℝ}
  {X Y : ι → M → EuclideanSpace ℝ (Fin m)} {W : ι → Π p : P, TangentSpace (𝓡 n) p}

/-- The coefficients of the vectors `Y i + √-1 J Y i` of type `(0, 1)` in the fields of a
Hamiltonian frame. -/
def dbarCoeff (Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (Y : ι → M → EuclideanSpace ℝ (Fin m))
    (J : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (i j : ι) (x : M) : ℂ :=
  Ω x (Y i x) (Y j x) + Complex.I * Ω x (J x (Y i x)) (Y j x)

namespace IsHamiltonianFrame

variable (hF : IsHamiltonianFrame π θ Ω H X Y W)

include hF

/-- The horizontal lift of a tangent vector of the base, as a linear map. -/
theorem exists_lift (hnd : ∀ x v, (∀ w, Ω x v w = 0) → v = 0) (p : P)
    {w : ι → EuclideanSpace ℝ (Fin n)} (hw : ∀ j, w j = W j p) :
    ∃ L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ v, L v = ∑ j, Ω (π p) v (Y j (π p)) • w j) ∧
      ∀ v, rawDeriv (𝓡 n) (𝓡 m) π p (L v) = v ∧ rawForm θ p (L v) = 0 := by
  have hwX : ∀ j, rawDeriv (𝓡 n) (𝓡 m) π p (w j) = X j (π p) := fun j =>
    (congrArg (rawDeriv (𝓡 n) (𝓡 m) π p) (hw j)).trans (hF.proj_lift j p)
  have hwθ : ∀ j, rawForm θ p (w j) = 0 := fun j =>
    (congrArg (rawForm θ p) (hw j)).trans (hF.form_lift j p)
  refine ⟨∑ j, ((Ω (π p)).flip (Y j (π p))).toLinearMap.smulRight (w j), fun v => by simp,
    fun v => ⟨?_, ?_⟩⟩
  · refine Eq.trans ?_ (hF.sum_form_smul (hnd (π p)) v)
    simp [hwX]
  · simp [hwθ]

omit [IsManifold (𝓡 m) ∞ M] [Fintype ι] hF in
/-- A vector of the total space is the sum of a horizontal lift and a vertical vector. -/
theorem eq_lift_add (hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ) (hn : n = m + 1)
    {p : P} {L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hL : ∀ v, rawDeriv (𝓡 n) (𝓡 m) π p (L v) = v ∧ rawForm θ p (L v) = 0)
    {R : EuclideanSpace ℝ (Fin n)} (hR : rawDeriv (𝓡 n) (𝓡 m) π p R = 0) (hθ : rawForm θ p R = 1)
    (w : EuclideanSpace ℝ (Fin n)) :
    w = L (rawDeriv (𝓡 n) (𝓡 m) π p w) + rawForm θ p w • R := by
  refine sub_eq_zero.1 (hc.eq_zero (by simp [hn]) (p := p) ?_ ?_)
  · rw [map_sub, map_add, map_smul, (hL _).1, hR, smul_zero, add_zero, sub_self]
  · show rawForm θ p _ = 0
    rw [map_sub, map_add, map_smul, (hL _).2, hθ, zero_add, smul_eq_mul, mul_one, sub_self]

/-- The vertical field on which the connection form is one is smooth. -/
theorem exists_verticalField [T2Space P]
    (hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ) (hn : n = m + 1) :
    ∃ R : Π p : P, TangentSpace (𝓡 n) p,
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun p => (⟨p, R p⟩ : TangentBundle (𝓡 n) P)) ∧
        ∀ p, rawDeriv (𝓡 n) (𝓡 m) π p (R p) = 0 ∧ rawForm θ p (R p) = 1 := by
  choose R hR using hc.exists_vertical
  refine ⟨R, fun p₀ => ?_, hR⟩
  have hcomp : ∀ i p v, rawDeriv (𝓡 n) 𝓘(ℝ) (fun p => H i (π p)) p v =
      rawDeriv (𝓡 m) 𝓘(ℝ) (H i) (π p) (rawDeriv (𝓡 n) (𝓡 m) π p v) := fun i p v =>
    congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => T v)
      (mfderiv_comp p ((hF.contMDiff_function i).mdifferentiableAt (by simp))
        (hc.contMDiff_proj.mdifferentiableAt (by simp)))
  refine contMDiffAt_field_of_forms (ι := Option ι)
    (α := fun o p => o.elim (θ p) fun i => mfderiv (𝓡 n) 𝓘(ℝ) (fun p => H i (π p)) p)
    (fun o Z hZ => ?_) (fun o => ?_) fun v hv => ?_
  · cases o with
    | none => exact hc.contMDiff_form _ hZ
    | some i => exact contMDiff_mfderiv_apply ((hF.contMDiff_function i).comp hc.contMDiff_proj) hZ
  · cases o with
    | none => exact contMDiffAt_const.congr_of_eventuallyEq (.of_forall fun p => (hR p).2)
    | some i =>
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (.of_forall fun p => ?_)
      refine (hcomp i p (R p)).trans ?_
      rw [(hR p).1, map_zero]
  · exact hc.eq_zero (by simp [hn])
      (hF.eq_zero _ _ fun i => (hcomp i p₀ v).symm.trans (hv (some i)))
      (hv none)

/-- The coefficients of the equations of holomorphic sections depend smoothly on the complex
structure. -/
theorem contMDiff_dbarCoeff {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {J : T → M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hΩ : ∀ i j, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun x => Ω x (Y i x) (Y j x))
    (hJ : ∀ i j, ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ) ∞
      fun q : T × M => rawDeriv (𝓡 m) 𝓘(ℝ) (H j) q.2 (J q.1 q.2 (Y i q.2))) (i j : ι) :
    ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞
      fun q : T × M => dbarCoeff Ω Y (J q.1) i j q.2 := by
  have h1 : ∀ q : T × M, Ω q.2 (J q.1 q.2 (Y i q.2)) (Y j q.2) =
      ∑ a, rawDeriv (𝓡 m) 𝓘(ℝ) (H a) q.2 (J q.1 q.2 (Y i q.2)) * Ω q.2 (Y a q.2) (Y j q.2) :=
    fun q => by
    conv_lhs => rw [← hF.sum_smul_dual q.2 (J q.1 q.2 (Y i q.2))]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  have hr : ∀ {f : T × M → ℝ}, ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ) ∞ f →
      ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞ fun q => ((f q : ℝ) : ℂ) := fun hf =>
    Complex.ofRealCLM.contDiff.contMDiff.comp hf
  exact (hr ((hΩ i j).comp contMDiff_snd)).add
    ((ContinuousLinearMap.mul ℝ ℂ Complex.I).contMDiff.comp
      (hr ((contMDiff_finsetSum fun a _ => (hJ i a).mul ((hΩ a j).comp contMDiff_snd)).congr h1)))

/-- The part of type `(0, 1)` of the covariant derivative in a Hamiltonian frame. -/
theorem exists_lift_covDeriv (hnd : ∀ x v, (∀ w, Ω x v w = 0) → v = 0)
    {J : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hJ : ∀ x, IsLinearMap ℝ (J x))
    (k : ℕ) (s : P → ℂ) (p : P) :
    ∃ L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ v, rawDeriv (𝓡 n) (𝓡 m) π p (L v) = v ∧ rawForm θ p (L v) = 0) ∧
      (∀ i, covDeriv (𝓡 n) θ k s p (L (Y i (π p))) +
          Complex.I * covDeriv (𝓡 n) θ k s p (L (J (π p) (Y i (π p)))) =
        ∑ j, dbarCoeff Ω Y J i j (π p) * fieldDeriv (W j) s p) ∧
      ∀ v, covDeriv (𝓡 n) θ k s p (L v) + Complex.I * covDeriv (𝓡 n) θ k s p (L (J (π p) v)) =
        ∑ i, rawDeriv (𝓡 m) 𝓘(ℝ) (H i) (π p) v *
          ∑ j, dbarCoeff Ω Y J i j (π p) * fieldDeriv (W j) s p := by
  obtain ⟨u, hu⟩ : ∃ u : ι → EuclideanSpace ℝ (Fin n), ∀ j, u j = W j p := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hLe, hL⟩ := hF.exists_lift hnd p hu
  set C := covDerivL (𝓡 n) θ k s p
  have hC : ∀ v, covDeriv (𝓡 n) θ k s p v = C v := fun v => (covDerivL_apply θ k s p v).symm
  have hCW : ∀ j, C (u j) = fieldDeriv (W j) s p := fun j => by
    have h1 : C (u j) = rawDeriv (𝓡 n) 𝓘(ℝ, ℂ) s p (u j) +
      k * Complex.I * s p * (rawForm θ p (u j) : ℂ) := rfl
    rw [h1, show rawForm θ p (u j) = 0 from
      (congrArg (rawForm θ p) (hu j)).trans (hF.form_lift j p), Complex.ofReal_zero, mul_zero,
      add_zero]
    exact congrArg (rawDeriv (𝓡 n) 𝓘(ℝ, ℂ) s p) (hu j)
  have hCL : ∀ v, C (L v) = ∑ j, Ω (π p) v (Y j (π p)) * fieldDeriv (W j) s p := fun v => by
    rw [hLe, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hCW, Complex.real_smul]
  have hsum : ∀ i, C (L (Y i (π p))) + Complex.I * C (L (J (π p) (Y i (π p)))) =
      ∑ j, dbarCoeff Ω Y J i j (π p) * fieldDeriv (W j) s p := fun i => by
    rw [hCL, hCL, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [dbarCoeff]; ring
  simp only [hC]
  refine ⟨L, hL, hsum, fun v => ?_⟩
  let A : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℂ :=
    { toFun := fun v => C (L v) + Complex.I * C (L (J (π p) v))
      map_add' := fun v w => by simp only [map_add, (hJ _).map_add]; ring
      map_smul' := fun a v => by
        simp only [map_smul, (hJ _).map_smul, Complex.real_smul, RingHom.id_apply]; ring }
  show A v = _
  conv_lhs => rw [← hF.sum_smul_dual (π p) v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Complex.real_smul, ← hsum]; rfl

/-- **The equations of holomorphic sections.** -/
theorem isComplexLinearOver_iff
    (hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ) (hn : n = m + 1)
    (hnd : ∀ x v, (∀ w, Ω x v w = 0) → v = 0)
    {J : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hJ : ∀ x, IsLinearMap ℝ (J x))
    {p : P} {R : EuclideanSpace ℝ (Fin n)} (hR : rawDeriv (𝓡 n) (𝓡 m) π p R = 0)
    (hθ : rawForm θ p R = 1) (k : ℕ) (s : P → ℂ) :
    IsComplexLinearOver (rawDeriv (𝓡 n) (𝓡 m) π p) (J (π p)) (covDeriv (𝓡 n) θ k s p) ↔
      covDeriv (𝓡 n) θ k s p R = 0 ∧
        ∀ i, ∑ j, dbarCoeff Ω Y J i j (π p) * fieldDeriv (W j) s p = 0 := by
  obtain ⟨L, hL, hsum, hsum'⟩ := hF.exists_lift_covDeriv hnd hJ k s p
  rw [show covDeriv (𝓡 n) θ k s p = covDerivL (𝓡 n) θ k s p from
    funext fun v => (covDerivL_apply θ k s p v).symm] at hsum hsum' ⊢
  refine ⟨fun h => ⟨?_, fun i => ?_⟩, fun ⟨h1, h2⟩ v w hvw => ?_⟩
  · have h1 := h R 0 (by rw [map_zero, hR, (hJ _).map_zero])
    rw [map_zero] at h1
    simpa using h1.symm
  · rw [← hsum, h (L (Y i (π p))) (L (J (π p) (Y i (π p)))) (by rw [(hL _).1, (hL _).1]),
      ← mul_assoc, Complex.I_mul_I]
    ring
  · have h3 : ∀ v, covDerivL (𝓡 n) θ k s p (L (J (π p) v)) =
        Complex.I * covDerivL (𝓡 n) θ k s p (L v) := fun v => by
      have h4 := hsum' v
      simp only [h2, mul_zero, Finset.sum_const_zero] at h4
      linear_combination (-Complex.I) * h4 +
        covDerivL (𝓡 n) θ k s p (L (J (π p) v)) * Complex.I_mul_I
    rw [eq_lift_add hc hn hL hR hθ v, eq_lift_add hc hn hL hR hθ w, map_add, map_add, map_smul,
      map_smul, h1, smul_zero, smul_zero, add_zero, add_zero, hvw, h3]

/-- The principal symbols of the equations have no common zero. -/
theorem eq_zero_of_sum_dbarCoeff
    (hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ) (hn : n = m + 1)
    (hnd : ∀ x v, (∀ w, Ω x v w = 0) → v = 0)
    (J : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    {p : P} {R : EuclideanSpace ℝ (Fin n)} (hR : rawDeriv (𝓡 n) (𝓡 m) π p R = 0)
    (hθ : rawForm θ p R = 1) {ξ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hξR : ξ R = 0)
    (hξ : ∀ i, ∑ j, dbarCoeff Ω Y J i j (π p) * (ξ (W j p) : ℂ) = 0) : ξ = 0 := by
  obtain ⟨u, hu⟩ : ∃ u : ι → EuclideanSpace ℝ (Fin n), ∀ j, u j = W j p := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hLe, hL⟩ := hF.exists_lift hnd p hu
  have h1 : ∀ i, ξ (L (Y i (π p))) = 0 := fun i => by
    have h2 : ∑ j, dbarCoeff Ω Y J i j (π p) * (ξ (W j p) : ℂ) =
        (ξ (L (Y i (π p))) : ℂ) + Complex.I * (ξ (L (J (π p) (Y i (π p)))) : ℂ) := by
      rw [hLe, hLe, map_sum, map_sum]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, dbarCoeff, show ξ (W j p) = ξ (u j) from congrArg ξ (hu j).symm]
      push_cast [smul_eq_mul]
      ring
    simpa using congrArg Complex.re (h2.symm.trans (hξ i))
  ext w
  rw [eq_lift_add hc hn hL hR hθ w, map_add, map_smul, hξR, smul_zero, add_zero,
    ← hF.sum_smul_dual (π p) (rawDeriv (𝓡 n) (𝓡 m) π p w), map_sum, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, map_smul, h1, smul_zero]

end IsHamiltonianFrame

end FurtherTheory.Faithful

end

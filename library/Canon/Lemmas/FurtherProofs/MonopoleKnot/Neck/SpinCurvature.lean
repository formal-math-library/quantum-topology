/-
The curvature of the spin connection of a framed three-manifold with a parallel unit field.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.ParallelUnit
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Bianchi
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The curvature along a parallel unit field

The curvature of the spin connection of a frame is a symmetric map from two-forms to imaginary
quaternions, by the first identity of Bianchi.  If `N` is a parallel unit field, the curvature
commutes with `N`; so it is `-(s / 4) N_k N` on the two-form dual to `e k`, with the scalar
curvature `s`.

## Main results

* `SeibergWitten.spinCurvature_symm`: the first identity of Bianchi.
* `FurtherProofs.MonopoleKnot.IsParallelUnit.spinCurvature_eq`: the curvature along `N`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Quaternion Manifold Manifold.FrameHodge MeasureTheory SeibergWitten

noncomputable section

namespace SeibergWitten

/-- The real part of the curvature of an imaginary connection, and its symmetry for the spin
connection of a frame, as an identity between numbers. -/
theorem leftCurvature_symm {c : Fin 3 → Fin 3 → Fin 3 → ℝ} (hc : ∀ i j k, c i j k = -c j i k)
    {D : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ} (hD : ∀ l i j k, D l i j k = -D l j i k)
    (hJ : ∀ m, D 0 1 2 m + D 1 2 0 m + D 2 0 1 m =
      ∑ l, (c 1 2 l * c l 0 m + c 2 0 l * c l 1 m + c 0 1 l * c l 2 m))
    {Γ : Fin 3 → Fin 3 → Fin 3 → ℝ} (hΓ : ∀ i j k, Γ i j k = (c i j k - c j k i + c k i j) / 2)
    {S : Fin 3 → ℍ[ℝ]} (hS : ∀ i, S i = ⟨0, Γ i 1 2, Γ i 2 0, Γ i 0 1⟩)
    {dΓ : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hdΓ : ∀ l i j k, dΓ l i j k = (D l i j k - D l j k i + D l k i j) / 2)
    {dS : Fin 3 → Fin 3 → ℍ[ℝ]} (hdS : ∀ l i, dS l i = ⟨0, dΓ l i 1 2, dΓ l i 2 0, dΓ l i 0 1⟩) :
    (∀ k, (leftCurvature c S dS k).re = 0) ∧
      (leftCurvature c S dS 0).imJ = (leftCurvature c S dS 1).imI ∧
      (leftCurvature c S dS 0).imK = (leftCurvature c S dS 2).imI ∧
      (leftCurvature c S dS 1).imK = (leftCurvature c S dS 2).imJ := by
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  have d : ∀ i k, c i i k = 0 := fun i k => self_eq_neg.1 (hc i i k)
  have d' : ∀ l i k, D l i i k = 0 := fun l i k => self_eq_neg.1 (hD l i i k)
  have h0 : ∀ i, (S i).re = 0 := fun i => by rw [hS]
  have h1 : ∀ i, (S i).imI = Γ i 1 2 := fun i => by rw [hS]
  have h2 : ∀ i, (S i).imJ = Γ i 2 0 := fun i => by rw [hS]
  have h3 : ∀ i, (S i).imK = Γ i 0 1 := fun i => by rw [hS]
  have h0' : ∀ l i, (dS l i).re = 0 := fun l i => by rw [hdS]
  have h1' : ∀ l i, (dS l i).imI = dΓ l i 1 2 := fun l i => by rw [hdS]
  have h2' : ∀ l i, (dS l i).imJ = dΓ l i 2 0 := fun l i => by rw [hdS]
  have h3' : ∀ l i, (dS l i).imK = dΓ l i 0 1 := fun l i => by rw [hdS]
  have J0 := hJ 0
  have J1 := hJ 1
  have J2 := hJ 2
  constructor
  · intro k
    simp [leftCurvature, Fin.sum_univ_three, h0, h0']
    ring
  simp only [leftCurvature, zero_add, e11, e12, e21, e22, Fin.sum_univ_three, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, h0, h1, h2, h3, h1', h2', h3', Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add, Quaternion.imI_smul, Quaternion.imJ_smul,
    Quaternion.imK_smul, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, hΓ, hdΓ, d,
    d', smul_eq_mul, hc 1 0, hc 2 1, hc 0 2, hD _ 1 0, hD _ 2 1, hD _ 0 2] at J0 J1 J2 ⊢
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-1 / 2 : ℝ) * J2
  · linear_combination (1 / 2 : ℝ) * J1
  · linear_combination (-1 / 2 : ℝ) * J0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The first identity of Bianchi** for the curvature of the spin connection. -/
theorem spinCurvature_symm (he : IsLocalFrameOn I E ∞ e univ) (x : M) :
    (∀ k, (spinCurvature he k x).re = 0) ∧
      ∀ j k, imCoord j (spinCurvature he k x) = imCoord k (spinCurvature he j x) := by
  have hs : ∀ i j k, MDifferentiableAt I 𝓘(ℝ) (structureFunction he i j k) x := fun i j k =>
    (contMDiff_structureFunction he i j k).mdifferentiableAt (by simp)
  have hS : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (spinCoeff he i) x := fun i =>
    (contMDiff_spinCoeff i).mdifferentiableAt (by simp)
  have hΓ : ∀ l i j k, frameDeriv e l (frameLeviCivitaCoeff he i j k) x =
      (frameDeriv e l (structureFunction he i j k) x - frameDeriv e l (structureFunction he j k i) x
        + frameDeriv e l (structureFunction he k i j) x) / 2 := fun l i j k => by
    have h1 : frameLeviCivitaCoeff he i j k = fun y => (1 / 2 : ℝ) •
        ((1 : ℝ) • structureFunction he i j k y + (-1 : ℝ) • structureFunction he j k i y)
          + (1 / 2 : ℝ) • structureFunction he k i j y := funext fun y => by
      simp only [frameLeviCivitaCoeff, smul_eq_mul]
      ring
    have h2 : MDifferentiableAt I 𝓘(ℝ) (fun y => (1 : ℝ) • structureFunction he i j k y +
        (-1 : ℝ) • structureFunction he j k i y) x :=
      ((hs i j k).const_smul (1 : ℝ)).add ((hs j k i).const_smul (-1 : ℝ))
    rw [h1, FurtherProofs.MonopoleKnot.frameDeriv_comb h2 (hs k i j),
      FurtherProofs.MonopoleKnot.frameDeriv_comb (hs i j k) (hs j k i)]
    simp only [smul_eq_mul]
    ring
  have key := leftCurvature_symm (c := fun i j m => structureFunction he i j m x)
    (fun i j k => structureFunction_swap he i j k x)
    (D := fun l i j k => frameDeriv e l (structureFunction he i j k) x) (fun l i j k => by
      rw [funext fun y => structureFunction_swap he i j k y]
      exact frameDeriv_clm_apply e l (-ContinuousLinearMap.id ℝ ℝ) (hs j i k))
    (fun m => FurtherProofs.PropertyP.sum_structureFunction_mul he 0 1 2 m x)
    (Γ := fun i j k => frameLeviCivitaCoeff he i j k x) (fun i j k => rfl)
    (S := fun i => spinCoeff he i x) (fun i => rfl)
    (dΓ := fun l i j k => frameDeriv e l (frameLeviCivitaCoeff he i j k) x) hΓ
    (dS := fun l i => frameDeriv e l (spinCoeff he i) x) (fun l i => by
      have h1 : ∀ (L : ℍ[ℝ] →L[ℝ] ℝ) (g : M → ℝ), (∀ y, L (spinCoeff he i y) = g y) →
          L (frameDeriv e l (spinCoeff he i) x) = frameDeriv e l g x := fun L g h =>
        (frameDeriv_clm_apply e l L (hS i)).symm.trans (by rw [funext h])
      have h2 := h1 reCoord (fun _ => 0) fun y => reCoord_apply _
      have h3 := h1 (imCoord 0) _ fun y => imCoord_apply _ _
      have h4 := h1 (imCoord 1) _ fun y => imCoord_apply _ _
      have h5 := h1 (imCoord 2) _ fun y => imCoord_apply _ _
      rw [imCoord_apply] at h3 h4 h5
      rw [reCoord_apply, frameDeriv_fun_const] at h2
      exact QuaternionAlgebra.ext h2 h3 h4 h5)
  refine ⟨key.1, fun j k => ?_⟩
  obtain ⟨-, h1, h2, h3⟩ := key
  fin_cases j <;> fin_cases k <;> simp [imCoord_apply, spinCurvature, h1, h2, h3]

end SeibergWitten

namespace FurtherProofs.MonopoleKnot

/-- The anticommutator of two imaginary quaternions. -/
theorem mul_add_mul_eq_smul {p q : ℍ[ℝ]} (hp : p.re = 0) (hq : q.re = 0) :
    q * p + p * q = (-2 * ⟪q, p⟫) • (1 : ℍ[ℝ]) := by
  rw [Quaternion.inner_def]
  ext <;> simp [hp, hq] <;> ring

/-- Multiplication on both sides by an imaginary quaternion of norm one. -/
theorem mul_mul_eq_sub {p q : ℍ[ℝ]} (hq : q * q = -1) (hp : p.re = 0) :
    q * p * q = p - (2 * ⟪q, p⟫) • q := by
  rw [eq_sub_of_add_eq (mul_add_mul_eq_smul hp (re_eq_zero_and_norm_eq_one hq).1), sub_mul,
    mul_assoc p, hq, smul_mul_assoc, one_mul, mul_neg, mul_one]
  module

/-- An imaginary quaternion that commutes with an imaginary quaternion of norm one is a multiple of
it. -/
theorem eq_inner_smul_of_commute {p q : ℍ[ℝ]} (hq : q * q = -1) (hp : p.re = 0)
    (h : p * q = q * p) : p = ⟪q, p⟫ • q := by
  have h1 := mul_mul_eq_sub hq hp
  rw [← h, mul_assoc, hq, mul_neg, mul_one] at h1
  linear_combination (norm := module) (-1 / 2 : ℝ) • h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {N : M → ℍ[ℝ]}

/-- The curvature of the spin connection commutes with a parallel field. -/
theorem IsParallelUnit.spinCurvature_mul_comm (hN : IsParallelUnit he N) (k : Fin 3) (x : M) :
    spinCurvature he k x * N x = N x * spinCurvature he k x := by
  have hN' : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) N x := hN.contMDiff.mdifferentiableAt (by simp)
  have hS : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (spinCoeff he i) x := fun i =>
    (contMDiff_spinCoeff i).mdifferentiableAt (by simp)
  have hdd : ∀ i j, frameDeriv e i (frameDeriv e j N) x = (1 / 2 : ℝ) •
      ((N x * frameDeriv e i (spinCoeff he j) x + frameDeriv e i N x * spinCoeff he j x)
        - (spinCoeff he j x * frameDeriv e i N x + frameDeriv e i (spinCoeff he j) x * N x)) :=
    fun i j => by
      have h1 : frameDeriv e j N = fun y => (1 / 2 : ℝ) • (N y * spinCoeff he j y) +
          (-1 / 2 : ℝ) • (spinCoeff he j y * N y) := funext fun y => by
        rw [hN.frameDeriv_eq]
        module
      have h2 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => N y * spinCoeff he j y) x :=
        (hN'.hasMFDerivAt.mul' (hS j).hasMFDerivAt).mdifferentiableAt
      have h3 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => spinCoeff he j y * N y) x :=
        ((hS j).hasMFDerivAt.mul' hN'.hasMFDerivAt).mdifferentiableAt
      rw [h1, frameDeriv_comb h2 h3, frameDeriv_fun_mul e i hN' (hS j),
        frameDeriv_fun_mul e i (hS j) hN']
      module
  have key := frameDeriv_frameDeriv_sub he (k + 1) (k + 2) hN.contMDiff x
  simp only [hdd, hN.frameDeriv_eq] at key
  simp only [spinCurvature, leftCurvature]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc,
    Fin.sum_univ_three] at key ⊢
  linear_combination (norm := module) -key

/-- **The curvature of the spin connection along a parallel unit field.** -/
theorem IsParallelUnit.spinCurvature_eq (hN : IsParallelUnit he N) (k : Fin 3) (x : M) :
    spinCurvature he k x = -(quarterScalar he x * imCoord k (N x)) • N x := by
  obtain ⟨h0, hs⟩ := spinCurvature_symm he x
  set l : Fin 3 → ℝ := fun k => ⟪N x, spinCurvature he k x⟫ with hl
  have h1 : ∀ k, spinCurvature he k x = l k • N x := fun k =>
    eq_inner_smul_of_commute (hN.mul_self x) (h0 k) (hN.spinCurvature_mul_comm k x)
  have h2 : ∀ j k, l k * imCoord j (N x) = l j * imCoord k (N x) := fun j k => by
    have := hs j k
    rwa [h1 k, h1 j, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
  have h3 : quarterScalar he x = -∑ j, l j * imCoord j (N x) := by
    rw [quarterScalar]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h1 j, inner_smul_right]
    rfl
  have h4 : l k = -(quarterScalar he x * imCoord k (N x)) := by
    have h5 := sum_imCoord_sq (hN.mul_self x)
    have h6 : l k = ∑ j, l j * imCoord j (N x) * imCoord k (N x) := by
      rw [← mul_one (l k), ← h5, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sq, ← mul_assoc, h2 j k]
      exact mul_right_comm _ _ _
    rw [h6, h3, neg_mul, neg_neg, Finset.sum_mul]
  rw [h1 k, h4]

end FurtherProofs.MonopoleKnot

end

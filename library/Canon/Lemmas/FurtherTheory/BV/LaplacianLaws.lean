/-
The laws of the BV Laplacian of a kernel of degree one on observables.
-/
import Canon.Lemmas.FieldTheory.BV.BracketCalculus
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Derivation
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Identities
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Commute
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Product

/-!
# Laws of the BV Laplacian

On observables of degree `f` the Laplacian of a smooth kernel of degree one is `(-1)^f` times the
contraction with the kernel.  So it squares to zero and it is of second order: its failure to be
a derivation of the product is the cross contraction up to sign, which is a derivation in each
argument.

## Main results

* `FurtherTheory.bvLaplacian_eq_smul_observableContract`
* `FurtherTheory.bvLaplacian_bvLaplacian`
* `FurtherTheory.bvLaplacian_observableMul`
* `FurtherTheory.bvLaplacian_defect_observableMul`
-/

open scoped Manifold ContDiff
open BVTheory

noncomputable section

universe u

namespace FurtherTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {U : Set M} {f g g' : ℤ}
  {K : Kernel E 2} {A B C : Jet E}

/-- The sign of a sum of degrees. -/
theorem neg_one_zpow_add (a b : ℤ) : (-1 : ℝ) ^ (a + b) = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b :=
  zpow_add₀ (by norm_num) _ _

/-- On observables of degree `f` the Laplacian is `(-1)^f` times the contraction. -/
theorem bvLaplacian_eq_smul_observableContract (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0) (hA : IsClassicalObservable U f A) :
    (fun m => onSmooth (bvLaplacian K (A (2 + m)))) = (-1 : ℝ) ^ f • observableContract K A := by
  funext m w
  by_cases hw : IsSmoothKernel w
  swap
  · simp [observableContract, onSmooth_of_not _ hw]
  obtain ⟨hF, hU, -, hd⟩ := hA.coeff (2 + m)
  have hFc := hU.isCompact_distSupport
  have hi := hK.insertKernel hw
  have h := hd.apply_parity hF hFc hi
  rw [parity_insertKernel hKe, zpow_one,
    hF.map_smul _ _ ((isAdmissible_iff hFc).2 (hK.insertKernel hw.parity))] at h
  simp only [Pi.smul_apply, smul_eq_mul, observableContract, onSmooth_apply _ hw, bvLaplacian,
    contract]
  linarith

/-- The Laplacian squares to zero. -/
theorem bvLaplacian_bvLaplacian (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0) (hA : IsClassicalObservable U f A) :
    (fun m => onSmooth (bvLaplacian K (onSmooth (bvLaplacian K (A (2 + (2 + m))))))) = 0 := by
  have h₁ := bvLaplacian_eq_smul_observableContract hK hKe hA
  have hc : IsClassicalObservable U (f + 1) ((-1 : ℝ) ^ f • observableContract K A) :=
    isClassicalObservable_of_coeff fun k =>
      Submodule.smul_mem _ _ ((hA.observableContract hK hKe).coeff k)
  have h₂ := bvLaplacian_eq_smul_observableContract hK hKe hc
  have h₃ := observableContract_comm hK hK hKe hKe hA
  rw [one_mul, zpow_one] at h₃
  have hz : observableContract K (observableContract K A) = 0 := by
    funext m w
    have := congrFun (congrFun h₃ m) w
    simp only [Pi.smul_apply, smul_eq_mul] at this
    simp only [Pi.zero_apply]
    linarith
  rw [show (fun m => onSmooth (bvLaplacian K (onSmooth (bvLaplacian K (A (2 + (2 + m))))))) =
      fun m => onSmooth (bvLaplacian K (((-1 : ℝ) ^ f • observableContract K A) (2 + m))) from
    funext fun m => congrArg (fun G => onSmooth (bvLaplacian K G)) (congrFun h₁ (2 + m)),
    h₂, observableContract_smul, hz, smul_zero, smul_zero]

/-- **The failure of the Laplacian to be a derivation** is the cross contraction, up to sign. -/
theorem bvLaplacian_observableMul (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0) (hA : IsClassicalObservable U f A)
    (hB : IsClassicalObservable U g B) :
    (fun m => onSmooth (bvLaplacian K (observableMul A B (2 + m)))) =
      observableMul (fun m => onSmooth (bvLaplacian K (A (2 + m)))) B +
        (-1 : ℝ) ^ f • observableMul A (fun m => onSmooth (bvLaplacian K (B (2 + m)))) +
        (-1 : ℝ) ^ (f + g) • observableCross K A B := by
  rw [bvLaplacian_eq_smul_observableContract hK hKe (observableMul_mem hA hB),
    bvLaplacian_eq_smul_observableContract hK hKe hA,
    bvLaplacian_eq_smul_observableContract hK hKe hB,
    observableContract_observableMul hK hKe hA hB, observableMul_smul_left,
    observableMul_smul_right hA _ (hB.observableContract hK hKe), one_mul]
  simp only [smul_add, smul_smul, neg_one_zpow_add]
  rw [mul_assoc ((-1 : ℝ) ^ f), neg_one_zpow_mul_self, mul_one]

/-- **The Laplacian is of second order**: its failure to be a derivation is a derivation in the
first argument. -/
theorem bvLaplacian_defect_observableMul (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0) (hA : IsClassicalObservable U f A)
    (hB : IsClassicalObservable U g B) (hC : IsClassicalObservable U g' C) :
    let Δ := fun X : Jet E => fun m => onSmooth (bvLaplacian K (X (2 + m)))
    let D := fun (d : ℤ) (X Y : Jet E) =>
      Δ (observableMul X Y) - observableMul (Δ X) Y - (-1 : ℝ) ^ d • observableMul X (Δ Y)
    D (f + g) (observableMul A B) C = (-1 : ℝ) ^ f • observableMul A (D g B C) +
      (-1 : ℝ) ^ (f * g + g) • observableMul B (D f A C) := by
  intro Δ D
  have hD : ∀ {d d' : ℤ} {X Y : Jet E}, IsClassicalObservable U d X →
      IsClassicalObservable U d' Y →
        D d X Y = (-1 : ℝ) ^ (d + d') • observableCross K X Y := by
    intro d d' X Y hX hY
    show Δ (observableMul X Y) - _ - _ = _
    rw [show Δ (observableMul X Y) = _ from bvLaplacian_observableMul hK hKe hX hY]
    abel
  have hcross : ∀ {d d' : ℤ} {X Y : Jet E}, IsClassicalObservable U d X →
      IsClassicalObservable U d' Y →
        IsClassicalObservable U (d + d' + 1) (observableCross K X Y) := fun hX hY => by
    simpa using hX.observableCross hK hKe hY
  rw [hD (observableMul_mem hA hB) hC, hD hB hC, hD hA hC,
    observableCross_observableMul_left hK hA hB hC,
    observableMul_smul_right hA _ (hcross hB hC), observableMul_smul_right hB _ (hcross hA hC)]
  simp only [smul_add, smul_smul, neg_one_zpow_add]
  congr 2 <;> ring

end FurtherTheory

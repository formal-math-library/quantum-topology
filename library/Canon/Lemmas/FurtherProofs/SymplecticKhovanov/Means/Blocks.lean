/-
Two groups of conditions taken together: their derivatives, and the sign of their exchange.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SameSlope
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SignRules
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Velocity
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Two groups of conditions

## Main results

* `SeidelSmith.MeanCondition.IsGermAt.slope_append`: the derivative of a mean that consists of two.
* `SeidelSmith.HasFieldSign.swap`: the sign of two groups of conditions in the other order.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori val_finRotate_pow)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)
open FarFloer.Signs (IsOrbitSetting)

noncomputable section

namespace SeidelSmith

/-- The sign of the exchange of two blocks. -/
theorem sign_finRotate_pow (k l : ℕ) :
    (Equiv.Perm.sign (finRotate (l + k) ^ k) : ℤ) = (-1) ^ (l * k) := by
  rw [map_pow, sign_finRotate, ← pow_mul]
  obtain _ | k := k
  · simp
  · rw [← add_assoc, Nat.add_sub_cancel, add_mul, pow_add, (Nat.even_mul_succ_self k).neg_one_pow,
      mul_one]
    simp

/-- The exchange of two blocks of numbers as a matrix, with the sign of its determinant. -/
theorem exists_matrix_swap (k l : ℕ) : ∃ C : Matrix (Fin (l + k)) (Fin (l + k)) ℝ,
    (SignType.sign C.det : ℤ) = (-1) ^ (l * k) ∧ ∀ (x : Fin k → ℝ) (y : Fin l → ℝ),
      C.mulVec (fun i => Fin.append x y (Fin.cast (add_comm l k) i)) = Fin.append y x := by
  refine ⟨(finRotate (l + k) ^ k).permMatrix ℝ, ?_, fun x y => ?_⟩
  · rw [Matrix.det_permutation, ← sign_finRotate_pow]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (finRotate (l + k) ^ k)) with h | h <;> simp [h]
  rw [Matrix.permMatrix_mulVec]
  funext i
  have h2 := val_finRotate_pow (l + k) k i
  refine Fin.addCases (fun i h2 => ?_) (fun i h2 => ?_) i h2
  · have h3 : Fin.cast (add_comm l k) ((finRotate (l + k) ^ k) (Fin.castAdd k i)) =
        Fin.natAdd k i := Fin.ext (by
      have := i.2
      simp only [Fin.val_cast, h2, Fin.val_castAdd, Fin.val_natAdd]
      rw [Nat.mod_eq_of_lt (by omega), add_comm])
    simp [h3]
  · have h3 : Fin.cast (add_comm l k) ((finRotate (l + k) ^ k) (Fin.natAdd l i)) =
        Fin.castAdd l i := Fin.ext (by
      have := i.2
      simp only [Fin.val_cast, h2, Fin.val_castAdd, Fin.val_natAdd]
      rw [show l + (i : ℕ) + k = i + (l + k) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)])
    simp [h3]

variable {d k l n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {a a' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) a'} {w : C(closedBall (0 : ℂ) 1, X)}

/-- **The sign of two groups of conditions in the other order.** -/
theorem HasFieldSign.swap {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {o : CoherentOrientation 𝒥 Tα Tβ} {Λ : (ℝ × ℝ → Fin d → ℂ) → Fin k → ℝ}
    {Λ' : (ℝ × ℝ → Fin d → ℂ) → Fin l → ℝ} {ε : ℤ}
    (h : HasFieldSign o J φ w (fun v => Fin.append (Λ v) (Λ' v)) ε) :
    HasFieldSign o J φ w (fun v => Fin.append (Λ' v) (Λ v)) ((-1) ^ (l * k) * ε) := by
  have hcast : ∀ {m n : ℕ} (hmn : m = n) {Λ : (ℝ × ℝ → Fin d → ℂ) → Fin m → ℝ},
      HasFieldSign o J φ w Λ ε → HasFieldSign o J φ w (fun v i => Λ v (Fin.cast hmn.symm i)) ε := by
    rintro m _ rfl Λ h
    exact h
  obtain ⟨C, hC, hC'⟩ := exists_matrix_swap k l
  rw [← hC]
  simpa only [hC'] using (hcast (add_comm k l) h).mulVec C

/-- **The derivative of two means taken together.**  A function that is a mean near a regular disc,
and there consists of two means, has their derivatives on the kernel. -/
theorem MeanCondition.IsGermAt.slope_append {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R T : ℝ} {ξ : StripSections d p}
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hS : IsOrbitSetting p F J T φ)
    (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R)
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (hξ : IsSectionOf Φ ρ ξ w)
    (hreg : IsRegularOfIndex p Tα Tβ J (a : X) a' w n)
    {G : C(closedBall (0 : ℂ) 1, X) → Fin (k + l) → ℝ} {h : MeanCondition d X (k + l)}
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w)
    {h₁ : MeanCondition d X k} (h₁w : h₁.IsDefinedAt (stripForm w)) {h₂ : MeanCondition d X l}
    (h₂w : h₂.IsDefinedAt (stripForm w))
    (hG : ∀ᶠ u in 𝓝[moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ] w,
      G u = Fin.append (h₁.value (stripForm u)) (h₂.value (stripForm u)))
    {v : StripSections d p} (hv : linearisation Φ J ξ v = 0) :
    (h.slope (stripForm w) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)) =
      Fin.append (h₁.slope (stripForm w) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q))
        (h₂.slope (stripForm w) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)) := by
  let L₁ : (Fin (k + l) → ℝ) →L[ℝ] Fin k → ℝ := .pi fun i => .proj (Fin.castAdd l i)
  let L₂ : (Fin (k + l) → ℝ) →L[ℝ] Fin l → ℝ := .pi fun i => .proj (Fin.natAdd k i)
  have h1 := (hh.map L₁).slope_eq hT hJ hS hc hw hξ hreg (h' := h₁) ⟨h₁w, hG.mono fun u hu =>
    (congrArg L₁ hu).trans (funext fun i => Fin.append_left _ _ i)⟩ hv
  have h2 := (hh.map L₂).slope_eq hT hJ hS hc hw hξ hreg (h' := h₂) ⟨h₂w, hG.mono fun u hu =>
    (congrArg L₂ hu).trans (funext fun i => Fin.append_right _ _ i)⟩ hv
  rw [h.slope_map hc hξ hh.1] at h1 h2
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    exact congrFun h1 i
  · rw [Fin.append_right]
    exact congrFun h2 i

end SeidelSmith

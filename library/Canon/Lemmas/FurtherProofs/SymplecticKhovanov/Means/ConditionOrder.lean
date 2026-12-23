/-
The sign of a disc that conditions isolate, for another order of the conditions.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Blocks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Counts
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SegmentSign

/-!
# The order of conditions

If two groups of conditions are exchanged, the sign of a disc that they isolate, together with a
third group, changes by that of the permutation.

## Main results

* `SeidelSmith.HasFieldSign.swap_append`, `SeidelSmith.HasCutSign.swap_append`: the change of sign.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FarFloer.Signs (IsOrbitSetting)

noncomputable section

namespace SeidelSmith

variable {d k l n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {a a' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) a'} {w : C(closedBall (0 : ℂ) 1, X)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}

/-- The sign of two groups of conditions in the other order, before a third group. -/
theorem HasFieldSign.swap_append {Λ : (ℝ × ℝ → Fin d → ℂ) → Fin k → ℝ}
    {Λ' : (ℝ × ℝ → Fin d → ℂ) → Fin l → ℝ} {M : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ} {ε : ℤ}
    (h : HasFieldSign o J φ w (fun v => Fin.append (Fin.append (Λ v) (Λ' v)) (M v)) ε) :
    HasFieldSign o J φ w (fun v => Fin.append (Fin.append (Λ' v) (Λ v)) (M v))
      ((-1) ^ (l * k) * ε) := by
  have hcast : ∀ {m n : ℕ} (hmn : m = n) {Λ : (ℝ × ℝ → Fin d → ℂ) → Fin m → ℝ},
      HasFieldSign o J φ w Λ ε → HasFieldSign o J φ w (fun v i => Λ v (Fin.cast hmn.symm i)) ε := by
    rintro m _ rfl Λ h
    exact h
  obtain ⟨C, hC, hC'⟩ := exists_matrix_swap k l
  obtain ⟨B, hB, hB'⟩ := exists_matrix_append C (1 : Matrix (Fin n) (Fin n) ℝ)
  have h1 := (hcast (congrArg (· + n) (add_comm k l)) h).mulVec B
  rw [hB, Matrix.det_one, mul_one, hC] at h1
  convert h1 using 2 with v
  rw [← hC', ← Matrix.one_mulVec (M v), ← hB', Matrix.one_mulVec]
  congr 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    exact (Fin.append_left _ _ _).symm
  · rw [Fin.append_right]
    have h2 : Fin.cast (congrArg (· + n) (add_comm k l)).symm (Fin.natAdd (l + k) i) =
        Fin.natAdd (k + l) i := Fin.ext (by simp [add_comm])
    rw [h2, Fin.append_right]

/-- **The sign of a disc that conditions isolate**, for another order of the conditions. -/
theorem HasCutSign.swap_append [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hS : IsOrbitSetting p F J T φ)
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
    {A : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {B : C(closedBall (0 : ℂ) 1, X) → Fin l → ℝ}
    {D : C(closedBall (0 : ℂ) 1, X) → Fin n → ℝ} {ε : ℤ}
    (h : HasCutSign o J φ (fun u => Fin.append (Fin.append (A u) (B u)) (D u)) w ε) :
    HasCutSign o J φ (fun u => Fin.append (Fin.append (B u) (A u)) (D u)) w
      ((-1) ^ (l * k) * ε) := by
  obtain ⟨H, hH, hs⟩ := h
  let L : (Fin (k + l + n) → ℝ) →L[ℝ] Fin (l + k + n) → ℝ := .pi fun i => .proj
    (Fin.addCases (m := l + k) (n := n) (Fin.addCases (m := l) (n := k)
      (fun i => Fin.castAdd n (Fin.natAdd k i)) fun i => Fin.castAdd n (Fin.castAdd l i))
        (fun i => Fin.natAdd (k + l) i) i)
  have hL : ∀ (x : Fin k → ℝ) (y : Fin l → ℝ) (z : Fin n → ℝ),
      L (Fin.append (Fin.append x y) z) = Fin.append (Fin.append y x) z := fun x y z => by
    funext i
    refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) (fun i => ?_) i <;>
      simp [L]
  refine ⟨H.map L, by simpa only [hL] using hH.map L, ?_⟩
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hT.exists_sectionChart hJ p a.2 a'.2 hw.2.1 hw.2.2.2
  have h1 : ∀ x : Fin (k + l + n) → ℝ, Fin.append (Fin.append
      (fun i => x (Fin.castAdd n (Fin.castAdd l i))) fun i => x (Fin.castAdd n (Fin.natAdd k i)))
        (fun i => x (Fin.natAdd (k + l) i)) = x := fun x => by
    rw [Fin.append_castAdd_natAdd (f := fun i => x (Fin.castAdd n i)), Fin.append_castAdd_natAdd]
  refine (HasFieldSign.swap_append (Λ := fun v i => H.slope (stripForm w) v
    (Fin.castAdd n (Fin.castAdd l i))) (Λ' := fun v i => H.slope (stripForm w) v
      (Fin.castAdd n (Fin.natAdd k i))) (M := fun v i => H.slope (stripForm w) v
        (Fin.natAdd (k + l) i)) (by simpa only [h1] using hs)).congr hT hJ hS hc hw hξ fun v _ => ?_
  rw [H.slope_map hc hξ hH.1, ← hL, h1]

end SeidelSmith

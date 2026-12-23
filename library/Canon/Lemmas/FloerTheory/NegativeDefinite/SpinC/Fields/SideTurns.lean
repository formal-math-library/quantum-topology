/-
The turns by side of lifts over a piece that holds the caps of a thin band.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.ThinBands

/-!
# Turns by side

A lift over a set with the caps of a thin band, of a map which is the gradient-like field on them
and on the lines beside the circle, turns along these lines against the horizontal vector by the
opposite of the side times the sign of the field.  For the other handlebody, read with the
opposite frame and field, the turns and the sign are the same.  So the fields of two generators
turn alike along the sides of a circle which bounds discs, whatever the handlebody.

## Main results

* `FloerTheory.NegativeDefinite.hasSideTurns_of_eqOn`: the turns.
* `FloerTheory.NegativeDefinite.hasSideTurns_neg_iff`: the opposite frame.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect FloerAnalysis.SpinClass
  FloerAnalysis.SpinClass.LowerFlow

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : S → M}
  {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} {Γ : ℝ × ℝ → S}

/-- **The opposite frame** gives the same turns. -/
theorem hasSideTurns_neg_iff {ξ : ℤ} {d : ℝ} {r : M → ℂ × ℂ} :
    HasSideTurns ι (fun q => -L q) Γ ξ d r ↔ HasSideTurns ι L Γ ξ d r := by
  refine forall₂_congr fun s _ => ?_
  have e : (fun t => normal (r (ι (Γ (t, s * d)))) (bandVel ι (fun q => -L q) Γ (t, s * d) (1, 0)))
      =
      fun t => (-1 : ℂ) * normal (r (ι (Γ (t, s * d)))) (bandVel ι L Γ (t, s * d) (1, 0)) :=
    funext fun t => by
      show normal _ (-bandVel ι L Γ (t, s * d) (1, 0)) = _
      rw [← neg_one_smul ℝ (bandVel ι L Γ (t, s * d) (1, 0)), normal_smul]
      norm_num
  constructor <;> intro h
  · rw [e] at h
    simpa using winds_const_mul (c := (-1 : ℂ)) (by norm_num) h
  · rw [e]
    exact winds_const_mul (by norm_num) h

variable [T2Space M] [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **The turns of the lifts over a piece with the caps.** -/
theorem hasSideTurns_of_eqOn {F : LowerFlow w g} (B : F.Bands L)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    {i : Fin g} {f : ℝ → ℝ} {ξ : ℤ} {d : ℝ} (hB : B.TurnsAsSides i ι Γ f ξ d) {K : Set M}
    {n : M → ℝ × ℂ} {r : M → ℂ × ℂ} (hr : ContinuousOn r K)
    (hrp : ∀ q ∈ K, IsSpinor (n q) (r q) ∧ r q ≠ 0)
    (hcaps : ∀ q ∈ B.caps i, q ∈ K ∧ n q = L q (w q))
    (hlines : ∀ (t l e : ℝ) (s : ℤ), l ∈ Icc (0 : ℝ) 1 → e ∈ Icc d (1 / 4) → s = 1 ∨ s = -1 →
      ι (Γ (t, l * f t + s * e)) ∈ K ∧
        n (ι (Γ (t, l * f t + s * e))) = L _ (w (ι (Γ (t, l * f t + s * e))))) :
    HasSideTurns ι L Γ ξ d r := by
  set P := {q ∈ K | n q = L q (w q)}
  have hrP : ContinuousOn r P := hr.mono fun q hq => hq.1
  have hp : ∀ q ∈ P, IsSpinor (L q (w q)) (r q) ∧ r q ≠ 0 := fun q hq => hq.2 ▸ hrp q hq.1
  exact (hB r P hrP hp hlines).1 (B.hasEdgeTurns_of_caps i hLc hLi (hrP.mono hcaps)
    fun q hq => hp q (hcaps q hq))

end FloerTheory.NegativeDefinite

end

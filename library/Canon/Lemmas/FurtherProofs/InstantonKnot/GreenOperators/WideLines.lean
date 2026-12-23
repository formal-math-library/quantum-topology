/-
Operators on a wide strip, in another unit of time, and their signs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.DilatedPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WideSigns

/-!
# Wide strips in another unit of time

The operators `d/dt - i d/ds` with bounded terms on the strip `[0, 1] × ℝ` have coherent signs. The
strip becomes wider, with walls, the terms change a little, and the unit of time is another one. We
say what it means that the operators, also with clocks and further unknowns, keep their signs.

## Main definitions

* `FurtherProofs.InstantonKnot.IsWideTerm`: a potential near a given one, with walls.
* `FurtherProofs.InstantonKnot.KeepsWideSigns`: the signs on the wide strip are those on
  `[0, 1] × ℝ`.

## Main results

* `FurtherProofs.InstantonKnot.carried_coprod`: clocks in another unit of time.
* `FurtherProofs.InstantonKnot.IsWideTerm.isWidened`: the terms on the wide strip.
-/

open scoped Topology BoundedContinuousFunction
open Set Filter MeasureTheory
open FloerAnalysis

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Dilated

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m n : ℕ} {c : ℝ}

/-- Clocks and further unknowns in another unit of time. -/
theorem carried_coprod (hc : 0 < c) (R : SquarePaths H →L[ℝ] SquarePaths H)
    {b b' : ℝ →ᵇ H →L[ℝ] H} (h : ∀ t, b' t = b (t / c)) (θ : SquarePaths H →L[ℝ] Fin n → ℝ)
    (N : (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)) :
    carried (dilatedPath (H := H) hc).toContinuousLinearEquiv
        (dilatedPath (H := H) hc).toContinuousLinearEquiv ((clockOperator R b θ).coprod N) =
      (clockOperator (dilatedOperator hc R) b'
        (θ ∘L ((dilatedPath (H := H) hc).symm : SquarePaths H →L[ℝ] SquarePaths H))).coprod
          ((dilatedPath (H := H) hc : SquarePaths H →L[ℝ] SquarePaths H).prodMap
            (.id ℝ (Fin n → ℝ)) ∘L N) := by
  refine ContinuousLinearMap.ext fun x => Prod.ext ?_ ?_
  · refine (map_add (dilatedPath hc) _ _).trans (congrArg (· + dilatedPath hc (N x.2).1) ?_)
    exact DFunLike.congr_fun (dilatedOperator_greenOperator (R := R) hc h) x.1
  · exact congrArg (fun y => θ y + (N x.2).2) ((dilatedPath hc).symm_apply_apply _).symm

end Dilated

variable {d : ℕ}

/-- The term `b` on the strip `[α, β] × ℝ` is the sum of walls off `[0, 1] × ℝ`, which move slowly,
and of a potential on `[0, 1] × ℝ` near `Q`. -/
def IsWideTerm (K κ r L α β : ℝ)
    (Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d))
    (b : ℝ →ᵇ IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β) : Prop :=
  ∃ (B : Fin d → Set ℝ) (m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ)
    (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)),
      (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) ∧ ‖S - Q‖ ≤ L ∧
        b = sliceTerm α β (wallField m c) + pageStripTerm α β S

/-- Potentials near one on `[0, 1] × ℝ`, with walls. -/
theorem IsWideTerm.isWidened {K κ r A L α β : ℝ}
    {Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    {b : ℝ →ᵇ IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
    (h : IsWideTerm K κ r L α β Q b) (hL : L ≤ 1) (hα : α ∈ Icc (-L) 0) (hβ : β ∈ Icc 1 (1 + L))
    (hQ : ‖Q‖ + (Real.pi + 2) ≤ A) : IsWidened K κ r A L α β (pageStripTerm 0 1 Q) b := by
  obtain ⟨B, m, m', c, c', S, hw, hS, rfl⟩ := h
  have h0 := norm_le_norm_add_norm_sub' S Q
  obtain ⟨B, m, m', c, c', e, hw, he, heb, h⟩ :=
    isWidened_pageStripTerm hα hβ hw (A := A - 1) (S := S) (by linarith)
  refine ⟨B, m, m', c, c', e, hw, fun t => (he t).trans (by linarith), fun t x => ?_, h⟩
  have h1 : ‖(sliceTerm 0 1 S t - sliceTerm 0 1 Q t : IntervalFunctions d 0 1 →L[ℝ] _)‖ ≤ L := by
    rw [sliceTerm_apply, sliceTerm_apply, ← map_sub]
    exact norm_fibreMul_restrict_le ((norm_nonneg _).trans hS) fun s _ =>
      ((S - Q).norm_coe_le_norm (s, t)).trans hS
  have h2 : ‖pageStripTerm 0 1 S t x - pageStripTerm 0 1 Q t x‖ ≤ L * ‖x‖ := by
    have h3 : pageStripTerm 0 1 S t x - pageStripTerm 0 1 Q t x = changeInterval 0 1 0 1
        ((sliceTerm 0 1 S t - sliceTerm 0 1 Q t) (changeInterval 0 1 0 1 x)) := by
      simp only [pageStripTerm_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub]
      abel
    rw [h3]
    have h4 := (changeInterval (d := d) 0 1 0 1).le_of_opNorm_le norm_changeInterval_le x
    have h5 := (sliceTerm 0 1 S t - sliceTerm 0 1 Q t).le_of_opNorm_le_of_le h1 h4
    have h6 := (changeInterval (d := d) 0 1 0 1).le_of_opNorm_le_of_le norm_changeInterval_le h5
    linarith
  have h3 := norm_sub_le_norm_sub_add_norm_sub
    (changeInterval α β 0 1 (e t (changeInterval 0 1 α β x))) (pageStripTerm 0 1 S t x)
    (pageStripTerm 0 1 Q t x)
  linarith [heb t x]

/-- The signs `τ'` of operators on the strip `[α, β] × ℝ`, in the unit `c` of time, are the signs
`τ` of the operators on `[0, 1] × ℝ`, if the terms of these operators and their inverses are bounded
by `A`. The operators may have clocks and further unknowns. -/
def KeepsWideSigns (σ K κ r L A : ℝ) {α β c : ℝ} (hc : 0 < c) {𝓛 : Type*}
    (b₀ : 𝓛 → IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1)
    (b : 𝓛 → IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β)
    (τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (IntervalFunctions d 0 1))
      (SquarePaths (IntervalFunctions d 0 1)))
    (τ' : 𝓛 → 𝓛 → BorderFunction (SquarePaths (IntervalFunctions d α β))
      (SquarePaths (IntervalFunctions d α β))) : Prop :=
  ∀ {s t : 𝓛} {m n : ℕ}
    {Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    {B B' : ℝ →ᵇ IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
    {θ : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] Fin n → ℝ}
    {N : (Fin m → ℝ) →L[ℝ] SquarePaths (IntervalFunctions d 0 1) × (Fin n → ℝ)},
    ‖Q‖ ≤ A → ‖θ‖ ≤ A → ‖N‖ ≤ A →
    Tendsto (fun t => pageStripTerm 0 1 Q (σ * t)) atBot (𝓝 (b₀ s)) →
    Tendsto (fun t => pageStripTerm 0 1 Q (σ * t)) atTop (𝓝 (b₀ t)) →
    Tendsto (fun t => B (σ * t)) atBot (𝓝 (b s)) →
    Tendsto (fun t => B (σ * t)) atTop (𝓝 (b t)) →
    IsWideTerm K κ r L α β Q B → (∀ t, B' t = B (t / c)) →
    let S₀ := (clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 Q) θ).coprod N
    let S := (clockOperator (dilatedOperator hc (timeGreen (intervalInverse α β))) B'
      (θ ∘L (changeInterval α β 0 1).compLpL 2 volume ∘L
        ((dilatedPath (H := IntervalFunctions d α β) hc).symm : SquarePaths _ →L[ℝ] _))).coprod
      (((dilatedPath (H := IntervalFunctions d α β) hc : SquarePaths _ →L[ℝ] _) ∘L
        (changeInterval 0 1 α β).compLpL 2 volume).prodMap (.id ℝ (Fin n → ℝ)) ∘L N)
    S₀.IsInvertible → (∀ x, ‖x‖ ≤ A * ‖S₀ x‖) → S.IsInvertible ∧ τ' s t S = τ s t S₀

end FurtherProofs.InstantonKnot

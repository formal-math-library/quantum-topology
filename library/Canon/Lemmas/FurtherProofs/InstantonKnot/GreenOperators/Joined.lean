/-
Coherent signs of operators over a line which are joined to others by a segment.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Sum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowSigns

/-!
# Coherent signs along segments

Coherent signs of operators `1 + b R` over a line are continued along the segments that join the
limits of the terms to other limits.

## Main result

* `FurtherProofs.InstantonKnot.IsGreenLine.exists_joined_kept`: **coherent signs** at the ends of
  the segments.
-/

open scoped BoundedContinuousFunction
open Set
open AffineMap (lineMap lineMap_apply_zero lineMap_apply_one lineMap_apply_module')

noncomputable section

namespace FurtherProofs.InstantonKnot

section Segments

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem continuous_lineMap_unitInterval (x y : E) :
    Continuous fun z : unitInterval => lineMap x y (z : ℝ) :=
  (AffineMap.lineMap_continuous (R := ℝ)).comp continuous_subtype_val

/-- Segments of operators without further unknowns and equations. -/
theorem isBelow_lineMap_withoutBorder {T T' : E →L[ℝ] F} {z : ℝ} (h : IsBelow (lineMap T T' z)) :
    IsBelow (lineMap (withoutBorder T) (withoutBorder T') z) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun x => ?_⟩
  have h1 : (lineMap (withoutBorder T) (withoutBorder T') z x).1 = lineMap T T' z x.1 := by
    simp [lineMap_apply_module', withoutBorder]
  rw [Prod.norm_def, Prod.norm_def, h1, Subsingleton.elim x.2 0, norm_zero,
    max_eq_left (norm_nonneg _)]
  exact (h x.1).trans (le_max_left _ _)

end Segments

variable {H 𝓛 : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {σ : ℝ}
  {hσ : σ * σ = 1} {R : PathOperator H} {β β' : 𝓛 → H →L[ℝ] H}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

/-- **Coherent signs are continued along segments.**  Isomorphisms which keep the signs at the
beginning also keep them at the end. -/
theorem IsGreenLine.exists_joined_kept (h : IsGreenLine hσ R β τ)
    (hb : ∀ s, ∀ z : unitInterval,
      IsBelow (greenOperator R (.const ℝ (lineMap (β s) (β' s) (z : ℝ))))) :
    ∃ τ', IsGreenLine hσ R β' τ' ∧ (∀ {s t p q}
      {S S' : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)},
        corner S ∈ greenHull σ R (β s) (β t) → corner S' ∈ greenHull σ R (β' s) (β' t) →
          S.IsInvertible → (∀ z : unitInterval, IsBelow (lineMap S S' (z : ℝ))) →
            S'.IsInvertible ∧ τ' s t S' = τ s t S) ∧
      ∀ {φ a b}, KeepsLine φ a b (fun s t => greenHull σ R (β s) (β t)) τ →
        (∀ {s t T}, T ∈ greenHull σ R (β' s) (β' t) →
          b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap ∈
            greenHull σ R (β' (φ s)) (β' (φ t))) →
          KeepsLine φ a b (fun s t => greenHull σ R (β' s) (β' t)) τ' := by
  have h0 : (fun s => lineMap (β s) (β' s) ((0 : unitInterval) : ℝ)) = β :=
    funext fun s => lineMap_apply_zero _ _
  have h1 : (fun s => lineMap (β s) (β' s) ((1 : unitInterval) : ℝ)) = β' :=
    funext fun s => lineMap_apply_one _ _
  obtain ⟨τ', h2, h3, h4⟩ := IsGreenLine.exists_moved_kept (R := fun _ => R)
    (β := fun z s => lineMap (β s) (β' s) (z : ℝ)) continuous_const (fun _ => h.isGreen)
    (h0 ▸ h) (fun s => continuous_lineMap_unitInterval _ _) hb
  refine ⟨τ', h1 ▸ h2, fun {s t p q S S'} hS hS' hi hz => ?_, fun {φ a b} hk hm => ?_⟩
  · have h5 := isInvertible_of_isBelow (continuous_lineMap_unitInterval S S') hz (z₀ := 0)
      (by simpa using hi) 1
    have h6 := h3 (T := fun z => lineMap S S' (z : ℝ)) (continuous_lineMap_unitInterval S S')
      (fun z => by
        convert lineMap_mem_greenHull hS hS' z
        ext x
        simp [lineMap_apply_module', corner]) (by simpa using hi) hz
    simp only [Icc.coe_zero, Icc.coe_one, lineMap_apply_zero, lineMap_apply_one] at h5 h6
    exact ⟨h5, h6⟩
  · have h5 (s : 𝓛) (z : unitInterval) := isInvertible_of_isBelow
      (continuous_greenOperator_const continuous_const
        (continuous_lineMap_unitInterval (β s) (β' s)))
      (hb s) (z₀ := 0) (by simpa using h.isInvertible s) z
    have h6 := h4 (φ := φ) (a := a) (b := b) (by simpa using hk) fun {z s t T} hT => by
      obtain ⟨_, _, S, hS, -⟩ := (h.isSignedLine.isOperatorClass s t).exists_isInvertible
      obtain ⟨_, _, S', hS', -⟩ := ((h1 ▸ h2 : IsGreenLine hσ R β' τ').isSignedLine.isOperatorClass
        s t).exists_isInvertible
      exact comp_lineMap_mem_greenHull hS hS' (hk.mem hS) (hm hS')
        (h.isGreen.isOperatorClass hσ (h5 s z) (h5 t z)).hull hT
    simpa using h6

end FurtherProofs.InstantonKnot

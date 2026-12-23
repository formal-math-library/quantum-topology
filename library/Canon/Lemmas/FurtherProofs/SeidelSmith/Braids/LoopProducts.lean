import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.BraidLoops
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Products of smooth centred loops

Two smooth loops of centred configurations, each run with a speed that vanishes near its ends,
follow each other smoothly; the trace of the product is homotopic to the product of the traces.

## Main results

* `SeidelSmith.exists_isCentredLoop_trans`.
-/

open Set Function SymplecticKhovanov Braid UnorderedConfigurationSpace
open scoped ContDiff unitInterval

namespace SeidelSmith

variable {m : ℕ} {μ : Fin m → ℂ} {γ γ' : ℝ → Fin m → ℂ}

/-- The smooth step from `0` to `1` as a change of parameter of paths. -/
theorem homotopic_reparam_smoothTransition {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) {q : Path x y}
    (h : ∀ s : I, q s = p ⟨Real.smoothTransition s, Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩) : q.Homotopic p := by
  let f : I → I := fun s => ⟨Real.smoothTransition s, Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩
  have hf : Continuous f :=
    (Real.smoothTransition.continuous.comp continuous_subtype_val).subtype_mk _
  have f0 : f 0 = 0 := Subtype.ext Real.smoothTransition.zero
  have f1 : f 1 = 1 := Subtype.ext Real.smoothTransition.one
  obtain rfl : q = p.reparam f hf f0 f1 := Path.ext (funext h)
  exact ⟨(Path.Homotopy.reparam p f hf f0 f1).symm⟩

/-- Two smooth centred loops follow each other smoothly: on `[0, 1/2]` the product runs through
the first one, on `[1/2, 1]` through the second one with its points renumbered, and its trace is
homotopic to the product of the traces. -/
theorem exists_isCentredLoop_trans (h : IsCentredLoop μ γ) (h' : IsCentredLoop μ γ') :
    ∃ (κ : ℝ → Fin m → ℂ) (τ : Equiv.Perm (Fin m)), IsCentredLoop μ κ ∧ γ 1 = μ ∘ τ ∧
      (∀ s ≤ (1 / 2 : ℝ), κ s = γ (Real.smoothTransition (2 * s))) ∧
      (∀ s, (1 / 2 : ℝ) ≤ s → κ s = γ' (Real.smoothTransition (2 * s - 1)) ∘ τ) ∧
      ∀ {a : UnorderedConfigurationSpace (Fin m) ℂ} {p p' q : Path a a}, HasTrace γ p →
        HasTrace γ' p' → HasTrace κ q → q.Homotopic (p.trans p') := by
  have hμ : Injective μ := h.2.1 ▸ (h.2.2.2 0 ⟨le_rfl, zero_le_one⟩).1
  have h1 : Injective (γ 1) := (h.2.2.2 1 ⟨zero_le_one, le_rfl⟩).1
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin m), γ 1 = μ ∘ τ :=
    (mk_eq_mk_iff (w := ⟨μ, hμ⟩) (w' := ⟨γ 1, h1⟩)).1 (points_injective h.2.2.1.symm)
  let ρ := Real.smoothTransition
  have hρ : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff
  have ρI : ∀ s, ρ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let κ : ℝ → Fin m → ℂ := fun s => γ (ρ (2 * s)) + (γ' (ρ (2 * s - 1)) ∘ τ - γ 1)
  have k1 : ∀ s ≤ (1 / 2 : ℝ), κ s = γ (ρ (2 * s)) := fun s hs => by
    have : ρ (2 * s - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [κ, this, h'.2.1, hτ, sub_self, add_zero]
  have k2 : ∀ s, (1 / 2 : ℝ) ≤ s → κ s = γ' (ρ (2 * s - 1)) ∘ τ := fun s hs => by
    have : ρ (2 * s) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [κ, this, add_sub_cancel]
  have hsum : ∀ w : Fin m → ℂ, ∑ k, (w ∘ τ) k = ∑ k, w k := fun w => Equiv.sum_comp τ w
  have hκ : IsCentredLoop μ κ := by
    refine ⟨?_, ?_, ?_, fun s hs => ?_⟩
    · have e1 : ContDiff ℝ ∞ fun s : ℝ => γ (ρ (2 * s)) :=
        h.1.comp (hρ.comp (contDiff_const.mul contDiff_id))
      have e2 : ContDiff ℝ ∞ fun s : ℝ => γ' (ρ (2 * s - 1)) :=
        h'.1.comp (hρ.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
      have e3 : ContDiff ℝ ∞ fun s : ℝ => γ' (ρ (2 * s - 1)) ∘ τ :=
        contDiff_pi.2 fun k => contDiff_pi.1 e2 (τ k)
      exact e1.add (e3.sub contDiff_const)
    · rw [k1 0 (by norm_num), mul_zero, show ρ 0 = 0 from Real.smoothTransition.zero, h.2.1]
    · rw [k2 1 (by norm_num), show ρ (2 * 1 - 1) = 1 by norm_num [ρ], EquivLike.range_comp,
        h'.2.2.1]
    · rcases le_total s (1 / 2) with hs' | hs'
      · rw [k1 s hs']
        exact h.2.2.2 _ (ρI _)
      · rw [k2 s hs', hsum]
        exact ⟨(h'.2.2.2 _ (ρI _)).1.comp τ.injective, (h'.2.2.2 _ (ρI _)).2⟩
  refine ⟨κ, τ, hκ, hτ, k1, k2, fun {a} {p p' q} hp hp' hq => ?_⟩
  let P : Path a a := p.reparam (fun s => ⟨ρ s, ρI s⟩)
    ((Real.smoothTransition.continuous.comp continuous_subtype_val).subtype_mk _)
    (Subtype.ext Real.smoothTransition.zero) (Subtype.ext Real.smoothTransition.one)
  let P' : Path a a := p'.reparam (fun s => ⟨ρ s, ρI s⟩)
    ((Real.smoothTransition.continuous.comp continuous_subtype_val).subtype_mk _)
    (Subtype.ext Real.smoothTransition.zero) (Subtype.ext Real.smoothTransition.one)
  have e : q = P.trans P' := by
    refine eq_of_hasTrace hq fun s => ?_
    rw [Path.trans_apply]
    split_ifs with hs
    · rw [k1 s hs]
      exact hp ⟨ρ (2 * s), ρI _⟩
    · have hs' : (1 / 2 : ℝ) ≤ s := (not_le.1 hs).le
      rw [k2 s hs']
      exact isConfigurationOf_of_range_eq (hp' ⟨ρ (2 * s - 1), ρI _⟩)
        ((h'.2.2.2 _ (ρI _)).1.comp τ.injective) (EquivLike.range_comp _ τ)
  rw [e]
  exact (homotopic_reparam_smoothTransition p fun s => rfl).hcomp
    (homotopic_reparam_smoothTransition p' fun s => rfl)

end SeidelSmith

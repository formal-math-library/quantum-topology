/-
The sign of two families of closed curves on a Heegaard surface, as a unit.
-/
import Canon.Lemmas.Hennings.SignOrder.SmoothCode

/-!
# The sign of two families of curves

The sign is `1` when the order of the curves on the Heegaard surface is canonical, and `-1`
otherwise. For odd integrals the value which Kuperberg's rule gives for a diagram gets this sign.

## Main definitions

* `AdditionalLemmas.Hennings.pairSign o H₁ H₂ α β`: the sign of the curves `α` and `β`.

## Main results

* `AdditionalLemmas.Hennings.pairSign_congr`: it depends on the winding numbers along the curves only.
* `AdditionalLemmas.Hennings.pairSign_isotopy`: it stays when the curves move.
-/

open Kuperberg AdditionalLemmas.SignOrder
open scoped Manifold ContDiff

namespace AdditionalLemmas.Hennings

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {g : ℕ} {H₁ H₂ : Set M}
  {α β α' β' : Fin g → Circle → M}

open scoped Classical in
/-- The sign of the closed curves `α` and `β` on the surface between `H₁` and `H₂`: it is `1` when
the order `α 0, β 0, α 1, β 1, …` is positive. -/
noncomputable def pairSign (o : Manifold.Orientation I M) {g : ℕ} (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) : ℤˣ :=
  if IsPositivePair o H₁ H₂ α β then 1 else -1

/-- The sign is `1` for a positive pair. -/
theorem pairSign_eq_one_iff : pairSign o H₁ H₂ α β = 1 ↔ IsPositivePair o H₁ H₂ α β := by
  rw [pairSign]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- Two signs agree when both pairs are positive or none. -/
theorem pairSign_eq_of_iff {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
    [T2Space M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}
    {g' : ℕ} {K₁ K₂ : Set M'} {γ δ : Fin g' → Circle → M'}
    (h : IsPositivePair o H₁ H₂ α β ↔ IsPositivePair o' K₁ K₂ γ δ) :
    pairSign o H₁ H₂ α β = pairSign o' K₁ K₂ γ δ := by
  classical exact if_congr h rfl rfl

/-- The sign depends on the winding numbers along the curves only. -/
theorem pairSign_congr (hα : ∀ i, TurnAlike (H₁ ∩ H₂) (α i) (α' i))
    (hβ : ∀ j, TurnAlike (H₁ ∩ H₂) (β j) (β' j)) :
    pairSign o H₁ H₂ α β = pairSign o H₁ H₂ α' β' :=
  pairSign_eq_of_iff (isPositivePair_congr hα hβ)

/-- The sign stays when the upper curves move on the surface. -/
theorem pairSign_isotopy {Φ : ℝ → M → M} (hΦ : Continuous fun q : ℝ × M => Φ q.1 q.2)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦR : ∀ t, ∀ x ∈ H₁ ∩ H₂, Φ t x ∈ H₁ ∩ H₂)
    (hβ : ∀ j, Continuous (β j)) (hR : ∀ j z, β j z ∈ H₁ ∩ H₂) (t : ℝ) (ht : 0 ≤ t) :
    pairSign o H₁ H₂ α (fun j z => Φ t (β j z)) = pairSign o H₁ H₂ α β := by
  refine pairSign_congr (fun _ => .refl _ _) fun j => .symm ?_
  have h := TurnAlike.of_homotopy (h := fun t z => Φ t (β j z)) ht (R := H₁ ∩ H₂) (hΦ.comp
    (continuous_fst.prodMk ((hβ j).comp continuous_snd))).continuousOn fun t _ z => hΦR t _ (hR j z)
  simpa only [hΦ0] using h

end AdditionalLemmas.Hennings

/-
The sign of two families of closed curves on a Heegaard surface: definition.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.Hennings.SignOrder.Turns
import Canon.Lemmas.Kuperberg.KernelSign
import Canon.Manifold3.HeegaardCode

/-!
# The sign of two families of curves on a Heegaard surface: definition

The order of the oriented circles of a Heegaard diagram belongs to the canonical sign-ordering or
not. This is a property of the homology classes of the circles. Here it is defined for all closed
curves which have the classes of the circles of a smooth diagram: they need neither be smooth nor
meet transversally. So it does not change while the circles move.

## Main definitions

* `AdditionalLemmas.SignOrder.HasSmoothCode o H₁ H₂ α β lower upper ε`: the curves have the classes of
  the circles of a smooth diagram with this code.
* `AdditionalLemmas.SignOrder.IsPositivePair o H₁ H₂ α β`: the order of such curves is canonical.

## Main results

* `AdditionalLemmas.SignOrder.isPositivePair_congr`: it depends on the winding numbers along the curves
  only.
-/

open Kuperberg Set HeegaardFloer Manifold3
open scoped Manifold ContDiff Matrix

namespace AdditionalLemmas.SignOrder

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The pairs of coefficients of the homology relations between the closed curves `α` and `β` in the
set `R`. -/
def relations {M : Type*} [TopologicalSpace M] {g : ℕ} (R : Set M) (α β : Fin g → Circle → M) :
    Set ((Fin g → ℝ) × (Fin g → ℝ)) :=
  {p | AreHomologous R α β p.1 p.2}

/-- The closed curves `α` and `β` turn like the circles of a smooth diagram with the code `lower`,
`upper`, `ε`, on a Heegaard surface with a complex structure. -/
structure HasSmoothCode (o : Manifold.Orientation I M) {g c : ℕ} (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) (lower upper : Fin g → List (Fin c)) (ε : Fin c → ℤˣ) : Prop where
  /-- The Heegaard surface has a complex structure. -/
  exists_surface : ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
    (_ : RiemannSurface S) (ι : S → M), IsSurfaceComplexStructure o g H₁ H₂ ι
  /-- The smooth circles which turn like the curves. -/
  exists_circles : ∃ a b : Fin g → Circle → M,
    (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) I ∞ (a i)) ∧
    (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) I ∞ (b j)) ∧
    (∀ i, TurnAlike (H₁ ∩ H₂) (α i) (a i)) ∧ (∀ j, TurnAlike (H₁ ∩ H₂) (β j) (b j)) ∧
    IsHeegaardCode o H₁ H₂ a b lower upper ε

/-- The order `α 0, β 0, α 1, β 1, …` of the closed curves `α` and `β` on the Heegaard surface is
*positive*: for smooth circles which turn like them, it belongs to the canonical sign-ordering. -/
def IsPositivePair (o : Manifold.Orientation I M) {g : ℕ} (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) : Prop :=
  ∃ (c : ℕ) (lower upper : Fin g → List (Fin c)) (ε : Fin c → ℤˣ),
    HasSmoothCode o H₁ H₂ α β lower upper ε ∧
      HasKernelSign (intersectionMatrix lower upper ε) (relations (H₁ ∩ H₂) α β) 1

variable {o : Manifold.Orientation I M} {g c : ℕ} {H₁ H₂ : Set M} {α β α' β' : Fin g → Circle → M}
  {lower upper : Fin g → List (Fin c)} {ε : Fin c → ℤˣ}

omit [T2Space M] [IsManifold I ∞ M] [ChartedSpace H M] in
/-- Curves which turn alike have the same homology relations. -/
theorem relations_congr {R : Set M} (hα : ∀ i, TurnAlike R (α i) (α' i))
    (hβ : ∀ j, TurnAlike R (β j) (β' j)) : relations R α β = relations R α' β' :=
  Set.ext fun _ => TurnAlike.areHomologous_iff hα hβ

/-- Curves which turn alike have the same codes. -/
theorem HasSmoothCode.congr (h : HasSmoothCode o H₁ H₂ α β lower upper ε)
    (hα : ∀ i, TurnAlike (H₁ ∩ H₂) (α i) (α' i)) (hβ : ∀ j, TurnAlike (H₁ ∩ H₂) (β j) (β' j)) :
    HasSmoothCode o H₁ H₂ α' β' lower upper ε := by
  obtain ⟨hS, a, b, ha, hb, hαa, hβb, hc⟩ := h
  exact ⟨hS, a, b, ha, hb, fun i => (hα i).symm.trans (hαa i), fun j => (hβ j).symm.trans (hβb j),
    hc⟩

/-- **The sign depends on the winding numbers along the curves only.** -/
theorem isPositivePair_congr (hα : ∀ i, TurnAlike (H₁ ∩ H₂) (α i) (α' i))
    (hβ : ∀ j, TurnAlike (H₁ ∩ H₂) (β j) (β' j)) :
    IsPositivePair o H₁ H₂ α β ↔ IsPositivePair o H₁ H₂ α' β' := by
  rw [IsPositivePair, IsPositivePair, relations_congr hα hβ]
  refine exists_congr fun c => exists_congr fun lower => exists_congr fun upper =>
    exists_congr fun ε => and_congr_left fun _ => ⟨fun h => h.congr hα hβ,
      fun h => h.congr (fun i => (hα i).symm) fun j => (hβ j).symm⟩

end AdditionalLemmas.SignOrder

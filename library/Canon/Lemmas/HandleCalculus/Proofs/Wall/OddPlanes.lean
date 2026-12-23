/-
Stabilisations of odd simply connected manifolds which are sums of planes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Trading.Chain

/-!
# Odd manifolds after stabilisation

An odd simply connected manifold which is stably a sum of planes becomes a sum of planes with the
sphere after any large number of sums with `S² × S²`.  Such sums of planes are determined by
their forms, so two odd manifolds whose stabilisations have equal diagonal forms are joined by
surgeries on circles to equivalent manifolds.

## Main results

* `HandleCalculus.Wall.isSurgeries_of_isStabilisation`: stabilisations are surgeries on circles.
* `HandleCalculus.Wall.IsPlanesStable.exists_planesSum_stabilisation`: the sums of planes.
* `HandleCalculus.Wall.IsPlanesSum.equiv_of_hasDiagForm`: they are determined by their forms.
-/

open Set Function
open BordismB (IsStabilisation)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {X V V' : ClosedFour}

/-- A stabilisation of a simply connected manifold is a succession of surgeries on circles. -/
theorem isSurgeries_of_isStabilisation : ∀ {n : ℕ} {X Y : ClosedFour}
    [SimplyConnectedSpace X.carrier], IsStabilisation n X Y →
      BordismB.HandleCalculus.IsSurgeries n X Y
  | 0, _, _, _, h => h
  | _ + 1, _, _, _, ⟨U, hU, hs⟩ => by
    have := simplyConnectedSpace_stabilisation hU
    exact (isSurgeries_of_isStabilisation hU).trans
      (BordismB.HandleCalculus.IsCircleSurgery.isSurgeries hs.exists_surgeryMap)

/-- An odd simply connected manifold which is stably a sum of planes becomes one after every
large number of sums with `S² × S²`. -/
theorem IsPlanesStable.exists_planesSum_stabilisation [SimplyConnectedSpace X.carrier]
    (hX : IsPlanesStable X) (hodd : ¬ HasEvenForm X) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∃ (X' : ClosedFour) (p q : ℕ),
      IsStabilisation n X X' ∧ IsPlanesSum p q (BordismB.sphere 3) X' := by
  obtain ⟨hsph, a, b, c, d, V, hV, hS⟩ := hX.exists_planes
  refine ⟨a + b + 1, fun n hn => ?_⟩
  have := hV.simplyConnectedSpace
  have := simplyConnectedSpace_sphereFour
  obtain ⟨V₁, hV₁⟩ := exists_planesSum (n - (a + 1)) (n - (b + 1)) V
  have hXV := hV.add hV₁
  rw [show a + 1 + (n - (a + 1)) = n by omega, show b + 1 + (n - (b + 1)) = n by omega] at hXV
  obtain ⟨x, hx⟩ := exists_isInteriorPoint X
  obtain ⟨X', hX', -⟩ := exists_stabilisation hx n
  exact ⟨X', _, _, hX', (hS.add hV₁).congr (BordismB.Equiv.refl _)
    (hXV.unique (planesSum_of_stabilisation hodd hsph hX'))⟩

/-- Manifolds with the same diagonal form have isometric forms. -/
theorem HasDiagForm.formsIsometric [SimplyConnectedSpace V.carrier] {p q : ℕ}
    (h : HasDiagForm V p q) (h' : HasDiagForm V' p q) : FormsIsometric V V' := by
  obtain ⟨Q, φ, hQ, hφ⟩ := h
  obtain ⟨Q', ψ, hQ', hψ⟩ := h'
  exact ⟨Q, Q', φ.trans ψ.symm, hQ, hQ', form_injective hQ, fun x y => by
    simp [hψ, hφ, LinearEquiv.trans_apply]⟩

/-- Sums of planes with the sphere which have the same diagonal form are equivalent. -/
theorem IsPlanesSum.equiv_of_hasDiagForm {p q p' q' a b : ℕ} [SimplyConnectedSpace V.carrier]
    (h : IsPlanesSum p q (BordismB.sphere 3) V) (h' : IsPlanesSum p' q' (BordismB.sphere 3) V')
    (hV : HasDiagForm V a b) (hV' : HasDiagForm V' a b) : V.Equiv V' := by
  obtain ⟨rfl, rfl⟩ := h.eq_and_eq h' (hV.formsIsometric hV')
  have := simplyConnectedSpace_sphereFour
  exact h.unique h'

end HandleCalculus.Wall

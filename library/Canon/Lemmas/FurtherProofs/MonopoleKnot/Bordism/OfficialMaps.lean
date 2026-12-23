/-
The maps of bordisms are maps of complexes, and their effect on homology does not depend on choices.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Agreement
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Independence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.UnionMap

/-!
# Maps with official signs

If the signs of the monopoles on a bordism are coherent with those of the trajectories in the
complexes of its ends, then its maps commute with the differentials.  Different metrics and
perturbations have the same effect on homology.

## Main definition

* `FurtherProofs.MonopoleKnot.Bordism.SignSystem.IsOfficial`

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.SignSystem.IsOfficial.agreeOnHomology`: homology.
* `FurtherProofs.MonopoleKnot.Bordism.Structure.IsMap.boundary_comp`: maps of complexes.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism

open InstantonKnot

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {X X₁ : Bordism Y Y'}
  {σ : X.SignSystem} {o₀ : ∀ {Y : FramedSlice} (N : Y.FloerData), N.toSliceDatum.Signs}

/-- The signs are coherent with the signs `o₀` of trajectories: over each model they come from one
orientation of all operators with limits at the ends. -/
def SignSystem.IsOfficial (σ : X.SignSystem)
    (o₀ : ∀ {Y : FramedSlice} (N : Y.FloerData), N.toSliceDatum.Signs) : Prop :=
  ∀ {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData} {X₁ : Bordism Y Y'}
    {i : OpenPartialHomeomorph X₁.Space X.Space} (hi : X₁.IsDiffeomorphism X i)
    (M : X₁.Model N N'), ∃ τ : M.ends.SignSystem (Sum.elim Fin.val Fin.val) degree
      (fun | .inl k => o₀ (N k) | .inr k => o₀ (N' k)),
        ∀ {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
          {P : M.bundle.Family Λ} (hP : P.IsCylindrical M.ends) (x),
            τ.signs hP x = σ.sign hi M hP x

theorem SignSystem.IsOfficial.isCoherent (h : σ.IsOfficial o₀) : σ.IsCoherent := fun hi M =>
  (h hi M).elim fun τ hτ => ⟨_, _, _, τ, hτ⟩

variable {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData} (h : σ.IsOfficial o₀)
  (ho₀ : ∀ {Y : FramedSlice} (N : Y.FloerData), N.IsOfficial (o₀ N))
include h ho₀

/-- **Different metrics and perturbations** have the same effect on homology. -/
theorem SignSystem.IsOfficial.agreeOnHomology {j} (hj : X₁.IsDiffeomorphism X j)
    (M : X₁.Model N N') {P Q : M.bundle.Family Unit} (hP : P.IsOver M.ends) (hQ : Q.IsOver M.ends)
    (hr : P.IsRegularOver M.ends (fun _ _ => ()) univ 0)
    (hr' : Q.IsRegularOver M.ends (fun _ _ => ()) univ 0) :
    AgreeOnHomology (boundary N) (boundary N') (M.map (σ.sign hj M hP.isCylindrical))
      (M.map (σ.sign hj M hQ.isCylindrical)) := by
  obtain ⟨τ, hτ⟩ := h hj M
  rw [← funext (hτ hP.isCylindrical), ← funext (hτ hQ.isCylindrical)]
  exact agreeOnHomology_of_isRegularOver (by simp) ho₀ τ (fun _ hU hne => M.exists_lt_time 0 hU hne)
    hQ hP hr' hr

/-- **The maps of a bordism commute with the differentials.** -/
theorem Structure.IsMap.boundary_comp (hN : boundary N ∘ₗ boundary N = 0)
    (hN' : boundary N' ∘ₗ boundary N' = 0) {S : X.Structure N N'} {f : Chains N →ₗ[ℤ] Chains N'}
    (hf : S.IsMap σ f) : boundary N' ∘ₗ f = f ∘ₗ boundary N := by
  obtain ⟨X₁, j, hj, M, P, -, hP, hr, rfl⟩ := hf
  obtain ⟨τ, hτ⟩ := h hj.toIsDiffeomorphism M
  rw [← funext (hτ hP.isCylindrical)]
  exact boundary_comp_of_isRegularOver (by simp) ho₀ τ (fun _ hU hne => M.exists_lt_time 0 hU hne)
    hP hr hN hN'

end FurtherProofs.MonopoleKnot.Bordism

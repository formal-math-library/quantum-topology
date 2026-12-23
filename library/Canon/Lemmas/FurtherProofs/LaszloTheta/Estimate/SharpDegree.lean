/-
Orders of poles for which spaces of sections of unitary bundles are small.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.GoodDegree

/-!
# Sharp orders of poles

A space of sections of a unitary bundle with a pole of order `n` that has values in a subbundle of rank
`k` has at most `k` times the dimension of the functions, and if it has as many, its values lie in a
constant subspace.

## Main definitions

* `LaszloTheta.IsSharpDegree`

## Main results

* `LaszloTheta.exists_forall_isSharpDegree_mirrorMarking`: all large orders are sharp.
-/

noncomputable section

open Module
open Matrix (unitaryGroup mulVec)
open scoped MatrixGroups
open FlatConnection LaszloLoops QuantumRep.SUn

namespace LaszloTheta

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- The order `n` of the pole is sharp for unitary bundles of rank at most `N`. -/
structure IsSharpDegree (h : SurfaceGroupExtension g →* SL(2, ℝ)) (N n : ℕ) : Prop where
  finrank_le : ∀ {k m M : ℕ} {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ}
    {u : Fin k → ℂ → Fin M → ℂ}, M ≤ N → (∀ x, R x ∈ unitaryGroup (Fin M) ℂ) →
    IsSectionFrame h R m u → finrank ℂ ↥(polarSections h R n ⊓ Submodule.pi Set.univ (frameSpan u)) ≤
      k * functionCount h n
  exists_subspace : ∀ {k m M : ℕ} {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ}
    {u : Fin k → ℂ → Fin M → ℂ}, M ≤ N → (∀ x, R x ∈ unitaryGroup (Fin M) ℂ) →
    IsSectionFrame h R m u → k * functionCount h n ≤
      finrank ℂ ↥(polarSections h R n ⊓ Submodule.pi Set.univ (frameSpan u)) →
    ∃ W : Submodule ℂ (Fin M → ℂ), finrank ℂ W = k ∧ (∀ x, ∀ v ∈ W, (R x).mulVec v ∈ W) ∧
      ∀ f ∈ polarSections h R n ⊓ Submodule.pi Set.univ (frameSpan u), ∀ z, f z ∈ W

/-- **All large orders of the pole are sharp.** -/
theorem exists_forall_isSharpDegree_mirrorMarking (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (N : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, IsSharpDegree (mirrorMarking h) N n := by
  obtain ⟨X, _, _, P, _, _, _, hP⟩ := exists_isUniformisation_mirrorMarking hg hh
  obtain ⟨n₀, hn₀⟩ := exists_forall_frame hP (mirrorMarking_centre hh) N
  exact ⟨n₀, fun n hn => ⟨fun hM hR hu => ((hn₀ n hn).2 hM hR hu).1,
    fun hM hR hu => ((hn₀ n hn).2 hM hR hu).2⟩⟩

end LaszloTheta

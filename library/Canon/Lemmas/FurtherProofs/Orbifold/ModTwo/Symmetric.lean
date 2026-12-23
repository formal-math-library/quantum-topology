/-
Automorphisms of bundles and the differential of instanton homology modulo two.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Symmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitSums

/-!
# The differential modulo two and automorphisms

An automorphism of the bundle over a closed three-orbifold which commutes with the term of the data
carries generators of the instanton homology to generators, and the differential modulo two commutes
with it.

## Main result

* `FurtherProofs.Orbifold.ModTwoSlice.differential_eq_of_carries`: the numbers of trajectories
  between generators which correspond.
-/

open scoped Manifold Quaternion

namespace FurtherProofs.Orbifold.ModTwoSlice

/-- **The differential** commutes with such automorphisms. -/
theorem differential_eq_of_carries {N : ModTwoSlice} {u : N.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c : N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {h : N.datum.bundle.IsTurn N.datum.bundle u c} (hk : h.Keeps N.datum.term.toFun)
    {s s' t t' : N.Generator} (h1 : SliceDatum.Carries h s s')
    (h2 : SliceDatum.Carries h t t') : N.differential s t = N.differential s' t' := by
  obtain ⟨A, ⟨_, _⟩, rfl, rfl, rfl⟩ := h1
  obtain ⟨B, ⟨_, _⟩, rfl, rfl, rfl⟩ := h2
  exact (N.differential_carry hk ⟨A, _⟩ ⟨B, _⟩).symm

end FurtherProofs.Orbifold.ModTwoSlice

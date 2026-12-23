/-
Numbers of solutions with fixed orbits at some of the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Collared
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.FixedOrbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitDifferential

/-!
# Further ends of degree zero

If all generators at some outgoing ends have degree zero, then each choice of orbits at these ends
keeps boundaries.

## Main result

* `FurtherProofs.Orbifold.OrbitEntries.rec_mem_range_boundary`
-/

noncomputable section

namespace FurtherProofs.Orbifold.OrbitEntries

open Join (noSymmetry)

variable {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η] [DecidableEq ι] [DecidableEq κ]
  [DecidableEq η] {N : ι → FloerSlice} {N' : κ → FloerSlice} {K : η → FloerSlice}
  {S : ∀ i, (N i).Symmetry} {S' : ∀ k, (N' k).Symmetry} {SK : ∀ j, (K j).Symmetry} {r : ι → ℕ}
  {r' : κ → ℕ} {q : η → ℕ}

/-- **Fixed orbits** at further ends of degree zero keep boundaries. -/
theorem rec_mem_range_boundary (h : ∀ j, (SK j).degree = 0)
    {c : OrbitEntries (N := Sum.elim N noSlice) (N' := Sum.elim N' K) (Sum.rec S noSymmetry)
      (Sum.rec S' SK)}
    (hc : c ∈ (boundary (Sum.elim r isEmptyElim) (Sum.elim r' q)).range) (u : ∀ j, (SK j).Orbit) :
    (fun s t => c (Sum.rec s isEmptyElim) (Sum.rec t u) : OrbitEntries S S') ∈
      (boundary r r').range := by
  have h1 := comp_mem_range_boundary (e := Sum.inl) (e' := Sum.inl) Sum.inl_injective
    Sum.inl_injective (Sum.rec (fun i hi => (hi ⟨i, rfl⟩).elim) fun k => k.elim)
    (Sum.rec (fun k hk => (hk ⟨k, rfl⟩).elim) fun j _ => ⟨(SK j).differential_eq_zero (h j), h j⟩)
    (p := fun s => Sum.rec s isEmptyElim) (fun _ _ => rfl)
    (fun s i y => Sum.rec_update_left (γ := fun e => ((Sum.rec S noSymmetry :
      ∀ e, (Sum.elim N noSlice e).Symmetry) e).Orbit) s isEmptyElim i y)
    (q := fun t => Sum.rec t u) (fun _ _ => rfl)
    (fun t k y => Sum.rec_update_left (γ := fun e => ((Sum.rec S' SK :
      ∀ e, (Sum.elim N' K e).Symmetry) e).Orbit) t u k y) hc
  exact h1

end FurtherProofs.Orbifold.OrbitEntries

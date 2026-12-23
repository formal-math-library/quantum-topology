/-
Matrices of maps between chains of orbits with fixed orbits at some of the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitCounts

/-!
# Fixed orbits at some of the ends

If the chains at some of the ends have no differential and the degree zero, then each choice of
orbits at these ends keeps boundaries.

## Main result

* `FurtherProofs.Orbifold.OrbitEntries.comp_mem_range_boundary`
-/

open Function Set

noncomputable section

namespace FurtherProofs.Orbifold

variable {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [DecidableEq ι]
  [DecidableEq ι'] [DecidableEq κ] [DecidableEq κ'] {e : ι' → ι} {e' : κ' → κ}

/-- Fixed elements at the other factors. -/
private theorem signedSum_comp {S : ι → Type*} [∀ i, Fintype (S i)] {T : ∀ i, Matrix (S i) (S i) ℤ}
    {d : ∀ i, S i → ZMod 2} (he : Injective e) (h : ∀ i ∉ range e, T i = 0 ∧ d i = 0)
    {p : (∀ i, S (e i)) → ∀ i, S i} (hp : ∀ s i, p s (e i) = s i)
    (hp' : ∀ s i y, p (update s i y) = update (p s) (e i) y) (r : ι → ℕ) (f : (∀ i, S i) → ℤ)
    (s : ∀ i, S (e i)) : signedSum T f (p s) r d =
      signedSum (fun i => T (e i)) (fun s => f (p s)) s (r ∘ e) fun i => d (e i) := by
  refine (Fintype.sum_of_injective e he _ _ (fun i hi => ?_) fun i => ?_).symm
  · simp [(h i hi).1]
  · rw [hp]
    refine congrArg₂ (fun q z => degreeSign q * z) ?_
      (Finset.sum_congr rfl fun y _ => congrArg (T (e i) (s i) y * f ·) (hp' s i y))
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Fintype.sum_of_injective e he _ _ (fun j hj => by simp [(h j hj).2]) fun j => by
      rw [hp, comp_apply, comp_apply]

namespace OrbitEntries

variable {N : ι → FloerSlice} {N' : κ → FloerSlice} {S : ∀ i, (N i).Symmetry}
  {S' : ∀ k, (N' k).Symmetry} {r : ι → ℕ} {r' : κ → ℕ}

/-- **Fixed orbits** at ends without differentials keep boundaries. -/
theorem comp_mem_range_boundary (he : Injective e) (he' : Injective e')
    (h : ∀ i ∉ range e, (S i).differential = 0 ∧ (S i).degree = 0)
    (h' : ∀ k ∉ range e', (S' k).differential = 0 ∧ (S' k).degree = 0)
    {p : (∀ i, (S (e i)).Orbit) → ∀ i, (S i).Orbit} (hp : ∀ s i, p s (e i) = s i)
    (hp' : ∀ s i y, p (update s i y) = update (p s) (e i) y)
    {q : (∀ k, (S' (e' k)).Orbit) → ∀ k, (S' k).Orbit} (hq : ∀ s k, q s (e' k) = s k)
    (hq' : ∀ s k y, q (update s k y) = update (q s) (e' k) y) {c : OrbitEntries S S'}
    (hc : c ∈ (boundary r r').range) :
    (fun s t => c (p s) (q t) : OrbitEntries (fun i => S (e i)) fun k => S' (e' k)) ∈
      (boundary (r ∘ e) (r' ∘ e')).range := by
  obtain ⟨b, rfl⟩ := hc
  refine ⟨fun s t => b (p s) (q t), funext₂ fun s t => ?_⟩
  have h1 := signedSum_comp he h hp hp' r (fun s => b s (q t)) s
  have h2 := signedSum_comp (T := fun k => (S' k).differential.transpose) he'
    (fun k hk => ⟨by rw [(h' k hk).1, Matrix.transpose_zero], (h' k hk).2⟩) hq hq' r' (b (p s)) t
  exact (congrArg₂ (· + ·) h1 h2).symm

end OrbitEntries

end FurtherProofs.Orbifold

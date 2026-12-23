import Canon.Lemmas.Links3.Proofs.Changemaker.Intervals

/-!
# Runs of positions in a sum of linear lattices

Some proofs present a sum of linear lattices on the positions `0, …, N`, some of which are gaps. In
a numbering of the generators by the other positions, the runs of positions without a gap are the
official intervals, and the pairing of sequences of integers has the official matrix.

## Main results

* `Published3.Links.LinearIntervals.isInterval_iff`: the intervals.
* `Published3.Links.LinearIntervals.coordEquiv_vertexSum_eq_vec`: their vectors.
* `Published3.Links.LinearIntervals.ambientForm_coordEquiv`: the pairing.
-/

open Function Matrix

namespace Published3.Links.LinearIntervals

open Greene

variable {D : LinearLatticeData} {m : ℕ} {n : Fin m → ℕ} {p : (Σ k, Fin (n k)) → ℕ}
  (hp : IsNumbering D p)
include hp

/-- A set of generators at the positions `i, …, j - 1` of a run is the one of the run. -/
theorem eq_generators {i j : ℕ} (h : D.IsInterval i j) {T : Finset (Σ k, Fin (n k))}
    (hT : p '' T = Set.Ico i j) : T = generators p ⟨i, j, h⟩ := by
  ext s
  rw [mem_generators, ← Finset.mem_coe, ← hp.injective.mem_set_image, hT, Set.mem_Ico]

/-- The generators of a run of positions are at these positions. -/
theorem image_generators (I : D.Interval) :
    p '' (generators p I) = Set.Ico I.left I.right := by
  ext j
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact mem_generators.1 hs
  · intro hj
    obtain ⟨s, rfl⟩ := (hp.mem_range_iff j).2
      ⟨I.isInterval.2.2 j hj.1 hj.2, hj.2.trans_le I.isInterval.2.1⟩
    exact ⟨s, mem_generators.2 hj, rfl⟩

/-- **Intervals**: the positions `i, …, j - 1` form an interval of the proofs exactly when they are
those of an official interval. -/
theorem isInterval_iff {i j : ℕ} : D.IsInterval i j ↔
    ∃ T : Finset (Σ k, Fin (n k)), IsLinearInterval T ∧ p '' T = Set.Ico i j := by
  constructor
  · intro h
    exact ⟨_, hp.isLinearInterval ⟨i, j, h⟩, image_generators hp _⟩
  · rintro ⟨T, hT, h⟩
    obtain ⟨I, rfl⟩ := hp.exists_generators_eq hT
    rw [image_generators hp] at h
    obtain ⟨rfl, rfl⟩ := (Set.Ico_eq_Ico_iff (Or.inl I.left_lt_right)).1 h
    exact I.isInterval

/-- **The class of an interval** is the sum of its generators. -/
theorem coordEquiv_vertexSum_eq_vec {i j : ℕ} (h : D.IsInterval i j)
    {T : Finset (Σ k, Fin (n k))} (hT : p '' T = Set.Ico i j) :
    LinearLattice.coordEquiv D hp.injective hp.mem_range_iff (vertexSum T) = h.vec := by
  rw [eq_generators hp h hT, coordEquiv_vertexSum hp]
  rfl

/-- **The pairing** of the sequences of integers that stand for vectors of the lattice has the
official matrix. -/
theorem ambientForm_coordEquiv {a : (k : Fin m) → Fin (n k) → ℤ}
    (ha : ∀ s, (D.excess (p s) : ℤ) + 2 = a s.1 s.2) (x y : (Σ k, Fin (n k)) → ℤ) :
    D.ambientForm (LinearLattice.coordEquiv D hp.injective hp.mem_range_iff x)
      (LinearLattice.coordEquiv D hp.injective hp.mem_range_iff y) =
        x ⬝ᵥ linearLatticeSum a *ᵥ y :=
  LinearLattice.form_coordEquiv hp.injective hp.mem_range_iff ha hp.succ_eq_iff x y

end Published3.Links.LinearIntervals

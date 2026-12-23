/-
Permutations of the planes of a bent surface and its flags.
-/
import Canon.Lemmas.Kleinian.Gluing.Pairing.Flags

/-!
# Moved flags

A permutation of the planes keeping their products and the set `A` permutes the corners, the
flags and the subdivided triangles.

## Main results

* `Kleinian.Gluing.Pairing.isCorner_map`, `Kleinian.Gluing.Pairing.isFlag_map`.
* `Kleinian.Gluing.Pairing.map_mem_midCells`: the subdivided triangles.
-/

open Set
open Hyperbolic

noncomputable section

namespace Kleinian.Gluing.Pairing

variable {ι : Type*} {P : RightAngledWalls ι} {A : Set ι} {σ : ι ≃ ι}
  (hinner : ∀ i j, (P.wall (σ i)).inner (P.wall (σ j)) = (P.wall i).inner (P.wall j))
include hinner

/-- Orthogonality is kept. -/
theorem isOrth_map_iff (i j : ι) : IsOrth P (σ i) (σ j) ↔ IsOrth P i j := by
  rw [IsOrth, IsOrth, hinner]

/-- Finite corners are kept. -/
theorem isFinite_map_iff (s : Finset ι) : IsFinite P (s.map σ.toEmbedding) ↔ IsFinite P s := by
  simp only [IsFinite, Finset.mem_map_equiv]
  refine ⟨fun h i hi j hj hij => ?_, fun h i hi j hj hij => ?_⟩
  · exact (isOrth_map_iff hinner i j).1
      (h (σ i) (by simpa using hi) (σ j) (by simpa using hj) (σ.injective.ne hij))
  · rw [← σ.apply_symm_apply i, ← σ.apply_symm_apply j]
    exact (isOrth_map_iff hinner _ _).2 (h _ hi _ hj (σ.symm.injective.ne hij))

variable (hmem : ∀ i, σ i ∈ A ↔ i ∈ A)
include hmem

/-- Corners go to corners. -/
theorem isCorner_map {s : Finset ι} (hs : IsCorner P A s) :
    IsCorner P A (s.map σ.toEmbedding) := by
  obtain ⟨n, hn, a, b, hab, hna, hnb, hor, hiff⟩ := hs
  refine ⟨σ n, (hmem n).2 hn, σ a, σ b, σ.injective.ne hab, (isOrth_map_iff hinner n a).2 hna,
    (isOrth_map_iff hinner n b).2 hnb,
    hor.imp (isOrth_map_iff hinner a b).2 fun e => (hinner a b).trans e, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := σ.surjective i
  simpa [isOrth_map_iff hinner] using hiff j

/-- Flags go to flags. -/
theorem isFlag_map {n : ι} {s t : Finset ι} (hf : IsFlag P A n s t) :
    IsFlag P A (σ n) (s.map σ.toEmbedding) (t.map σ.toEmbedding) := by
  obtain ⟨hn, hs, ht, hst, hns, hnt, m, hms, hmt, hnm⟩ := hf
  exact ⟨(hmem n).2 hn, isCorner_map hinner hmem hs, isCorner_map hinner hmem ht,
    (Finset.map_injective _).ne hst, Finset.mem_map_of_mem _ hns, Finset.mem_map_of_mem _ hnt, σ m,
    Finset.mem_map_of_mem _ hms, Finset.mem_map_of_mem _ hmt, (isOrth_map_iff hinner n m).2 hnm⟩

/-- Subdivided triangles go to subdivided triangles. -/
theorem map_mem_midCells {c : Finset (Finset (ι ⊕ Finset ι))} (hc : c ∈ midCells P A) :
    c.map (Equiv.finsetCongr (Equiv.sumCongr σ σ.finsetCongr)).toEmbedding ∈ midCells P A := by
  classical
  obtain ⟨n, s, t, hf, hc⟩ := hc
  refine ⟨σ n, s.map σ.toEmbedding, t.map σ.toEmbedding, isFlag_map hinner hmem hf, ?_⟩
  rcases hc with rfl | rfl | rfl
  · exact .inl (by simp [Finset.map_insert])
  · exact .inr (.inl (by simp [Finset.map_insert]))
  · exact .inr (.inr (by simp [Finset.map_insert]))

end Kleinian.Gluing.Pairing

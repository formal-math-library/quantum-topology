/-
The words of closed surfaces of the proofs and the official surface word.
-/
import Canon.Geometry.Manifold.FlatConnection.Moduli
import Canon.Lemmas.LowDimensionalTopology.IBundle.Code
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Classify

/-!
# The surface word and the words of the proofs

The official word of the closed orientable surface of genus `g` is `FlatConnection.surfaceWord g`.
The products of commutators `Canon.SurfaceWord.commutatorWord` and `Port.SurfaceWord.commutatorWord`
are the same words in arbitrary letters, and `LowDimensionalTopology.IBundle.surfaceRelator` is the same word
in numbered letters exactly for the orientable codes and the codes of genus zero.

## Main statements

* `Published2.Links.SurfaceWord.surfaceWord_eq_commutatorWord`,
  `Published2.Links.SurfaceWord.commutatorWord_eq_map_surfaceWord`: products of commutators.
* `Published2.Links.SurfaceWord.surfaceWord_eq_portCommutatorWord`,
  `Published2.Links.SurfaceWord.portCommutatorWord_eq_map_surfaceWord`: the same for the other
  copy.
* `Published2.Links.SurfaceWord.surfaceRelator_true_eq_map_surfaceWord`,
  `Published2.Links.SurfaceWord.exists_surfaceRelator_eq_map_surfaceWord_iff`: relators of codes.
-/

open LowDimensionalTopology.IBundle (SurfaceCode surfaceRelator handleIndex)

namespace Published2.Links.SurfaceWord

variable {α : Type*}

/-- The surface word of genus `g` is the product of the commutators of the pairs of its
generators. -/
theorem surfaceWord_eq_commutatorWord (g : ℕ) :
    FlatConnection.surfaceWord g =
      Canon.SurfaceWord.commutatorWord ((List.finRange g).map fun i => ((i, 0), (i, 1))) := by
  rw [FlatConnection.surfaceWord, Canon.SurfaceWord.commutatorWord, List.flatMap_map]

/-- A product of the commutators of `g` pairs of letters is the surface word of genus `g`, with the
letters of the pairs in the place of the generators. -/
theorem commutatorWord_eq_map_surfaceWord (C : List (α × α)) :
    Canon.SurfaceWord.commutatorWord C =
      (FlatConnection.surfaceWord C.length).map
        (Prod.map (fun p => ![C[p.1].1, C[p.1].2] p.2) id) := by
  have h : C = (List.finRange C.length).map fun i => C[i] := by
    simp [← List.ofFn_eq_map]
  rw [FlatConnection.surfaceWord, List.map_flatMap, Canon.SurfaceWord.commutatorWord]
  conv_lhs => rw [h, List.flatMap_map]
  rfl

/-- The surface word of genus `g` is the product of the commutators of the pairs of its
generators, in the other copy of that notion. -/
theorem surfaceWord_eq_portCommutatorWord (g : ℕ) :
    FlatConnection.surfaceWord g =
      Port.SurfaceWord.commutatorWord ((List.finRange g).map fun i => ((i, 0), (i, 1))) :=
  surfaceWord_eq_commutatorWord g

/-- A product of the commutators of `g` pairs of letters, in the other copy of that notion, is the
surface word of genus `g` with the letters of the pairs in the place of the generators. -/
theorem portCommutatorWord_eq_map_surfaceWord (C : List (α × α)) :
    Port.SurfaceWord.commutatorWord C =
      (FlatConnection.surfaceWord C.length).map
        (Prod.map (fun p => ![C[p.1].1, C[p.1].2] p.2) id) :=
  commutatorWord_eq_map_surfaceWord C

/-- The relator of the orientable code of genus `g` is the surface word of genus `g` in numbered
letters. -/
theorem surfaceRelator_true_eq_map_surfaceWord (g : ℕ) :
    surfaceRelator (true, g) =
      (FlatConnection.surfaceWord g).map (Prod.map handleIndex id) := by
  rw [FlatConnection.surfaceWord, List.map_flatMap, surfaceRelator,
    ← List.map_coe_finRange_eq_range, List.flatMap_map]
  rfl

/-- The relator of a code is a surface word in other letters exactly if the code is orientable or
of genus zero. -/
theorem exists_surfaceRelator_eq_map_surfaceWord_iff (c : SurfaceCode) :
    (∃ (g : ℕ) (f : Fin g × Fin 2 → ℕ),
      surfaceRelator c = (FlatConnection.surfaceWord g).map (Prod.map f id)) ↔
      c.1 = true ∨ c.2 = 0 := by
  obtain ⟨ε, n⟩ := c
  constructor
  · rintro ⟨g, f, h⟩
    by_contra! hc
    obtain ⟨rfl, hn⟩ : ε = false ∧ n ≠ 0 := by simpa using hc
    have h0 : (0, true) ∈ surfaceRelator (false, n) := by
      simp [surfaceRelator]; omega
    rw [h] at h0
    obtain ⟨⟨p, e⟩, hp, -⟩ := List.mem_map.1 h0
    obtain ⟨i, -, -⟩ := List.mem_flatMap.1 hp
    have h1 : (f (i, 0), false) ∈ surfaceRelator (false, n) := by
      rw [h]
      exact List.mem_map.2 ⟨((i, 0), false), by simp [FlatConnection.surfaceWord], rfl⟩
    simp [surfaceRelator] at h1
  · rintro (h | h)
    · obtain rfl : ε = true := h
      exact ⟨n, handleIndex, surfaceRelator_true_eq_map_surfaceWord n⟩
    · obtain rfl : n = 0 := h
      exact ⟨0, fun _ => 0, by simp [surfaceRelator, FlatConnection.surfaceWord]⟩

end Published2.Links.SurfaceWord

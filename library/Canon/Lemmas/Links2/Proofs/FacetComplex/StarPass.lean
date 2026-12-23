/-
Starring a list of facets in one pass and the official stellar subdivision.
-/
import Canon.Lemmas.Links2.Proofs.FacetComplex.Star
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.PathKernel

/-!
# Starring in one pass is stellar subdivision

`VolumeConjecture.Expansion.PathKernel.starPass` walks once along a list of facets, stars the list
at a new vertex and hands the result on. It stops if the vertex is not new. The complex of its
result is the official stellar subdivision of the complex of the list.

## Main statements

* `Published2.Links.FacetComplex.starPass_eq_bind`: what is done with the result comes after it.
* `Published2.Links.FacetComplex.map_complexOf_starPass`: the result is the stellar subdivision.
-/

open Canon.FacetComplex VolumeConjecture.Expansion.PathKernel

namespace Published2.Links.FacetComplex

/-- Starring in one pass, by the facets that contain the new vertex. -/
theorem starPass_eq {α : Type} (m b : ℕ) (ps L : List ℕ) (k : List ℕ → Option α) :
    starPass m b ps L k = if ∀ t ∈ L, t &&& b = 0 then k (Kernel.starBits m b ps L) else none := by
  induction L generalizing k with
  | nil => simp [starPass, Kernel.starBits]
  | cons t L ih =>
    change Bool.rec (motive := fun _ => Option α) none
      (Bool.rec (motive := fun _ => Option α) (starPass m b ps L _) (starPass m b ps L _)
        (Nat.beq (m &&& t) m)) (Nat.beq (t &&& b) 0) =
      if _ then k (Bool.rec (motive := fun _ => List ℕ) _ _ (Nat.beq (m &&& t) m)) else none
    rw [ih, ih]
    by_cases hb : t &&& b = 0
    · have hb' : Nat.beq (t &&& b) 0 = true := by rw [Nat.beq_eq, hb]
      rw [hb']
      cases Nat.beq (m &&& t) m <;> simp [hb] <;> rfl
    · have hb' : Nat.beq (t &&& b) 0 = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]
        exact hb
      simp [hb', hb]

/-- What is done with the starred list comes after the pass. -/
theorem starPass_eq_bind {α : Type} (m b : ℕ) (ps L : List ℕ) (k : List ℕ → Option α) :
    starPass m b ps L k = (starPass m b ps L some).bind k := by
  rw [starPass_eq, starPass_eq]
  split <;> rfl

/-- **Starring in one pass is stellar subdivision**: for a face with the vertices `σ` and a vertex
`w` the pass gives the facets of the official stellar subdivision on this face with new vertex `w`,
and nothing if `w` is already a vertex of the complex. -/
theorem map_complexOf_starPass (w : ℕ) (σ L : List ℕ) [Decidable ({w} ∈ (complexOf L).faces)] :
    (starPass (Kernel.mask σ) (2 ^ w) (σ.map (2 ^ ·)) L some).map complexOf =
      if {w} ∈ (complexOf L).faces then none
      else some ((complexOf L).stellarSubdivisionB σ.toFinset w) := by
  have hw : {w} ∈ (complexOf L).faces ↔ ¬∀ t ∈ L, t &&& 2 ^ w = 0 := by
    simp only [mem_complexOf, Finset.singleton_nonempty, Finset.mem_singleton, forall_eq, true_and,
      not_forall, exists_prop]
    refine exists_congr fun t => and_congr_right fun _ => ?_
    rw [Nat.and_two_pow]
    cases t.testBit w <;> simp
  rw [starPass_eq, ← complexOf_kernelStar]
  by_cases h : ∀ t ∈ L, t &&& 2 ^ w = 0
  · rw [if_pos h, if_neg fun h' => hw.1 h' h, Option.map_some, Kernel.star, Kernel.map_eq]
    rfl
  · rw [if_neg h, if_pos (hw.2 h)]
    rfl

end Published2.Links.FacetComplex

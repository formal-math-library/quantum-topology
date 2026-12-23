/-
The map of skeins that embeddings induce.
-/
import Canon.Lemmas.Homfly.DisjointUnion

/-!
# The map of skeins that embeddings induce

* `Homfly.ClosedSkein.eq_pushMap_iff`: it is the only multilinear map that takes framed links to the
  union of their images.
-/

namespace Homfly.ClosedSkein

open Set

variable {k : ℕ} {F : Fin k → Set ℂ} {F' : Set ℂ} {R : Type*} [CommRing R]
  {E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **The map of skeins that embeddings `E i` induce** is the only multilinear map that takes the
classes of framed links `D i` to the class of the union of their images `E i (D i)`, with the
framings carried along by the differentials. -/
theorem eq_pushMap_iff (hE : IsEmbeddingFamily F F' E) {x v : Rˣ} {z : R}
    {f : MultilinearMap R (fun i => ClosedSkein (F i) x v z) (ClosedSkein F' x v z)} :
    f = pushMap hE x v z ↔ ∀ (D : ∀ i, ClosedLink (F i)) (L : ClosedLink F'),
      L.1.points = ⋃ i, pushPoints (E i) '' (D i).1.points →
        f (fun i => mk x v z (D i)) = mk x v z L := by
  have hp (D : ∀ i, ClosedLink (F i)) := hE.points_pushUnion fun i => (D i).2
  refine ⟨?_, fun h => multilinear_ext fun D => ?_⟩
  · rintro rfl D L h
    rw [pushMap_mk]
    exact mk_eq_of_points_eq ((hp D).trans h.symm)
  · rw [pushMap_mk]
    exact h D (hE.push D) (hp D)

end Homfly.ClosedSkein

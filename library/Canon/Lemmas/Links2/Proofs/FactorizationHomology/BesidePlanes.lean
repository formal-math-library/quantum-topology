/-
Embeddings of planes beside planes that are kept.
-/
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Beside
import Canon.Published2.DiscEmbeddings.Union

/-!
# Embeddings beside planes that are kept

The proofs let an embedding of planes act on the first planes of a larger family and keep the other
planes, `FactorizationHomology.Bridge.besideEmbedding`.  This is the official disjoint union of the
embedding with the identity of the other planes.

## Main result

* `Published2.Links.FactorizationHomology.besideEmbedding_eq_union`
-/

namespace Published2.Links.FactorizationHomology

open _root_.FactorizationHomology.Bridge _root_.FactorizationHomology.Disk2Op

variable {m n m' n' : ℕ}

/-- The plane into which a plane goes, when the numbers of planes are written differently. -/
theorem index_cast (hm : m = m') (hn : n = n') (f : PlanesEmbedding m n) (i : Fin m') :
    (cast (congrArg₂ PlanesEmbedding hm hn) f).index i = (f.index (i.cast hm.symm)).cast hn := by
  subst hm hn
  rfl

/-- The map of a plane, when the numbers of planes are written differently. -/
theorem map_cast (hm : m = m') (hn : n = n') (f : PlanesEmbedding m n) (i : Fin m') :
    (cast (congrArg₂ PlanesEmbedding hm hn) f).map i = f.map (i.cast hm.symm) := by
  subst hm hn
  rfl

/-- **Planes that are kept.**  For every embedding `f` of `m` planes in `n` planes and every number
`r`, the embedding of the proofs that acts by `f` on the first planes and keeps `r` others is the
official disjoint union of `f` and the identity of `r` planes. -/
theorem besideEmbedding_eq_union (r : ℕ) (f : PlanesEmbedding m n) :
    besideEmbedding r f = cast (congrArg₂ PlanesEmbedding (Nat.add_comm m r) (Nat.add_comm n r))
      (DiscEmbeddings.union f (PlanesEmbedding.refl r)) := by
  have h (i : Fin (r + m)) : (besideEmbedding r f).index i =
      ((DiscEmbeddings.union f (PlanesEmbedding.refl r)).index (i.cast (Nat.add_comm r m))).cast
        (Nat.add_comm n r) ∧ (besideEmbedding r f).map i =
      (DiscEmbeddings.union f (PlanesEmbedding.refl r)).map (i.cast (Nat.add_comm r m)) := by
    obtain ⟨i, rfl⟩ : ∃ j : Fin (m + r), j.cast (Nat.add_comm m r) = i :=
      ⟨i.cast (Nat.add_comm r m), rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [besideEmbedding, DiscEmbeddings.union, firstPlace, Fin.ext_iff]
    · simp [besideEmbedding, DiscEmbeddings.union, keptPlace, Fin.ext_iff, PlanesEmbedding.refl]
  refine PlanesEmbedding.ext' (funext fun i => (h i).1.trans ?_) (funext fun i => (h i).2.trans ?_)
  · exact (index_cast (Nat.add_comm m r) (Nat.add_comm n r) _ i).symm
  · exact (map_cast (Nat.add_comm m r) (Nat.add_comm n r) _ i).symm

end Published2.Links.FactorizationHomology

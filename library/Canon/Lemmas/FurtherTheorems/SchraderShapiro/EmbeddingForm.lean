/-
The embedding of the Drinfeld double of a quantum Borel subalgebra by its values.
-/
import Canon.Lemmas.FurtherTheorems.SchraderShapiro.OrderedImages
import Canon.Lemmas.QuantumGroup.ClusterRealisation.EmbeddingValues

/-!
# The embedding of `D_q(𝔟)` in `D_n` by its values

Schrader and Shapiro give the embedding of the Drinfeld double by its values on the generators
`E i`, `K i`, `F (θ i)` and `K' (θ i)`: sums of ordered products along the paths of the quiver.

## Main result

* `FurtherTheorems.SchraderShapiro.eq_embedding_iff`: an algebra map is the embedding of the library
  exactly if it has these values.
-/

namespace FurtherTheorems.SchraderShapiro

open QuantumGroup QuantumGroup.ClusterRealisation

variable {n : ℕ} {k : Type*} [Field k] (v : kˣ) (I : {I : k // I * I = -1})

/-- An algebra map from `D_q(𝔟)` to `D_n` is the embedding exactly if, for the paths `V i` and
`Λ i` of the quiver, it sends `E i` to `√(-1)` times the sum of the `q ^ j` times the product of
the first `j + 1` vertices of `V i`, without the whole path, `K i` to `q ^ (2 i)` times the
product of all its vertices, and `F (θ i)` and `K' (θ i)` to the same for `Λ i`; here `i` counts
from one. -/
theorem eq_embedding_iff (ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n) :
    ι = (embedding v I).1 ↔ ∀ i : Fin n,
      ι (BorelDouble.E k (v ^ 2) n i) = (I : k) • ∑ j ∈ Finset.range (2 * (i : ℕ) + 2),
          ((v ^ 2 : kˣ) : k) ^ j • pathProduct v i false (j + 1) ∧
        ι (BorelDouble.K k (v ^ 2) n i) =
          ((v ^ 2 : kˣ) : k) ^ (2 * (i : ℕ) + 2) • pathProduct v i false (2 * (i : ℕ) + 3) ∧
        ι (BorelDouble.F k (v ^ 2) n i.rev) = (I : k) • ∑ j ∈ Finset.range (2 * (i : ℕ) + 2),
          ((v ^ 2 : kˣ) : k) ^ j • pathProduct v i true (j + 1) ∧
        ι (BorelDouble.K' k (v ^ 2) n i.rev) =
          ((v ^ 2 : kˣ) : k) ^ (2 * (i : ℕ) + 2) • pathProduct v i true (2 * (i : ℕ) + 3) := by
  simp only [← imageE_eq_orderedSum v _ I, ← imageK_eq_pathProduct,
    ← imageF_rev_eq_orderedSum v _ I, ← imageK'_rev_eq_pathProduct]
  constructor
  · rintro rfl i
    exact ⟨(embedding_values v I i).1, (embedding_values v I i).2.2.1,
      (embedding_values v I i.rev).2.1, (embedding_values v I i.rev).2.2.2⟩
  intro h
  have hF (i : Fin n) : ι (BorelDouble.F k (v ^ 2) n i) = imageF v I i := by
    simpa only [Fin.rev_rev] using (h i.rev).2.2.1
  have hK' (i : Fin n) : ι (BorelDouble.K' k (v ^ 2) n i) = imageK' v i := by
    simpa only [Fin.rev_rev] using (h i.rev).2.2.2
  have hrel {a b : FreeAlgebra k (BorelDouble.Gen n)} (r : BorelDouble.Rel k (v ^ 2) n a b) :
      BorelDouble.mk k (v ^ 2) n a = BorelDouble.mk k (v ^ 2) n b := RingQuot.mkAlgHom_rel k r
  have hinv {a b : BorelDouble k (v ^ 2) n} (hba : b * a = 1) (hab : a * b = 1)
      (ha : ι a = (embedding v I).1 a) : ι b = (embedding v I).1 b :=
    left_inv_eq_right_inv (a := ι a) (by rw [← map_mul, hba, map_one])
      (by rw [ha, ← map_mul, hab, map_one])
  refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun g => ?_))
  change ι (BorelDouble.mk k _ n (FreeAlgebra.ι k g)) =
    (embedding v I).1 (BorelDouble.mk k _ n (FreeAlgebra.ι k g))
  cases g with
  | E i => exact (h i).1.trans (embedding_mk v I (.E i)).symm
  | F i => exact (hF i).trans (embedding_mk v I (.F i)).symm
  | K i => exact (h i).2.1.trans (embedding_mk v I (.K i)).symm
  | K' i => exact (hK' i).trans (embedding_mk v I (.K' i)).symm
  | Kinv i =>
    exact hinv (a := BorelDouble.K k _ n i)
      ((map_mul _ _ _).symm.trans ((hrel (.Kinv_K i)).trans (map_one _)))
      ((map_mul _ _ _).symm.trans ((hrel (.K_Kinv i)).trans (map_one _)))
      ((h i).2.1.trans (embedding_mk v I (.K i)).symm)
  | K'inv i =>
    exact hinv (a := BorelDouble.K' k _ n i)
      ((map_mul _ _ _).symm.trans ((hrel (.K'inv_K' i)).trans (map_one _)))
      ((map_mul _ _ _).symm.trans ((hrel (.K'_K'inv i)).trans (map_one _)))
      ((hK' i).trans (embedding_mk v I (.K' i)).symm)

end FurtherTheorems.SchraderShapiro

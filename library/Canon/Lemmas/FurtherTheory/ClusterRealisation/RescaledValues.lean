/-
The values of the rescaled Schrader–Shapiro embeddings.
-/
import Canon.QuantumGroup.ClusterRealisation.Embedding
import Canon.QuantumGroup.ClusterRealisation.Embedding.Rescaled

/-!
# The values of the rescaled embeddings

The maps `FurtherTheory.ClusterRealisation.rescaledEmbedding v c` have `c` and `-c⁻¹` in the place
of the two factors `√(-1)` of the Schrader–Shapiro embedding; for `c = √(-1)` they are this
embedding.
-/

namespace FurtherTheory.ClusterRealisation

open QuantumGroup QuantumGroup.ClusterRealisation

variable {k : Type*} [Field k] (v c : kˣ) {n : ℕ}

/-- The values on the generators: `c` times the path sums for the `E i`, `-c⁻¹` times those for the
`F i`, and the monomials of the whole paths for the `K i`, `K' i`. -/
theorem rescaledEmbedding_values (i : Fin n) :
    (rescaledEmbedding v c).1 (BorelDouble.E k (v ^ 2) n i) = (c : k) • pathImage v false i ∧
      (rescaledEmbedding v c).1 (BorelDouble.F k (v ^ 2) n i.rev) =
        (-((c⁻¹ : kˣ) : k)) • pathImage v true i ∧
      (rescaledEmbedding v c).1 (BorelDouble.K k (v ^ 2) n i) = imageK v i ∧
      (rescaledEmbedding v c).1 (BorelDouble.K' k (v ^ 2) n i) = imageK' v i := by
  have h : ∀ x, (rescaledEmbedding v c).1 (BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k x)) =
      rescaledGen v c x :=
    fun x => (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ x)
  refine ⟨h (.E i), (h (.F i.rev)).trans ?_, h (.K i), h (.K' i)⟩
  rw [rescaledGen, Fin.rev_rev]

/-- For a factor `c = √(-1)` the rescaled embedding
`FurtherTheory.ClusterRealisation.rescaledEmbedding` is the Schrader–Shapiro embedding
`QuantumGroup.ClusterRealisation.embedding`. -/
theorem rescaledEmbedding_eq_embedding (I : {I : k // I * I = -1}) (hc : (c : k) = I) :
    (@rescaledEmbedding k _ v c n).1 = (embedding v I).1 := by
  have hI : -((c⁻¹ : kˣ) : k) = I := by
    rw [← hc, neg_eq_iff_eq_neg]
    exact Units.inv_eq_of_mul_eq_one_right (by rw [mul_neg, hc, I.2, neg_neg])
  have h : rescaledGen (n := n) v c = embeddingGen v I := by
    funext x
    cases x with
    | E i => exact congrArg (· • pathImage v false i) hc
    | F i => exact congrArg (· • pathImage v true i.rev) hI
    | _ => rfl
  exact congrArg (RingQuot.liftAlgHom k) (Subtype.ext (congrArg (FreeAlgebra.lift k) h))

/-- The map is injective for every factor where `v` is no root of unity. -/
theorem rescaledEmbedding_injective_of_generic
    (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) :
    Function.Injective (rescaledEmbedding (n := n) v c).1 :=
  (rescaledEmbedding v c).2 (by
    rw [Units.val_pow_eq_pow_val, ← pow_mul]
    exact hv _ (by norm_num))

end FurtherTheory.ClusterRealisation

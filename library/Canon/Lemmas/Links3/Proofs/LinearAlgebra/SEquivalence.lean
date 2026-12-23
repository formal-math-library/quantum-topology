import Canon.Lemmas.SEquivalence.Moves
import Canon.Published3.Knot.SeifertEnlargement

/-!
# S-equivalence on arbitrary finite index sets

Some proofs enlarge square integer matrices that are indexed by any finite set, and prove facts for
every equivalence that is closed under congruences and enlargements.  After a numbering of the
indices the enlargements are the official ones, and S-equivalence is the least closed equivalence.

## Main results

* `Published3.Links.SEquivalence.enlargeCol_agreement`
* `Published3.Links.SEquivalence.enlargeRow_agreement`
* `Published3.Links.SEquivalence.isSEquivalent_iff_forall_isSEquivClosed`
-/

open Matrix

namespace Published3.Links.SEquivalence

variable {ι : Type} {n : ℕ}

/-- The numbering of an enlarged set of indices in which the two new ones stand last. -/
def numbering (e : ι ≃ Fin n) : ι ⊕ Fin 2 ≃ Fin (n + 2) :=
  (e.sumCongr (Equiv.refl (Fin 2))).trans finSumFinEquiv

/-- **Column enlargements.** After any numbering of the indices, the enlargement by a column is the
official one. -/
theorem enlargeCol_agreement (A : Matrix ι ι ℤ) (ξ : ι → ℤ) (e : ι ≃ Fin n) :
    (enlargeCol A ξ).reindex (numbering e) (numbering e) =
      columnEnlargement (A.reindex e e) (ξ ∘ e.symm) := by
  refine Matrix.ext fun i j => ?_
  obtain ⟨i, rfl⟩ := (numbering e).surjective i
  obtain ⟨j, rfl⟩ := (numbering e).surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [columnEnlargement, numbering, enlargeCol]

/-- **Row enlargements.** After any numbering of the indices, the enlargement by a row is the
official one. -/
theorem enlargeRow_agreement (A : Matrix ι ι ℤ) (ξ : ι → ℤ) (e : ι ≃ Fin n) :
    (enlargeRow A ξ).reindex (numbering e) (numbering e) =
      rowEnlargement (A.reindex e e) (ξ ∘ e.symm) :=
  congrArg transpose (enlargeCol_agreement A.transpose ξ e)

/-- **S-equivalence is the least closed equivalence.**  Two matrices are S-equivalent exactly when
every equivalence that is closed under congruences and enlargements relates them.  S-equivalence
itself, carried to all finite index sets, is closed: `Matrix.isSEquivClosed_sEquivalent`. -/
theorem isSEquivalent_iff_forall_isSEquivClosed {m : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (W : Matrix (Fin m) (Fin m) ℤ) :
    V.IsSEquivalent W ↔
      ∀ R : ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι ι ℤ → Matrix κ κ ℤ → Prop,
        IsSEquivClosed R → R V W :=
  ⟨fun h _ hR => h.rel hR, fun h => IsSEquivalent.of_rel (h _ isSEquivClosed_sEquivalent)⟩

end Published3.Links.SEquivalence

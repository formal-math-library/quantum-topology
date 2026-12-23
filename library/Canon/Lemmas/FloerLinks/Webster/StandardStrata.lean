/-
The standard stratification of the tensor product algebra along its last red strand.
-/
import Canon.Lemmas.FloerLinks.Webster.StandardBases
import Canon.Lemmas.FloerLinks.Webster.StandardDimension
import Canon.Lemmas.FloerLinks.Webster.StandardExact
import Canon.Lemmas.KLR.TensorProductFlip

/-!
# The stratification of `T^λ` along the last red strand

The triples of `T^λ_ν`, with at least one red strand, are ranked by the number of black strands on
the right of the last red strand. When the layers of this ranking have bases, `T^λ_ν` is standardly
stratified by it, and standardization is exact, the reflection of diagrams fixing the
idempotents.

## Main results

* `FloerLinks.Webster.lastRedStratification`
* `FloerLinks.Webster.projective_lastRedStandardBimodule`
-/

universe u v

open MulOpposite CategoryTheory KLR KLR.TensorProductAlgebra

noncomputable section

namespace FloerLinks.Webster

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin (l + 1) → I → ℕ) {ν : Multiset I}

/-- The number of black strands on the right of the last red strand. -/
def lastBlockCount (s : StendhalTriple lam ν) : ℕ :=
  Multiset.card ν - s.kappa (Fin.last l)

/-- A block has at most as many strands as there are black strands. -/
theorem lastBlockCount_lt (s : StendhalTriple lam ν) :
    lastBlockCount lam s < Multiset.card ν + 1 :=
  Nat.lt_succ_of_le (Nat.sub_le _ _)

/-- The idempotents of the triples are orthogonal. -/
theorem orthogonalIdempotents_idem :
    OrthogonalIdempotents (TensorProductAlgebra.idem Q lam : StendhalTriple lam ν → _) :=
  ⟨fun s => TensorProductAlgebra.idem_mul_idem Q lam s,
    fun _ _ h => TensorProductAlgebra.idem_mul_idem_of_ne Q lam h⟩

/-- The layers along the last red strand have bases. -/
def HasLastRedBases (ν : Multiset I) : Prop :=
  Ranked.HasLayerBases (TensorProductAlgebra.idem Q lam : StendhalTriple lam ν → _)
    (lastBlockCount lam) (Multiset.card ν + 1)

variable (hB : HasLastRedBases Q lam ν)

/-- The standard stratification of `T^λ_ν` along the last red strand. -/
def lastRedStratification : StandardStratification (TensorProductAlgebra Q lam ν) :=
  Ranked.stratification (orthogonalIdempotents_idem Q lam) (TensorProductAlgebra.sum_idem Q lam)
    (lastBlockCount_lt lam) hB

/-- The reflection of diagrams, as a ring isomorphism with the opposite algebra. -/
def flipRingEquiv : TensorProductAlgebra Q lam ν ≃+* (TensorProductAlgebra Q lam ν)ᵐᵒᵖ :=
  { (TensorProductAlgebra.flipHom Q lam).toRingHom with
    invFun := fun a => TensorProductAlgebra.flip Q lam a.unop
    left_inv := fun a => TensorProductAlgebra.flip_flip Q lam a
    right_inv := fun a => unop_injective (TensorProductAlgebra.flip_flip Q lam a.unop) }

/-- The reflection fixes the idempotents of the strata. -/
theorem flipRingEquiv_rankIdem (q : ℕ) :
    flipRingEquiv Q lam (ν := ν)
        (Ranked.rankIdem (TensorProductAlgebra.idem Q lam) (lastBlockCount lam) q) =
      op (Ranked.rankIdem (TensorProductAlgebra.idem Q lam) (lastBlockCount lam) q) := by
  simp only [Ranked.rankIdem, map_sum, Finset.op_sum]
  exact Finset.sum_congr rfl fun s _ => unop_injective (TensorProductAlgebra.flip_idem Q lam s)

/-- **Proposition 5.7 along the last red strand**: the bimodules of the strata are projective on
the right, so standardization is exact. -/
theorem projective_lastRedStandardBimodule (q : Fin (lastRedStratification Q lam hB).length) :
    Module.Projective ((lastRedStratification Q lam hB).StratumRing q)ᵐᵒᵖ
      ((lastRedStratification Q lam hB).standardBimodule q) :=
  projective_standardBimodule_of_antiautomorphism _ (flipRingEquiv Q lam)
    (fun j => flipRingEquiv_rankIdem Q lam j) q

end FloerLinks.Webster

end

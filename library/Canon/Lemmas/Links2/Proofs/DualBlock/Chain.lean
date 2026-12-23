import Canon.Lemmas.Links2.DualBlockChain
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DualBlockSigns
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SimplicialCells

/-!
# Dual blocks as chains

The proofs on the duality of torsions define the dual block of a face as a chain of sequences of
faces, for any numbers `d` in the place of the incidence numbers and any numbers `o` in the place of
the coefficients of a cycle.  The official dual block `Published2.DualBlock.chain` in a simplicial
complex is the case where `d` are the incidence numbers of the faces and `o` the coefficients of a
chain of the complex.

## Main results

* `Published2.Links.DualBlock.simplexIncidence_eq`: the incidence numbers agree.
* `Published2.Links.DualBlock.mapDomain_chain`: the dual blocks agree.
-/

noncomputable section

namespace Published2.Links.DualBlock

open AbstractSimplicialComplex OrderComplex

/-- **Incidence numbers.** The incidence numbers of the proofs are the official ones, for all finite
sets of ordered vertices. -/
theorem simplexIncidence_eq {V : Type} [LinearOrder V] (r s : Finset V) :
    Canon.simplexIncidence r s = incidence r s :=
  Finset.sum_filter _ _

variable {V : Type*} [LinearOrder V] {K : AbstractSimplicialComplex V} [Fintype K.faces]
  {R : Type*} [CommRing R]

/-- **Dual blocks.** Let `K` be a finite simplicial complex with ordered vertices and `γ` a chain of
`K`.  The official block dual to a face `s` is a chain of flags of faces.  As a chain of sequences
of faces it is the dual block of the proofs for the incidence numbers of `K` and the coefficients of
`γ`. -/
theorem mapDomain_chain {n : ℕ} (γ : K.Simplex n →₀ R) (s : K.faces) (j : ℕ) :
    Finsupp.mapDomain (α := (orderedComplex K.faces).OrderedSimplex j) Subtype.val
        (DualBlock.chain γ s j) =
      Canon.dualBlock (fun r t : K.faces => (incidence r.1 t.1 : R))
        (fun t => γ.mapDomain Simplex.vertices t.1) j s := by
  ext f
  rw [Canon.dualBlock_apply]
  by_cases hf : StrictMono f
  · refine (Finsupp.mapDomain_apply Subtype.val_injective _ (ofStrictMono f hf)).trans ?_
    refine (DualBlock.coeff_apply γ s (ofStrictMono f hf)).trans ?_
    by_cases h : f 0 = s
    · rw [if_pos h, ← Int.cast_prod, ← zsmul_eq_mul]
      exact if_pos h
    · rw [if_neg h]
      exact if_neg h
  · have h0 : ∏ i : Fin j, (incidence (f i.castSucc).1 (f i.succ).1 : R) = 0 := by
      by_contra h
      refine hf (Fin.strictMono_iff_lt_succ.2 fun i => DualBlock.lt_of_incidence_ne_zero fun hi =>
        h (Finset.prod_eq_zero (Finset.mem_univ i) ?_))
      rw [hi, Int.cast_zero]
    rw [h0, zero_mul, ite_self]
    exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨t, ht⟩ => hf (ht ▸ strictMono t)

end Published2.Links.DualBlock

/-
Lisca's chains of weights: their lattices, their embeddings and their continued fractions.
-/
import Canon.Lemmas.Greene.StringLattice
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Fraction
import Canon.Published3.Lisca.ContinuedFraction
import Canon.Published3.Lisca.LinearLattice

/-!
# Chains of weights as linear lattices

The proof that slice two-bridge knots are ribbon works with strings of integers.  The Gram matrix of
a string is the one of a linear lattice, the string embeds when this lattice embeds in the standard
lattice of the same rank, and the pair of the string consists of the numerator and the denominator
of its continued fraction.

## Main results

* `Published3.Links.LiscaLattice.chainGram_eq`: the Gram matrices.
* `Published3.Links.LiscaLattice.embeds_iff`: the embeddings.
* `Published3.Links.LiscaLattice.ncfPair_eq`: the continued fractions.
-/

namespace Published3.Links.LiscaLattice

open Matrix Knot.SliceRibbon

/-- The Gram matrix of a string is the one of the linear lattice with these weights. -/
theorem chainGram_eq (a : List ℤ) : Lisca.chainGram a = Published3.Lisca.linearLattice a.get := by
  ext i j
  simp only [Lisca.chainGram, Published3.Lisca.linearLattice, Plumbing.Graph.linkingMatrix,
    neg_apply, of_apply, SimpleGraph.pathGraph_adj, Pi.neg_apply]
  split_ifs <;> simp

/-- The determinant of the Gram matrix of a string is the numerator of the string. -/
theorem det_chainGram (a : List ℤ) : (Lisca.chainGram a).det = (Lisca.ncfPair a).1 := by
  have h : ∀ l : List ℤ, Lisca.ncfPair l = (Greene.num l, Greene.den l) := fun l => by
    induction l with
    | nil => simp
    | cons x l ih => rw [Lisca.ncfPair_cons, ih, Greene.num_cons, Greene.den_cons]
  rw [h]
  exact Greene.det_chainMatrix a

/-- A string of weights that are at least two embeds exactly when the linear lattice with these
weights embeds in the standard lattice of the same rank. -/
theorem embeds_iff {a : List ℤ} (h2 : ∀ x ∈ a, 2 ≤ x) : Lisca.Embeds a ↔
    Published3.Lisca.EmbedsInStandard (Published3.Lisca.linearLattice a.get) a.length := by
  rw [← chainGram_eq]
  constructor
  · rintro ⟨M, hM⟩
    have hf : ∀ x y, (x ᵥ* M) ⬝ᵥ (y ᵥ* M) = x ⬝ᵥ Lisca.chainGram a *ᵥ y := fun x y => by
      rw [← hM, ← mulVec_mulVec, mulVec_transpose, dotProduct_mulVec]
    refine ⟨M.vecMulLinear.toAddMonoidHom, (injective_iff_map_eq_zero _).2 fun x hx => ?_, hf⟩
    have h0 : 0 < (Lisca.chainGram a).det := by
      rw [det_chainGram]
      exact (Lisca.ncfPair_lt h2).1.trans_lt (Lisca.ncfPair_lt h2).2.1
    refine eq_zero_of_vecMul_eq_zero h0.ne' (dotProduct_eq _ _ fun y => ?_)
    rw [← dotProduct_mulVec, ← hf, show x ᵥ* M = 0 from hx, zero_dotProduct, zero_dotProduct]
  · rintro ⟨f, -, hf⟩
    refine ⟨of fun i => f (Pi.single i 1), ?_⟩
    ext i j
    have h := hf (Pi.single i 1) (Pi.single j 1)
    rwa [single_one_dotProduct, mulVec_single_one] at h

/-- The pair of a string is the numerator and the denominator of its continued fraction, when the
string is not empty and its entries are at least two. -/
theorem ncfPair_eq {a : List ℤ} (h : a ≠ []) (h2 : ∀ x ∈ a, 2 ≤ x) : Lisca.ncfPair a =
    ((Published3.Lisca.negContFrac a).num, ((Published3.Lisca.negContFrac a).den : ℤ)) := by
  have hc : ∀ l, Plumbing.chainPair l = Lisca.ncfPair l := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => rw [Plumbing.chainPair, ih, Lisca.ncfPair_cons]
  obtain ⟨p', q', hd, -⟩ := Lisca.exists_ncfPair_concat a
  have hcop : Nat.Coprime (Lisca.ncfPair a).1.natAbs (Lisca.ncfPair a).2.natAbs :=
    Int.isCoprime_iff_gcd_eq_one.1 ⟨-q', p', by linear_combination hd⟩
  have hpos := (Lisca.ncfPair_lt h2).2.2 h
  rw [Published3.Lisca.negContFrac, Plumbing.chainFraction, hc,
    Rat.num_div_eq_of_coprime hpos hcop, Rat.den_div_eq_of_coprime hpos hcop]

end Published3.Links.LiscaLattice

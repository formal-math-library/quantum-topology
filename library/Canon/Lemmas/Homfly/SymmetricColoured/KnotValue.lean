/-
Values of the quantum invariant of a framed knot through one braid word for all ranks.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.Formula
import Canon.Lemmas.QHolonomic.SimpleLie.Endgame
import Canon.Lemmas.QuantumInvariant.LongKnotAction
import Canon.Lemmas.QuantumInvariant.TorusKnot.TensorPowerRep
import Canon.Lemmas.ReshetikhinTuraev.KnotFraming

/-!
# The values of a knot with framing zero through one braid word

A knot with framing zero is the blackboard framed closure of one braid word of writhe zero, and
for every Cartan datum, parameter and colour the value of its quantum invariant is the state sum
of that word.  In type `A` this state sum is the quantum trace of an intertwiner of a tensor
power, to which `Homfly.SymColour.trace_twoRho_mul_eq_colouredSum` applies.

## Main results

* `Homfly.SymColour.exists_word_of_framing_eq_zero`: the word.
* `Homfly.SymColour.isLinkValue_eq_wordTrace`: the values on it.
* `Homfly.SymColour.wordTrace_eq_colouredSum`: the state sum as `colouredSum`.
-/

open scoped Manifold

noncomputable section

namespace Homfly.SymColour

open QuantumGroup QuantumInvariant IsLinkValue

/-- A knot with framing zero is the framed closure of a word of writhe zero whose permutation
has one cycle. -/
theorem exists_word_of_framing_eq_zero
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : L.framing 0 = 0) :
    ∃ (k : ℕ) (u : List (Fin (k - 1) × Bool)) (e : Fin 1 → ReshetikhinTuraev.Component u),
      0 < k ∧ Braid.IsFramedClosure u L e ∧
        (∀ i j : Fin k, (Braid.strandPerm u).SameCycle i j) ∧ wordWrithe u = 0 := by
  obtain ⟨k, u, e, hfc⟩ := L.exists_isFramedClosure
  obtain ⟨f, L₀, hcb, -, he, hfr⟩ := id hfc
  have hcyc : ∀ i j : Fin k, (Braid.strandPerm u).SameCycle i j := by
    intro i j
    obtain ⟨c, hc, -⟩ := hcb.1 i
    obtain ⟨c', hc', -⟩ := hcb.1 j
    rw [Subsingleton.elim c 0] at hc
    rw [Subsingleton.elim c' 0] at hc'
    exact hc.symm.trans hc'
  exact ⟨k, u, e, (f 0).pos, hfc, hcyc, by
    rw [← ReshetikhinTuraev.linkingMatrix_self_eq_wordWrithe u hcyc (e 0), ← hfr 0, hL]⟩

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ}

/-- A value of a knot presented by a word is the state sum of the word on every irreducible
module of the colour. -/
theorem isLinkValue_eq_wordTrace
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {k : ℕ}
    {u : List (Fin (k - 1) × Bool)} {e : Fin 1 → ReshetikhinTuraev.Component u}
    (hfc : Braid.IsFramedClosure u L e)
    (hcyc : ∀ i j : Fin k, (Braid.strandPerm u).SameCycle i j) {wt : I → ℤ} {x : K}
    (hx : IsLinkValue C s L (fun _ => wt) x) {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
    (hρ : IsHighestWeightSum C s ρ (fun _ => wt)) {w₀ : List I} (hw₀ : C.IsLongestWord w₀) :
    x = wordTrace C s ρ w₀ u := by
  classical
  obtain ⟨f, -, -, -, he, -⟩ := id hfc
  obtain ⟨hs, -, -, -, -, N, ρ₁, col, hρ₁, hcol, w₁, hw₁, -⟩ := id hx
  have hq := pow_index_pow_ne_one C s hw₀.isFiniteType hs
  have hy : IsLinkValue C s L (fun _ => wt)
      (braidValue C s ρ₁ col (braiding C s ρ₁ ρ₁ w₁) u fun j μ =>
        if ∃ c : Fin 1, e c = j ∧ wt = μ then 1 else 0) :=
    ⟨hs, k, u, e, hfc, N, ρ₁, col, hρ₁, hcol, w₁, hw₁, rfl⟩
  rw [IsLinkValue.unique hx hy]
  obtain ⟨ρ', -, hρ', hval⟩ := exists_blockRep C s ρ₁ hq col hρ₁ wt
  have : Nonempty {a : Fin N // col a = wt} := by
    obtain ⟨a, ha⟩ := hcol 0
    exact ⟨⟨a, ha⟩⟩
  rw [hval w₁ hw₁ k u _ (fun j μ => by
      have hj : e 0 = j := by
        induction j using Quotient.inductionOn with
        | _ a => rw [he 0]; exact Quotient.sound (hcyc (f 0) a)
      by_cases hμ : μ = wt
      · rw [if_pos hμ, if_pos ⟨0, hj, hμ.symm⟩]
      · rw [if_neg hμ, if_neg]
        rintro ⟨c, -, h⟩
        exact hμ h.symm)]
  exact wordTrace_eq_of_isHighestWeightSum C s ρ' hq wt ρ hρ' hρ w₁ w₀ hw₁ hw₀ u

open CartanDatum in
/-- **The state sum as `colouredSum`.**  If the operator of a word on the tensor power of a
highest weight module of type `A_m` has the weight traces of the monomials, and the singular
vectors have at most `k` rows, its state sum is `colouredSum` at `a = v ^ (m + 1)`. -/
theorem wordTrace_eq_colouredSum {m : ℕ} {s : Kˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (h2 : (2 : K) ≠ 0) (hs : ¬ IsOfFinOrder s)
    (ρ : Uq K (s ^ (typeA m).index) (RootDatum.rootLattice (typeA m)) →ₐ[K] Matrix ι ι K)
    {col : ι → Fin m → ℤ} (hρ : IsHighestWeightSum (typeA m) s ρ col) {w₀ : List (Fin m)}
    (hw₀ : (typeA m).IsLongestWord w₀) {k n : ℕ} (u : List (Fin (k - 1) × Bool))
    (htr : ∀ c : Fin (m + 1) → ℤ, ∑ i, c i = (k * n : ℕ) →
      Matrix.trace (weightProj (typeA m) s (tensorPowRep (typeA m) s ρ k) (typeAWeight m c) *
          wordOp (braiding (typeA m) s ρ ρ w₀) u) =
        weightTraceInt (s ^ (typeA m).index) n u c)
    (hsupp : ∀ μ, singularVectors (typeA m) s (tensorPowRep (typeA m) s ρ k) μ ≠ ⊥ →
      ∃ c : Fin (m + 1) → ℕ, Antitone c ∧ (∀ i : Fin (m + 1), k ≤ (i : ℕ) → c i = 0) ∧
        ∑ i, c i = k * n ∧ typeAWeight m (fun i => (c i : ℤ)) = μ) :
    wordTrace (typeA m) s ρ w₀ u =
      colouredSum (s ^ (typeA m).index) ((s ^ (typeA m).index) ^ ((m + 1 : ℕ) : ℤ)) n u := by
  have hq := pow_index_pow_ne_one _ s (isFiniteType_typeA m) hs
  obtain ⟨hE, hF, hK, -⟩ := isBraiding_braiding (typeA m) s hq ρ col hρ w₀ hw₀
  rw [wordTrace, ← tensorPowRep_K]
  exact trace_twoRho_mul_eq_colouredSum h2 hs
    (iSup_weightVectors_tensorPowRep (hρ.iSup_weightVectors_eq_top hq) k)
    (fun x => (isIntertwiner_wordOp hE hF hK u).commute_tensorPowRep x) u htr hsupp

end Homfly.SymColour

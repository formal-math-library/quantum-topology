import Canon.Lemmas.RootSystem.BraidRelation
import Canon.FurtherTheorems.SymmetricPair.RowParameters

/-!
# The parameter sets of a quantum symmetric pair as Kolb prints them

## Main results

* `FurtherTheorems.SymmetricPair.isRowAdmissible_iff_mem`: the parameters `c` and `s` are admissible
  exactly when `c` lies in Kolb's set `C` and `s` in his set `S`.
-/

namespace FurtherTheorems.SymmetricPair

open QuantumGroup

variable {I k : Type*} [Field k] {C : CartanDatum I} {X : Set I} {τ : Equiv.Perm I}
  {c s : {i // i ∉ X} → k}

/-- **Kolb's sets `C` and `S`.**  Let `N` be the set `I_ns` of the indices `i` outside `X` with
`τ i = i` and `α_i (h_l) = 0` for all `l` in `X`.  The parameters are admissible exactly when all
`c_i` are nonzero with `c_i = c_(τ i)` if `τ i ≠ i` and `(α_i, Θ α_i) = 0`, and `s_i ≠ 0` implies
that `i` lies in `N` and that `a i j` lies in `-2 ℕ` for every other `j` in `N`. -/
theorem isRowAdmissible_iff_mem {N : Set {i // i ∉ X}}
    (hN : N = {i : {i // i ∉ X} | τ i = i ∧ ∀ l ∈ X, C.cartan l i = 0}) :
    IsRowAdmissible C X τ c s ↔
      c ∈ {c : {i // i ∉ X} → k | (∀ i, c i ≠ 0) ∧ ∀ i j : {i // i ∉ X}, τ i = j → τ i ≠ i →
        (RootDatum.rootLattice C).pairing i (C.satakeTheta X τ (Finsupp.single (i : I) 1)) = 0 →
          c i = c j} ∧
      s ∈ {s : {i // i ∉ X} → k | ∀ i, s i ≠ 0 →
        i ∈ N ∧ ∀ j ∈ N \ {i}, ∃ n : ℕ, C.cartan i j = -2 * n} := by
  have hX (i : {i // i ∉ X}) : (∀ l ∈ X, C.cartan i l = 0) ↔ ∀ l ∈ X, C.cartan l i = 0 :=
    forall₂_congr fun l _ => ⟨C.cartan_eq_zero_symm, C.cartan_eq_zero_symm⟩
  have hE (i j : {i // i ∉ X}) (h : j ≠ i) :
      Even (C.cartan i j) ↔ ∃ n : ℕ, C.cartan i j = -2 * n := by
    have h0 := C.cartan_nonpos i j fun h' => h (Subtype.ext h'.symm)
    refine ⟨fun ⟨m, hm⟩ => ⟨m.natAbs, by lia⟩, fun ⟨n, hn⟩ => ⟨-n, by lia⟩⟩
  subst hN
  refine and_congr ⟨fun h => ⟨h.1, fun i j hj hi h0 => h.2.1 i j hj (hj ▸ hi) h0⟩,
    fun h => ⟨h.1, fun i j hj hi h0 => h.2 i j hj (hj ▸ hi) h0, fun i hi => absurd rfl hi⟩⟩ ?_
  refine forall₂_congr fun i _ => and_congr (and_congr_right' (hX i)) ?_
  refine forall_congr' fun j => ⟨fun h hj => (hE i j hj.2).1 (h hj.1.1 ((hX j).2 hj.1.2) hj.2),
    fun h h1 h2 h3 => (hE i j h3).2 (h ⟨⟨h1, (hX j).1 h2⟩, h3⟩)⟩

end FurtherTheorems.SymmetricPair

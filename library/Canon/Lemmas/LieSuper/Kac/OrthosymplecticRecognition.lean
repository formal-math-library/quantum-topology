/-
Recognition of `osp(M|2n)` from Chevalley generators.
-/
import Canon.Lemmas.LieSuper.Kac.MetrizedIsomorphism
import Canon.Lemmas.LieSuper.Kac.OrthosymplecticMetrized
import Canon.Lemmas.LieSuper.Kac.OspDatum
import Canon.Lemmas.LieSuper.Ladder.Equiv

/-!
# Recognition of `osp(M|2n)` from Chevalley generators

A simple Lie superalgebra that has Chevalley generators with the matrix and the parities of
Chevalley generators of the matrix model of `osp(M|2n)` is `osp(M|2n)`: the model is metrized by
its supertrace form, so the isomorphism theorem for Chevalley generators applies.

## Main results

* `LieSuperalgebraB.ofSubmodule_ospSubmodule_isOsp`: the matrix model is `osp(M|2n)`.
* `LieSuperalgebraB.CartanDatum.isOsp_of_hasGram_of_model`: the recognition, from any system of
  Chevalley generators of the model.
* `LieSuperalgebraB.CartanDatum.isOsp_of_hasGram_gramB`, `isOsp_of_hasGram_gramC`,
  `isOsp_of_hasGram_gramD`: over an algebraically closed field of characteristic zero, the
  recognition of `osp(2m+1|2n)`, `osp(2|2n)` and `osp(2m|2n)` from the Gram matrices of their
  distinguished simple roots.
-/

namespace LieSuperalgebraB

open Matrix

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L}

/-- The matrix model of `osp(M|2n)` is `osp(M|2n)`. -/
theorem ofSubmodule_ospSubmodule_isOsp (K : Type*) [Field K] (M n : ℕ) :
    (ofSubmodule (parityPart (R := K) (blockParity (Fin M) (Fin n ⊕ Fin n)))
      (ospSubmodule K M n) (ospSubmodule_closed K M n) (ospSubmodule_graded K M n)).IsOsp M
        (2 * n) :=
  (isOsp_two_mul_iff _ M n).2 (ofSubmodule_isSubquotientOf _ _ _ _)

/-- **Recognition of `osp(M|2n)` from Chevalley generators.**  A simple Lie superalgebra with
Chevalley generators whose matrix and parities are, up to rescaling of the rows, those of
Chevalley generators of the matrix model of `osp(M|2n)`, is `osp(M|2n)`. -/
theorem CartanDatum.isOsp_of_hasGram_of_model [CharZero K] {M n : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {G : Matrix ι ι K} {p : ι → ZMod 2}
    (d₀ : (ofSubmodule (parityPart (R := K) (blockParity (Fin M) (Fin n ⊕ Fin n)))
      (ospSubmodule K M n) (ospSubmodule_closed K M n) (ospSubmodule_graded K M n)).CartanDatum ι)
    (hd₀ : d₀.HasGram G p) (d : g.CartanDatum ι) (hs : g.IsSimple) (hd : d.HasGram G p) :
    g.IsOsp M (2 * n) := by
  obtain ⟨e, hp, hb⟩ := d.isIsomorphic_of_hasGram_of_isMetrized d₀ hs
    (ofSubmodule_ospSubmodule_isMetrized M n) hd hd₀
  exact (isOsp_two_mul_iff g M n).2 ((ofSubmodule_isSubquotientOf _ _ _ _).of_isIsomorphic
    ⟨e.symm, symm_mem_part_of_linearEquiv e hp, symm_bracket_of_linearEquiv e hb⟩)

section Recognition

variable [IsAlgClosed K] [CharZero K]

/-- **Recognition of `osp(2m+1|2n)`.**  A simple Lie superalgebra over an algebraically closed
field of characteristic zero with Chevalley generators whose matrix is, up to rescaling of the
rows, the Gram matrix of the distinguished simple roots of `osp(2m+1|2n)`, with the same
parities, is `osp(2m+1|2n)`. -/
theorem CartanDatum.isOsp_of_hasGram_gramB {m n : ℕ} (hn : 1 ≤ n)
    (d : g.CartanDatum (Fin (n + m))) (hs : g.IsSimple)
    (hd : d.HasGram (gramB K m n) (parityAt (n + m) (n - 1))) :
    g.IsOsp (2 * m + 1) (2 * n) := by
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_eq_mul_self (-1 : K)
  obtain ⟨d₀, hd₀⟩ :=
    (ofSubmodule_ospSubmodule_isOsp K (2 * m + 1) n).exists_cartanDatum_odd hI.symm hn
  exact d₀.isOsp_of_hasGram_of_model hd₀ d hs hd

/-- **Recognition of `osp(2|2n)`.**  A simple Lie superalgebra over an algebraically closed
field of characteristic zero with Chevalley generators whose matrix is, up to rescaling of the
rows, the Gram matrix of the distinguished simple roots of `osp(2|2n)`, with the same parities,
is `osp(2|2n)`. -/
theorem CartanDatum.isOsp_of_hasGram_gramC {n : ℕ} (hn : 1 ≤ n)
    (d : g.CartanDatum (Fin (n + 1))) (hs : g.IsSimple)
    (hd : d.HasGram (gramC K n) (parityAt (n + 1) 0)) : g.IsOsp 2 (2 * n) := by
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_eq_mul_self (-1 : K)
  obtain ⟨d₀, hd₀⟩ := (ofSubmodule_ospSubmodule_isOsp K 2 n).exists_cartanDatum_two hI.symm hn
  exact d₀.isOsp_of_hasGram_of_model hd₀ d hs hd

/-- **Recognition of `osp(2m|2n)`, `m ≥ 2`.**  A simple Lie superalgebra over an algebraically
closed field of characteristic zero with Chevalley generators whose matrix is, up to rescaling
of the rows, the Gram matrix of the distinguished simple roots of `osp(2m|2n)`, with the same
parities, is `osp(2m|2n)`. -/
theorem CartanDatum.isOsp_of_hasGram_gramD {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (d : g.CartanDatum (Fin (n + m))) (hs : g.IsSimple)
    (hd : d.HasGram (gramD K m n) (parityAt (n + m) (n - 1))) : g.IsOsp (2 * m) (2 * n) := by
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_eq_mul_self (-1 : K)
  obtain ⟨d₀, hd₀⟩ :=
    (ofSubmodule_ospSubmodule_isOsp K (2 * m) n).exists_cartanDatum_even hI.symm hm hn
  exact d₀.isOsp_of_hasGram_of_model hd₀ d hs hd

end Recognition

end LieSuperalgebraB

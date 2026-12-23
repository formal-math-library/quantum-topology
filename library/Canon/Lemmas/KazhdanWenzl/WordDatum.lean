import Canon.Lemmas.KazhdanWenzl.PieriSLnType
import Canon.Lemmas.KazhdanWenzl.WordPieriDet
import Canon.Lemmas.KazhdanWenzl.WordSemisimple

/-!
# The Pieri system of the comodules of `O_q(SL_n)` is of the type of `SL_n`

Let `k` be a field, `n ≥ 2` and `q` a unit of `k` such that `q ^ 2` is admissible (every
`q`-integer at `q ^ 2` is invertible). The comodules of words over `O_q(SL_n)` carry a Pieri
system for the vector comodule `V`, labelled by the Young diagrams with at most `n` rows
(`QuantumGroup.OqSL.wordPieri`).

## Main result

* `QuantumGroup.OqSL.isSLnType_wordPieri`: the system is of the type of `SL_n`
  (`KazhdanWenzl.IsSLnType`): every simple comodule is isomorphic to one of its objects, its
  object at the column of length `n` is the unit comodule, and there are non-zero maps between
  its objects only at levels that are congruent modulo `n`.
-/

universe u

open CategoryTheory MonoidalCategory KazhdanWenzl

namespace QuantumGroup

namespace OqSL

variable {k : Type u} [Field k]

/-- **The Pieri system of the comodules of `O_q(SL_n)` is of the type of `SL_n`**, for `n ≥ 2`
and `q ^ 2` admissible: every simple comodule is a retract of a comodule of words, hence
isomorphic to an object of the system; the object of the column of length `n` is the unit
comodule; and the comodules of words of lengths that are not congruent modulo `n` have
different central characters. -/
theorem isSLnType_wordPieri (q : kˣ) (n : ℕ) (hn : 2 ≤ n)
    (ht : HeckeAlgebraB.ContentRep.Admissible (q ^ 2)) :
    IsSLnType n ((YDn.colChain n hn).c n) (wordPieri q n ht) where
  exhaust := fun Z hZ => by
    obtain ⟨m, s, r, hsr⟩ := exists_retract_wordComodule q n ht Z
    obtain ⟨l, hl⟩ := exists_iso_wordPieri_of_retract q ht s r hsr
    exact ⟨m, l, hl⟩
  det := ⟨wordPieriDetIso q n hn ht⟩
  level := fun m m' μ μ' f hf => by
    by_contra hmm'
    exact hf (wordPieri_hom_eq_zero q ht hmm' μ μ' f)

end OqSL

end QuantumGroup

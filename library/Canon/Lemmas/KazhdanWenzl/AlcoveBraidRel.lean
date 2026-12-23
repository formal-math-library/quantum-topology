/-
The scalar of the relation of the column idempotent, for a Pieri system on the alcove labels.
-/
import Canon.Lemmas.KazhdanWenzl.AlcoveLabels
import Canon.Lemmas.KazhdanWenzl.BraidRel
import Canon.Lemmas.KazhdanWenzl.ChainIdemUnique
import Canon.Lemmas.KazhdanWenzl.PieriSLnType
import Canon.Lemmas.KazhdanWenzl.PieriTower
import Canon.Lemmas.KazhdanWenzl.TowerStop

/-!
# The relation of the column idempotent for the alcove labels

Let `P` be a Pieri system on the alcove labels `KazhdanWenzl.Alc n l`, `n ≥ 2` and `l ≥ n + 2`,
for an object `X` of a semisimple tensor category over an algebraically closed field of
characteristic zero, and let `e` be the idempotent of `X ⊗ X` that belongs to the chain of the
columns.

* `KazhdanWenzl.PieriSystem.exists_braidRel_of_alcove`: the two copies `P = e ▷ X` and
  `Q = α (X ◁ e) α⁻¹` of `e` on `(X ⊗ X) ⊗ X` satisfy `P Q P - τ P = Q P Q - τ Q` for a scalar
  `τ ≠ 0`, and every `t` with `τ (1 + t) ^ 2 = t` is a primitive `l`-th root of unity: the chain
  of the columns stops at the level `n` and the chain of the rows at the level `l - n`.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory TensorCat

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsTensor k C] [IsSemisimple C] {n l : ℕ}

/-- **The scalar of the relation for the alcove labels.** In a semisimple tensor category over
an algebraically closed field of characteristic zero with a Pieri system on the alcove labels,
`n ≥ 2` and `l ≥ n + 2`, the two copies of the idempotent `e` of the column chain on
`(X ⊗ X) ⊗ X` satisfy `P Q P - τ P = Q P Q - τ Q` for a scalar `τ ≠ 0`, and every `t` with
`τ (1 + t) ^ 2 = t` is a primitive `l`-th root of unity. -/
theorem PieriSystem.exists_braidRel_of_alcove (hn : 2 ≤ n) (hl : n + 2 ≤ l) {X : C}
    (P : PieriSystem k X (Alc n l) (Alc.edge n l)) :
    ∃ τ : k, τ ≠ 0 ∧ BraidRel (P.chainIdem (Alc.colChain n l hn hl)) τ ∧
      ∀ t : k, τ * (1 + t) ^ 2 = t → IsPrimitiveRoot t l := by
  have hcol1 : (1 : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast (by omega : 1 ≤ n)
  have hrow1 : (1 : ℕ∞) ≤ ((l - n : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 1 ≤ l - n)
  have hrow2 : (2 : ℕ∞) ≤ ((l - n : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 2 ≤ l - n)
  have := P.simple_of_labelChain (Alc.colChain n l hn hl) hcol1
  obtain ⟨T, hι, hTe, hTe', hηd, hη, hd, hτ0, -⟩ := P.exists_tower_of_chains hn
    (Alc.colChain n l hn hl) (Alc.rowChain n l hn hl) hrow2 (Alc.rowChain_c_one n l hn hl)
    (Alc.rowChain_c_two n l hn hl)
  refine ⟨T.τ, hτ0, braid_of_lastTwo_braid _ _ ?_, fun t ht => ?_⟩
  · have hb := T.braid 0
    rw [hι, hTe, hTe] at hb
    exact hb
  · obtain ⟨N, hN⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    obtain ⟨M, hM⟩ : ∃ M, l - n = M + 1 := ⟨l - n - 1, by omega⟩
    have hNn : ((N + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast hN.ge
    have hMl : ((M + 1 : ℕ) : ℕ∞) ≤ ((l - n : ℕ) : ℕ∞) := by exact_mod_cast hM.ge
    have hz : (P.chain (Alc.colChain n l hn hl) T hι hTe hcol1 (N + 1) hNn).z (N + 1 + 1) = 0 :=
      (P.ladder (Alc.colChain n l hn hl)).z_of_not_le fun hle => by
        have : N + 1 + 1 ≤ n := by exact_mod_cast hle
        omega
    have hz' : (P.chain (Alc.rowChain n l hn hl) T.compl hι hTe' hrow1 (M + 1) hMl).z
        (M + 1 + 1) = 0 :=
      (P.ladder (Alc.rowChain n l hn hl)).z_of_not_le fun hle => by
        have : M + 1 + 1 ≤ l - n := by exact_mod_cast hle
        omega
    have hl' : N + 1 + (M + 1) = l := by omega
    have hchar : ((N + 1 + (M + 1) : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h := Tower.Chain.isPrimitiveRoot_of_stop _ _ hz hz' hη hηd hd hchar t ht
    rwa [hl'] at h

end KazhdanWenzl

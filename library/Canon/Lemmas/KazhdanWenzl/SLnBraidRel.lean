/-
The scalar of the relation between the two copies of the column idempotent, for a Pieri system
of the type of `SL_n`.
-/
import Canon.Lemmas.KazhdanWenzl.BraidRel
import Canon.Lemmas.KazhdanWenzl.ChainIdemUnique
import Canon.Lemmas.KazhdanWenzl.PieriSLnType
import Canon.Lemmas.KazhdanWenzl.PieriTower

/-!
# The relation of the column idempotent in a category of the type of `SL_n`

Let `P` be a Pieri system of the type of `SL_n`, `n ≥ 2`, for an object `X` of a semisimple
tensor category over an algebraically closed field, and let `e` be the idempotent of `X ⊗ X`
that belongs to the chain of the columns (the projection onto the exterior square).

* `KazhdanWenzl.IsSLnType.exists_braidRel`: the two copies `P = e ▷ X` and `Q = α (X ◁ e) α⁻¹`
  of `e` on `(X ⊗ X) ⊗ X` satisfy `P Q P - τ P = Q P Q - τ Q` for a scalar `τ ≠ 0`, and every
  `t` with `τ (1 + t) ^ 2 = t` is generic: no quantum integer `1 + t + ⋯ + t ^ j` vanishes.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory TensorCat

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- **The scalar of the relation.** In a semisimple tensor category over an algebraically
closed field with a Pieri system of the type of `SL_n`, `n ≥ 2`, the two copies of the
idempotent `e` of the column chain on `(X ⊗ X) ⊗ X` satisfy `P Q P - τ P = Q P Q - τ Q` for a
scalar `τ ≠ 0` such that every `t` with `τ (1 + t) ^ 2 = t` is generic. -/
theorem IsSLnType.exists_braidRel [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsTensor k C] [IsSemisimple C] {n : ℕ} (hn : 2 ≤ n) {X : C}
    {P : PieriSystem k X (YDn n) (YDn.edge n)}
    (h : IsSLnType n ((YDn.colChain n hn).c n) P) :
    ∃ τ : k, τ ≠ 0 ∧ BraidRel (P.chainIdem (YDn.colChain n hn)) τ ∧
      ∀ t : k, τ * (1 + t) ^ 2 = t → HeckeAlgebraB.Seminormal.IsGeneric t := by
  have := h.simple hn
  obtain ⟨T, hι, hTe, -, -, -, hτ, hgen⟩ := P.exists_tower hn (YDn.colChain n hn)
    (YDn.rowChain n hn) (YDn.rowChain_c_one hn) (YDn.rowChain_c_two hn)
  refine ⟨T.τ, hτ, braid_of_lastTwo_braid _ _ ?_, hgen⟩
  have hb := T.braid 0
  rw [hι, hTe, hTe] at hb
  exact hb

end KazhdanWenzl

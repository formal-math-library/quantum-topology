/-
Chevalley generators of a simple Lie superalgebra with non-zero Killing form.
-/
import Canon.Lemmas.LieSuper.Kac.CartanExists
import Canon.Lemmas.LieSuper.Kac.DatumOfRoots
import Canon.Lemmas.LieSuper.Kac.RootDatumClassification

/-!
# Chevalley generators of a simple Lie superalgebra with non-zero Killing form

A finite-dimensional simple Lie superalgebra `g` with a non-zero odd part over an algebraically
closed field of characteristic zero, metrized by a form and with non-zero Killing form, has a
Cartan subspace; its roots form a root datum, which is of one of the types `A`, `B`, `D`, `G`,
`F`; and a base of a root datum of each type gives Chevalley generators of `g` with the
corresponding Gram matrix.

## Main statement

* `LieSuperalgebraB.IsSimple.exists_cartanDatum_of_killing_ne_zero`: such a `g` has Chevalley
  generators with one of the Gram matrices `gramA` (`a ≠ b`), `gramB`, `gramC`, `gramD`,
  `gramG`, `gramF`.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- **Chevalley generators of a simple Lie superalgebra with non-zero Killing form.**  A
finite-dimensional simple Lie superalgebra over an algebraically closed field of characteristic
zero, with a non-zero odd part, a metrizing form and a non-zero Killing form, has Chevalley
generators whose matrix is, up to rescaling of its rows, one of the Gram matrices `gramA`
(`a ≠ b`), `gramB`, `gramC`, `gramD`, `gramG`, `gramF` of the distinguished simple roots of
`sl(a + 1 | b + 1)`, `osp(2m + 1 | 2n)`, `osp(2 | 2n)`, `osp(2m | 2n)`, `G(3)`, `F(4)`, with
the corresponding odd node. -/
theorem IsSimple.exists_cartanDatum_of_killing_ne_zero [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K L] (hs : g.IsSimple) (h : g.IsMetrized B)
    (hK : ∃ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) ≠ 0) (hodd : g.part 1 ≠ ⊥) :
    (∃ a b : ℕ, a ≠ b ∧ ∃ d : g.CartanDatum (Fin (a + b + 1)),
      d.HasGram (gramA K a b) (parityAt (a + b + 1) a)) ∨
    (∃ m n : ℕ, 1 ≤ n ∧ ∃ d : g.CartanDatum (Fin (n + m)),
      d.HasGram (gramB K m n) (parityAt (n + m) (n - 1))) ∨
    (∃ n : ℕ, 1 ≤ n ∧ ∃ d : g.CartanDatum (Fin (n + 1)),
      d.HasGram (gramC K n) (parityAt (n + 1) 0)) ∨
    (∃ m n : ℕ, 2 ≤ m ∧ 1 ≤ n ∧ ∃ d : g.CartanDatum (Fin (n + m)),
      d.HasGram (gramD K m n) (parityAt (n + m) (n - 1))) ∨
    (∃ d : g.CartanDatum (Fin 3), d.HasGram (gramG K) (parityAt 3 0)) ∨
    ∃ d : g.CartanDatum (Fin 4), d.HasGram (gramF K) (parityAt 4 0) := by
  obtain ⟨c, hc, hκ, -, H, hH⟩ := h.exists_isCartanSubspace_of_isSimple hs hK
  exact hH.exists_cartanDatum_of_isType h hs _
    ((hH.superRootDatum h hs hc hκ).exists_isType_of_killing (hH.rootSet_one_nonempty hodd)
      (hH.isKillingScalar_superRootDatum h hs hc hκ) hc)

end LieSuperalgebraB

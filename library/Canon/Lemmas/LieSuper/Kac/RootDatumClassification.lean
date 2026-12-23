/-
The classification of the root data of Lie superalgebras.
-/
import Canon.Lemmas.LieSuper.Kac.NoIsotropic
import Canon.Lemmas.LieSuper.Kac.RootDatumCentre
import Canon.Lemmas.LieSuper.Kac.RootDatumKilling
import Canon.Lemmas.LieSuper.Kac.RootDatumMixedType
import Canon.Lemmas.LieSuper.Kac.RootDatumNoCentre

/-!
# The classification of the root data of Lie superalgebras

A root datum of a Lie superalgebra with at least one odd root is the root datum of
`sl(a + 1 | b + 1)`, of an orthosymplectic Lie superalgebra `osp(2m + 1 | 2n)` or `osp(2m | 2n)`,
of `G(3)`, of `F(4)` or of `D(2, 1; α)`.  The proof distinguishes whether the odd roots of
length zero are none, some or all of the odd roots, and in the last case whether the odd roots
lie in the span of the even roots.  If the Killing form is not zero, then `a ≠ b` and `D(2, 1; α)`
does not occur.

## Main statements

* `LieSuperalgebraB.SuperRootDatum.exists_isType`: the classification.
* `LieSuperalgebraB.SuperRootDatum.exists_isType_of_killing`: the classification for a Killing
  form that is not zero.
-/

namespace LieSuperalgebraB

namespace SuperRootDatum

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

/-- **The classification of the root data of Lie superalgebras.** The roots of a root datum
with at least one odd root are, in suitable coordinates, those of `sl(a + 1 | b + 1)`, where
`a ≥ 2` if `a = b`, of `osp(2m + 1 | 2n)` with `n ≥ 1`, of `osp(2m | 2n)` with `m, n ≥ 1`, of
`G(3)`, of `F(4)` or of `D(2, 1; α)`. -/
theorem exists_isType (D : SuperRootDatum K V) (hodd : D.odd.Nonempty) :
    (∃ a b ε δ c, (a = b → 2 ≤ a) ∧ D.IsTypeA a b ε δ c) ∨
      (∃ m n ε δ c, 0 < n ∧ D.IsTypeB m n ε δ c) ∨
      (∃ m n ε δ c, 0 < m ∧ 0 < n ∧ D.IsTypeD m n ε δ c) ∨ (∃ d x y a, D.IsTypeG d x y a) ∨
      (∃ d e s, D.IsTypeF d e s) ∨ ∃ x y z, D.IsTypeDTwoOne x y z := by
  by_cases h1 : ∃ a ∈ D.odd, D.form a a ≠ 0
  · by_cases h0 : ∃ a ∈ D.odd, D.form a a = 0
    · rcases D.exists_isTypeB_or_isTypeG h0 h1 with ⟨m, n, ε, δ, c, -, hn, h⟩ | h
      · exact Or.inr (Or.inl ⟨m, n, ε, δ, c, hn, h⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · obtain ⟨n, ε, δ, c, hn, h⟩ :=
        D.exists_isTypeB_zero hodd fun a ha haa => h0 ⟨a, ha, haa⟩
      exact Or.inr (Or.inl ⟨0, n, ε, δ, c, hn, h⟩)
  · have h : ∀ a ∈ D.odd, D.form a a = 0 := fun a ha => by
      by_contra haa
      exact h1 ⟨a, ha, haa⟩
    by_cases hz : ∃ a ∈ D.odd, a ∉ Submodule.span K D.even
    · rcases D.exists_isTypeA_or_isTypeD_one h hz with
        ⟨a, b, ε, δ, c, hab, hA⟩ | ⟨n, ε, δ, c, hn, hD⟩
      · exact Or.inl ⟨a, b, ε, δ, c, fun h0 => absurd h0 hab, hA⟩
      · exact Or.inr (Or.inr (Or.inl ⟨1, n, ε, δ, c, one_pos, hn, hD⟩))
    · have hz' : ∀ a ∈ D.odd, a ∈ Submodule.span K D.even := fun a ha => by
        by_contra haz
        exact hz ⟨a, ha, haz⟩
      rcases D.exists_isType_of_forall_mem_span hodd h hz' with
        ⟨m, n, ε, δ, c, hm, hn, hD⟩ | hF | hD | ⟨n, ε, δ, c, hn, hA⟩
      · exact Or.inr (Or.inr (Or.inl ⟨m, n, ε, δ, c, by omega, hn, hD⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hF))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hD))))
      · exact Or.inl ⟨n, n, ε, δ, c, fun _ => hn, hA⟩

/-- **The classification of the root data of Lie superalgebras with a Killing form that is not
zero.** If the Killing form of a root datum with at least one odd root is a non-zero multiple of
the pairing, then the roots are, in suitable coordinates, those of `sl(a + 1 | b + 1)` with
`a ≠ b`, of `osp(2m + 1 | 2n)` with `n ≥ 1`, of `osp(2m | 2n)` with `m, n ≥ 1`, of `G(3)` or of
`F(4)`. -/
theorem exists_isType_of_killing (D : SuperRootDatum K V) (hodd : D.odd.Nonempty) {s : K}
    (hs : D.IsKillingScalar s) (hs0 : s ≠ 0) :
    (∃ a b ε δ c, a ≠ b ∧ D.IsTypeA a b ε δ c) ∨ (∃ m n ε δ c, 0 < n ∧ D.IsTypeB m n ε δ c) ∨
      (∃ m n ε δ c, 0 < m ∧ 0 < n ∧ D.IsTypeD m n ε δ c) ∨ (∃ d x y a, D.IsTypeG d x y a) ∨
      ∃ d e s, D.IsTypeF d e s := by
  rcases D.exists_isType hodd with ⟨a, b, ε, δ, c, -, hA⟩ | hB | hD | hG | hF | ⟨x, y, z, hD⟩
  · exact Or.inl ⟨a, b, ε, δ, c, hA.ne hs hs0, hA⟩
  · exact Or.inr (Or.inl hB)
  · exact Or.inr (Or.inr (Or.inl hD))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hG)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hF)))
  · exact absurd (hD.killingScalar_eq_zero hs) hs0

end SuperRootDatum

end LieSuperalgebraB

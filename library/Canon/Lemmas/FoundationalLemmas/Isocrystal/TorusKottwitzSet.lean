import Canon.Lemmas.FoundationalLemmas.Isocrystal.KottwitzSet

/-!
# Kottwitz's set of a commutative group

For a group functor with commutative values, `σ`-conjugacy is congruence modulo the elements
`g / σ(g)`, so `B(G)` is the quotient group `G(L) / {g / σ(g)}`.

## Main results

* `FoundationalLemmas.Isocrystal.exists_kottwitzSet_equiv_torus`: for commutative values,
  `WittVector.KottwitzSet` is `AlgebraicTorus.KottwitzSet` at the Frobenius of `L`.
-/

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory WittVector
open scoped Isocrystal

namespace FoundationalLemmas.Isocrystal

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  (T : CommAlgCat.{0} (FixedField p k) ⥤ CommGrpCat.{0})

/-- For a group functor `T` with commutative values, Kottwitz's set of the underlying group
functor is in bijection with `AlgebraicTorus.KottwitzSet` of `T` at the Frobenius of `L`, by the
identity on representatives. -/
theorem exists_kottwitzSet_equiv_torus :
    ∃ e : WittVector.KottwitzSet p k (T ⋙ forget₂ CommGrpCat GrpCat) ≃
        AlgebraicTorus.KottwitzSet T (fieldL p k) (frobeniusL p k),
      ∀ b : T.obj (fieldL p k), e (Quot.mk _ b) = QuotientGroup.mk b := by
  refine ⟨Quot.congrRight fun a b ↦ ?_, fun b ↦ rfl⟩
  constructor
  · rintro ⟨g, rfl⟩
    refine QuotientGroup.leftRel_apply.2 ⟨(g : T.obj (fieldL p k)), ?_⟩
    let a' : T.obj (fieldL p k) := a
    let g' : T.obj (fieldL p k) := g
    change g' / (T.map (frobeniusL p k)).hom g' =
      a'⁻¹ * (g' * a' * ((T.map (frobeniusL p k)).hom g')⁻¹)
    rw [div_eq_mul_inv, mul_comm g' a', mul_assoc, inv_mul_cancel_left]
  · intro h
    obtain ⟨g, hg⟩ := QuotientGroup.leftRel_apply.1 h
    refine ⟨g, ?_⟩
    let a' : T.obj (fieldL p k) := a
    let b' : T.obj (fieldL p k) := b
    let g' : T.obj (fieldL p k) := g
    change g' / (T.map (frobeniusL p k)).hom g' = a'⁻¹ * b' at hg
    change b' = g' * a' * ((T.map (frobeniusL p k)).hom g')⁻¹
    rw [← mul_inv_cancel_left a' b', ← hg, div_eq_mul_inv, mul_comm g' a', mul_assoc]

end FoundationalLemmas.Isocrystal

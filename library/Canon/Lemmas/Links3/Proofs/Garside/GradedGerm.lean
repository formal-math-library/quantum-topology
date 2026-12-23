import Canon.Lemmas.Links3.Proofs.Garside.Germ

/-!
# Graded germs as germs with a bound and a length

The germs of the Garside theory of the dual braid groups, `GarsideBaxter.PreGerm`, are exactly the
official germs that are cancellative, with a bound and an additive length.

## Main definitions and results

* `Published3.Links.Germ.gradedGermEquiv`: the graded germs on a set.
-/

noncomputable section

namespace Published3.Links.Germ

open GarsideBaxter

variable {P : Type*}

/-- **The graded germs are the cancellative official germs with a bound and a length.**  The length
is additive, and only the unit has length zero. -/
def gradedGermEquiv : PreGerm P ≃ {x : Published3.Germ P × P × (P → ℕ) //
    x.1.IsCancellative ∧ x.1.IsBounded x.2.1 ∧ (∀ a, x.2.2 a = 0 → a = x.1.one) ∧
      ∀ a b c, x.1.mul a b = some c → x.2.2 c = x.2.2 a + x.2.2 b} where
  toFun G := ⟨(toGerm G, G.top, G.len), isCancellative_toGerm G, isBounded_toGerm G,
    fun _ => G.eq_one, fun _ _ _ h => G.len_add (toGerm_mul_eq_some_iff.1 h)⟩
  invFun x :=
    { one := x.1.1.one
      top := x.1.2.1
      len := x.1.2.2
      IsMul a b c := x.1.1.mul a b = some c
      unique h h' := Option.some.inj (h.symm.trans h')
      cancel_left := x.2.1.left
      cancel_right := x.2.1.right
      one_isMul := x.1.1.one_mul
      isMul_one := x.1.1.mul_one
      assoc {a b c d} := by
        simp only [← Option.bind_eq_some_iff, x.1.1.mul_assoc]
      len_add := x.2.2.2.2 _ _ _
      eq_one := x.2.2.2.1 _
      exists_rc := x.2.2.1.leftDvd
      exists_lc := x.2.2.1.rightDvd }
  left_inv G := by
    cases G
    exact (PreGerm.mk.injEq ..).mpr
      ⟨rfl, rfl, rfl, funext₃ fun _ _ _ => propext toGerm_mul_eq_some_iff⟩
  right_inv x := Subtype.ext <| Prod.ext ((Published3.Germ.mk.injEq ..).mpr
    ⟨rfl, funext₂ fun _ _ => Option.ext fun _ => toGerm_mul_eq_some_iff⟩) rfl

end Published3.Links.Germ

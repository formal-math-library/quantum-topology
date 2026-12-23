import Canon.Knot.Arf
import Canon.Other.Proofs.KnotPolynomial.SeifertMatrix

/-!
# The two Arf invariants of a quadratic form

`Canon.IsArfOfForm q a` says that `q` takes the value `a` more often than the other value, and
`QuadraticForm.arfInvariant q` is the value taken more often, with `⊤` for a tie. So the first
holds exactly when the second is `a`.
-/

namespace Published3.Links.ArfInvariant

/-- The value `a` is the Arf invariant of a quadratic form over `ZMod 2` in the sense of
`Canon.IsArfOfForm` exactly when `QuadraticForm.arfInvariant` has the value `a`; so a form has no
Arf invariant in the first sense exactly when its value in the second is `⊤`. -/
theorem isArfOfForm_iff {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    (q : QuadraticForm (ZMod 2) W) (a : ZMod 2) :
    Canon.IsArfOfForm q a ↔ QuadraticForm.arfInvariant q = a := by
  have h0 : Fintype.card {x // q x = 0} = (Finset.univ.filter fun v => q v = 0).card :=
    Fintype.card_subtype _
  have h1 : Fintype.card {x // q x = 1} = (Finset.univ.filter fun v => q v = 1).card :=
    Fintype.card_subtype _
  have e0 : Fintype.card {x // q x ≠ 0} = Fintype.card {x // q x = 1} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun x => by
      generalize q x = c; revert c; decide)
  have e1 : Fintype.card {x // q x ≠ 1} = Fintype.card {x // q x = 0} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun x => by
      generalize q x = c; revert c; decide)
  rw [Canon.IsArfOfForm, QuadraticForm.arfInvariant]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
  · rw [e0, h0, h1]
    split_ifs with h h' <;> simp_all
  · rw [e1, h0, h1]
    split_ifs with h h' <;> simp_all
    omega

end Published3.Links.ArfInvariant

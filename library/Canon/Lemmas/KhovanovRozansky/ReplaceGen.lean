import Canon.KhovanovRozansky.CobordismMap

/-!
# Exchanges of basis elements in one factor of a marked diagram

The value of the map that takes one basis element of a factor to another, tensored with the
identities of the other factors, at a choice of basis elements.

## Main results

* `KhovanovRozansky.LinkMarking.replaceGen_apply`: the coefficient of a choice in the image.
-/

noncomputable section

namespace KhovanovRozansky.LinkMarking

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (n : ℕ)

open Classical in
/-- The sign of passing the factors before one does not depend on the choice in that factor. -/
theorem passSign_update (r : m.Position) (γ : m.Index n) (g : FactorGen n (m.kind r)) (p : ZMod 2)
    (h : ℤ) : m.passSign n r (Function.update γ r g) p h = m.passSign n r γ p h := by
  have key : ∀ {A : Type} [AddCommMonoid A] (F : ∀ s, FactorGen n (m.kind s) → A),
      (∑ s, if m.positionEquiv s < m.positionEquiv r then F s (Function.update γ r g s) else 0) =
        ∑ s, if m.positionEquiv s < m.positionEquiv r then F s (γ s) else 0 := by
    intro A _ F
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s = r
    · subst hs; simp
    · rw [Function.update_of_ne hs]
  rw [passSign, passSign, key fun s => genParity n (m.kind s),
    key fun s => genHeight n (m.kind s)]

open Classical in
/-- The coefficient of a choice in the image of a chain under an exchange in one factor. -/
theorem replaceGen_apply (r : m.Position) (a b : FactorGen n (m.kind r)) (v : m.Chain n)
    (γ : m.Index n) :
    m.replaceGen n r a b v γ =
      if γ r = b then
        m.passSign n r γ (genParity n (m.kind r) a + genParity n (m.kind r) b)
            (genHeight n (m.kind r) b - genHeight n (m.kind r) a) • v (Function.update γ r a)
      else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [map_add, Finsupp.add_apply, hv, hw, Finsupp.add_apply]
    split_ifs <;> simp [smul_add]
  | single δ c =>
    rw [replaceGen, Finsupp.linearCombination_single]
    by_cases hδ : δ r = a
    · rw [if_pos hδ]
      by_cases hb : γ r = b
      · by_cases he : Function.update γ r a = δ
        · obtain rfl : Function.update δ r b = γ := by
            subst he hb
            rw [Function.update_idem, Function.update_eq_self]
          rw [if_pos hb, he, Finsupp.single_eq_same, passSign_update, Finsupp.smul_apply,
            Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_smul_comm, mul_one]
        · have hne : γ ≠ Function.update δ r b := by
            rintro rfl
            refine he ?_
            rw [Function.update_idem, ← hδ, Function.update_eq_self]
          rw [if_pos hb, Finsupp.single_eq_of_ne he, smul_zero]
          simp [Finsupp.single_eq_of_ne hne]
      · have hne : γ ≠ Function.update δ r b := by
          rintro rfl
          exact hb (Function.update_self _ _ _)
        rw [if_neg hb]
        simp [Finsupp.single_eq_of_ne hne]
    · rw [if_neg hδ, smul_zero, Finsupp.zero_apply]
      split_ifs with hb
      · have hne : Function.update γ r a ≠ δ := by
          rintro rfl
          exact hδ (Function.update_self _ _ _)
        simp [Finsupp.single_eq_of_ne hne]
      · rfl

end KhovanovRozansky.LinkMarking

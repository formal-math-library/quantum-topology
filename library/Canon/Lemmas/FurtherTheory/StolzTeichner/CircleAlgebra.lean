import Canon.Lemmas.FurtherTheory.StolzTeichner.CirclePairing

/-!
# The Clifford algebra of the circle

In the Clifford algebra of the circle of length one the elements that belong to the spinors
`exp (2πikx) θ` satisfy the canonical anticommutation relations.  So it has odd elements.

## Main results

* `FurtherTheory.Collar.IsCliffordMap.anticommute`: the relations.
* `FurtherTheory.Collar.IsCliffordMap.one_eq_zero`: algebras with these relations that have no odd
  elements are zero.
-/

open TopologicalSpace

noncomputable section

namespace FurtherTheory

open CSManifold SuperCylinder

variable {V : ModuleSheaf (superDomain 0 0 ⊤)} {m : ModuleSheaf.Bilinear V V V} {e : V.sections ⊤}
  {j : (circle ⊤ 0).core.oddFunctions ⊤ →ₗ[ℂ] V.sections ⊤}

/-- The canonical anticommutation relations of the elements that belong to the spinors
`exp (2πikx) θ`. -/
theorem Collar.IsCliffordMap.anticommute (h : (circle ⊤ 0).IsCliffordMap m e j) (k l : ℤ) :
    m.app ⊤ (j (mode ⊤ 0 k)) (j (mode ⊤ 0 l)) +
      m.app ⊤ (j (mode ⊤ 0 l)) (j (mode ⊤ 0 k)) = if k + l = 0 then e else 0 := by
  refine (h.2.2.2.2 _ _ _ (isPairing_mode k l)).trans ?_
  split_ifs
  exacts [one_smul ℂ e, zero_smul ℂ e]

/-- In an algebra without odd elements that has the relations of the Clifford algebra of the circle
the unit is zero. -/
theorem Collar.IsCliffordMap.one_eq_zero (h : (circle ⊤ 0).IsCliffordMap m e j)
    (hV : ∀ x, V.parity ⊤ x = x) : e = 0 := by
  have := IsAddTorsionFree.of_isTorsionFree ℂ (V.sections ⊤)
  have h₀ : j (mode ⊤ 0 0) = 0 := self_eq_neg.1 ((hV _).symm.trans (h.2.2.2.1 _))
  simpa [h₀] using (h.anticommute 0 0).symm

end FurtherTheory

end

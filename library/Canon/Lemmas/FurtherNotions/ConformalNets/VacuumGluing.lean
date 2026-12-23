/-
Gluing a sector to a vacuum sector.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.Quasi
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.RightUnit

/-!
# Gluing a sector to a vacuum sector

The vacuum sector of the identity defect of a conformal net is a unit for horizontal fusion: a
sector glued to it, on either side, has the space of the sector, and operators of the sector act on
the fusion as they act there.

## Main results

* `ConformalNet.Sector.Gluing.exists_unitary_first`: the vacuum sector on the right.
* `ConformalNet.Sector.Gluing.exists_unitary_second`: the vacuum sector on the left.
-/

open VonNeumannAlgebra FieldTheoryResults.ConformalNets

noncomputable section

namespace ConformalNet.Sector.Gluing

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B : Net} {V : Sector (BicolouredNet.identity B) (BicolouredNet.identity B)}

/-- **A sector glued to a vacuum sector on its right is the sector**: an operator that commutes with
the gluing interval acts on the fusion as on the sector. -/
theorem exists_unitary_first (hB : B.IsConformal) (hV : V.IsVacuum) {D E : BicolouredNet A B}
    {H : Sector D E} (G : Gluing H V) : ∃ U : G.space ≃ₗᵢ[ℂ] H.space,
      ∀ a T, (∀ y, a ∘L (H.firstBimodule.right y).unop = (H.firstBimodule.right y).unop ∘L a) →
        G.ActsOnFirst a T → ∀ v, U (T v) = a (U v) := by
  obtain ⟨c, d, -, -, -, -, h⟩ := exists_isGapUnitRight
  obtain ⟨W, hW, -⟩ := h hB hV G.std
  obtain ⟨U, hU⟩ := exists_isSecondUnit hW G.product (LinearIsometryEquiv.refl ℂ G.space)
  refine ⟨U.symm, fun a T ha hT v => U.symm_apply_eq.2 ?_⟩
  exact (congrArg T (U.apply_symm_apply v)).symm.trans
    (hU.apply_first (fun ξ => (G.std.boundedVectorsComp a ha ξ).2) hT (U.symm v))

/-- **A sector glued to a vacuum sector on its left is the sector.** -/
theorem exists_unitary_second (hB : B.IsConformal) (hV : V.IsVacuum) {D E : BicolouredNet B A}
    {K : Sector D E} (G : Gluing V K) : ∃ U : G.space ≃ₗᵢ[ℂ] K.space,
      ∀ b T, G.ActsOnSecond b T → ∀ v, U (T v) = b (U v) := by
  obtain ⟨c, d, -, -, -, -, h⟩ := exists_isGapUnit
  obtain ⟨W, hW, -⟩ := h hB hV G.std
  obtain ⟨U, hU⟩ := exists_isFirstUnit hW G.product (LinearIsometryEquiv.refl ℂ G.space)
  refine ⟨U.symm, fun b T hT v => U.symm_apply_eq.2 ?_⟩
  exact (congrArg T (U.apply_symm_apply v)).symm.trans (hU.apply_second hW hT (U.symm v))

end ConformalNet.Sector.Gluing

end

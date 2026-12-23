/-
The operator of a morphism between products of divided powers with shifts.
-/
import Canon.Lemmas.FoamCategories.Invariance.CellOperator
import Canon.Lemmas.FoamCategories.Invariance.SingleEntry
import Canon.Lemmas.KacMoody.CalcU
import Canon.Lemmas.KacMoody.DividedPowerObject

/-!
# The operator of a morphism between products of divided powers

A morphism between two products of divided powers with shifts in the completed category of
1-morphisms of `KacMoody.U` is fixed by the operator of its entry on the families of
2-morphisms (`FoamCat.divOp`, `FoamCat.divOp_injective`), and a 2-morphism of the degree of the
difference of the shifts that the idempotents fix gives such a morphism
(`FoamCat.exists_divMap`).

## Main results

* `FoamCat.divOp`, `FoamCat.divOp_comp`, `FoamCat.divOp_injective`, `FoamCat.exists_divMap`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

section Rel

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- The relations of `KacMoody.U` contain the common ones. -/
instance hasCoreRel_union : HasCoreRel α Q
    (fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪ extendedRel k α h c lam x y) :=
  ⟨fun _ _ _ => Set.subset_union_left⟩

/-- The relations of `KacMoody.U` contain those of the second duality. -/
instance hasLeftRel_union : HasLeftRel α h Q c
    (fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪ extendedRel k α h c lam x y) :=
  ⟨fun _ _ _ => Set.subset_union_right⟩

end Rel

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]
  {C : QuantumGroup.CartanDatum I} {hα : ∀ i j, h i (α j) = C.cartan i j}
  {hQ0 : ∀ i, Q i i = 0}
  {hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))}
  {w w' w'' : List (ℤˣ × I × ℕ)} {lam mu : X}
  {hw : lam + QuantumGroup.Udot.wtDiv α w = mu} {hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu}
  {hw'' : lam + QuantumGroup.Udot.wtDiv α w'' = mu} {t t' t'' : ℤ}

/-- The entry of a morphism between two products of divided powers. -/
def divEntry (φ : U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ w' lam mu hw' t') :
    U.word k α h Q c w lam mu hw ⟶ U.word k α h Q c w' lam mu hw' :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  singleEntry (he := U.divIdem_comp_self k α h Q c hQ0 w lam mu hw)
    (hd := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ w lam mu hw)
    (he' := U.divIdem_comp_self k α h Q c hQ0 w' lam mu hw')
    (hd' := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ w' lam mu hw') φ

/-- The operator of a morphism between two products of divided powers. -/
def divOp (φ : U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ w' lam mu hw' t') :
    Module.End k (UFam k α
      (fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪ extendedRel k α h c lam x y)
      lam) :=
  opOf (a := PresentedBicategory.mk lam) (b := PresentedBicategory.mk mu)
    (f := divHom w lam mu hw) (g := divHom w' lam mu hw') (divEntry φ)

/-- A morphism is fixed by its operator. -/
theorem divOp_injective : Function.Injective
    (divOp : (U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ w' lam mu hw' t') → _) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact fun φ ψ e => singleEntry_injective (opOf_injective e)

/-- The operator of a composite is the product of the operators. -/
theorem divOp_comp (φ : U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ w' lam mu hw' t')
    (ψ : U.divPowObj k α h Q c C hα hQ0 hQ w' lam mu hw' t' ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ w'' lam mu hw'' t'') :
    divOp (φ ≫ ψ) = divOp φ * divOp ψ := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact (congrArg opOf (singleEntry_comp φ ψ)).trans (opOf_comp _ _)

/-- The operator of a sum is the sum of the operators. -/
theorem divOp_add (φ ψ : U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ w' lam mu hw' t') :
    divOp (φ + ψ) = divOp φ + divOp ψ := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact (congrArg opOf (singleEntry_add φ ψ)).trans (opOf_add _ _)

/-- The operator of zero is zero. -/
theorem divOp_zero :
    divOp (0 : U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ w' lam mu hw' t') = 0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact (congrArg opOf (singleEntry_zero (B := U k α h Q c) (t := divShift C w + t)
    (t' := divShift C w' + t'))).trans opOf_zero

/-- The operator of an identity is that of the idempotent. -/
theorem divOp_id :
    divOp (𝟙 (U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw t)) =
      opOf (U.divIdem k α h Q c w lam mu hw) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact congrArg opOf singleEntry_id

/-- A 2-morphism of the degree of the difference of the shifts that the idempotents fix is a
morphism between the two products, with the same operator. -/
theorem exists_divMap {n : ℤ}
    (θ : U.word k α h Q c w lam mu hw ⟶ U.word k α h Q c w' lam mu hw')
    (hθ : θ ∈ (U.grading k α h Q c C hα hQ0 hQ).deg (U.word k α h Q c w lam mu hw)
      (U.word k α h Q c w' lam mu hw') n)
    (hfix : U.divIdem k α h Q c w lam mu hw ≫ θ ≫ U.divIdem k α h Q c w' lam mu hw' = θ)
    (hn : n = divShift C w + t - (divShift C w' + t')) :
    ∃ φ : U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw t ⟶
        U.divPowObj k α h Q c C hα hQ0 hQ w' lam mu hw' t',
      divOp φ = opOf θ := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  subst hn
  exact ⟨idemMap (he := U.divIdem_comp_self k α h Q c hQ0 w lam mu hw)
    (hd := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ w lam mu hw)
    (he' := U.divIdem_comp_self k α h Q c hQ0 w' lam mu hw')
    (hd' := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ w' lam mu hw') θ hθ hfix, rfl⟩

end FoamCat

end

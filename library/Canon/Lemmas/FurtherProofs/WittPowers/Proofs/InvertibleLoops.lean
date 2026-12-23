/-
Invertible 1-endomorphisms of the unit of the 4-category of braided fusion categories.
-/
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.Corner.CentralUnit
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.Corner.Morita
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.Corner.MoritaTrivial
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.UnitLoops
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Loops.ProductComposite
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Loops.VectAlgebra

/-!
# Invertible fusion categories

Over an algebraically closed field of characteristic zero a multifusion category is Morita
equivalent to the vector spaces if its product with another one is.  So every invertible
1-endomorphism of the unit of the 4-category of braided fusion categories is the identity, and the
loops at the unit have homotopy in the top dimension only.

## Main results

* `FurtherProofs.WittPowers.areFiniteEquivalent_regular_of_product`: the factors of a product that
  is Morita equivalent to the vector spaces.
* `FurtherProofs.WittPowers.homMk_one_eq_id`: invertible 1-endomorphisms of the unit.
* `FurtherProofs.WittPowers.hasOnlyTopLoops`: the loops at the unit.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability BraidedDualizability.Objects Canon.Bridge.PrTensorCells

namespace FurtherProofs.WittPowers

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- A multifusion category is Morita equivalent to the vector spaces if its product with a
multifusion category is. -/
theorem areFiniteEquivalent_regular_of_product [CharZero k]
    {C D E : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k)}
    (T : TensCat.Product C.toTensCat D.toTensCat E.toTensCat)
    (hC : (alg C).IsMultifusion) (hD : (alg D).IsMultifusion)
    (h : AreFiniteEquivalent (alg E) (alg (CentralAlg.regular (BrTensCat.vect k)))) :
    AreFiniteEquivalent (alg C) (alg (CentralAlg.regular (BrTensCat.vect k))) := by
  obtain ⟨iC, hC'⟩ := _root_.id hC
  let _ := iC.abelian
  obtain ⟨e, -⟩ := _root_.id h
  obtain ⟨T₂, hT₂, -, -⟩ := e.inv_hom
  have hE₀ := not_isZero_unit_of_composite (M := e.hom.toTensorCatBimodule)
    (N := e.inv.toTensorCatBimodule) hT₂
  let _ := T.monoidal
  let ε := Functor.Monoidal.εIso T.functor
  have hT := T.isDeligneKellyProduct.isCocontinuousBilinear
  have hC₀ : ¬ IsZero (𝟙_ C.carrier) := fun hz => hE₀ <| by
    have := (hT.2 (𝟙_ D.carrier)).1
    exact (((Functor.curry.obj T.functor).flip.obj (𝟙_ D.carrier)).map_isZero hz).of_iso ε
  have hD₀ : ¬ IsZero (𝟙_ D.carrier) := fun hz => hE₀ <| by
    have := (hT.1 (𝟙_ C.carrier)).1
    exact (((Functor.curry.obj T.functor).obj (𝟙_ C.carrier)).map_isZero hz).of_iso ε
  obtain ⟨U, r, hU⟩ := exists_simple_retract (k := k) hC₀
  have := Canon.IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) U hU
  have := Canon.IsIndFiniteSemisimple.finite_hom k U U
  have hV : (br (BrTensCat.vect k)).IsBraidedFusion :=
    (Closure.isObj_iff _).1 Closure.isObj_vect
  have hE := (AreFiniteEquivalent.of_iso_right (C := alg E) (regularIso (BrTensCat.vect k)).symm
    h).areEquivalent
  exact areFiniteEquivalent_regular_of_corner r hC hU (endomorphism_simple_eq_smul_id k)
    (fun x hx h₁ h₂ => nonempty_iso_of_absorbing T hC hD h r hU hx h₁ h₂)
    (exists_smul_eq_unit_of_product T hD hD₀ (exists_smul_eq_unit_of_areEquivalent hE hV
      ⟨fun _ _ e => congrArg (fun t => t.f) e, fun g => ⟨g.f, Canon.DrinfeldCenter.hom_ext rfl⟩⟩))

variable {S : SubBrTens k} (hS : S.IsBrFus) {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
  (P : BrTensPresentation S B)

include hS

/-- Every invertible 1-endomorphism of the unit is the identity. -/
theorem homMk_one_eq_id (C : S.One (unitObj S) (unitObj S)) (hC : IsIso (hoCat.homMk (P.one C))) :
    hoCat.homMk (P.one C) = 𝟙 (hoCat.mk (P.obj (unitObj S))) := by
  have := hS.1
  have := isEquivalence_hoPointsFunctor P.monoidal 1
  have hS' (C : S.One (unitObj S) (unitObj S)) : (alg C.1).IsMultifusion :=
    (Closure.isOne_iff C.1).1 ((hS.2.2.1 C.1).1 C.2)
  obtain ⟨D, hD⟩ := arrLabel_surjective P (inv (arrLabel P C))
  obtain ⟨E, ⟨T⟩⟩ := exists_tensProduct C.1.toTensCat D.1.toTensCat
  let c : CentralAlg.Composite C.1 D.1 (AdjointOne.vectLoop E) := AdjointOne.loopComposite T
  have h : arrLabel P (⟨_, S.one_composite c C.2 D.2⟩ : S.One (unitObj S) (unitObj S)) =
      arrLabel P (unitOne S) := by
    rw [← arrLabel_composite P c, hD, IsIso.hom_inv_id, arrLabel_regular]
  have h' : arrLabel P C = arrLabel P (unitOne S) := (arrLabel_eq_iff hS P).2
    (areFiniteEquivalent_regular_of_product T (hS' C) (hS' D) ((arrLabel_eq_iff hS P).1 h))
  exact (hoPointsFunctor P.monoidal 1).map_injective
    (h'.trans ((arrLabel_regular P _).trans (CategoryTheory.Functor.map_id _ _).symm))

/-- The loops at the unit have homotopy in the top dimension only. -/
theorem hasOnlyTopLoops : HasOnlyTopLoops (n := 3) (B.obj (1 : ℕ)) (P.obj (unitObj S)) :=
  hasOnlyTopLoops_unitObj P hS (homMk_one_eq_id hS P)

end FurtherProofs.WittPowers

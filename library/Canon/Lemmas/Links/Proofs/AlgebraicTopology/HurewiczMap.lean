/-
The Hurewicz homomorphism in degree one: the constructions agree.
-/
import Canon.Lemmas.Links.Proofs.EulerStructure.EulerChain
import Canon.Lemmas.Links2.Homology.Hurewicz
import Canon.FurtherTheorems.Hurewicz

/-!
# The Hurewicz homomorphism in degree one

`Canon.Hurewicz.toHomology` and `Published2.Homology.hurewiczMap` both send the class of a loop to
the class of the loop in the first integral singular homology.  The coefficient module of the first
is `ℤ`, and that of the second is the lift of `ℤ` to the universe of the space.  The isomorphism of
the two homology groups that keeps every singular simplex carries one homomorphism to the other.
The homomorphism `FurtherTheorems.hurewicz`, written additively, is the second one.

## Main results

* `Published.Links.HurewiczMap.toHomology_eq`: the two homomorphisms agree.
* `Published.Links.HurewiczMap.hurewicz_eq`: the additive form.
* `Published.Links.HurewiczMap.homologyEquiv_map`: the isomorphism of the homology groups is natural
  in the space.
-/

open CategoryTheory AlgebraicTopology

noncomputable section

namespace Published.Links.HurewiczMap

open EulerStructure

variable {X : Type} [TopologicalSpace X]

/-- The isomorphism of the two first homology groups commutes with the homomorphisms that a
continuous map induces. -/
theorem homologyEquiv_map {Y : Type} [TopologicalSpace Y] (f : C(X, Y))
    (c : Canon.singularHomology 1 X) :
    homologyEquiv Y (Canon.singularHomologyMap 1 f c) =
      ((singularHomologyB ℤ 1).map (TopCat.ofHom f)).hom (homologyEquiv X c) := by
  have h := congrArg (fun g => HomologicalComplex.homologyMap g 1)
    (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).map intCoeffIso.inv).naturality
      (TopCat.ofHom f))
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact congrArg (fun g => g.hom c) h

/-- `Canon.Hurewicz.toHomology` agrees with `Published2.Homology.hurewiczMap`: for every element of
the abelianised fundamental group, the isomorphism of the two first homology groups carries the
value of the first homomorphism to that of the homomorphism that the second one induces. -/
theorem toHomology_eq (x : X) (a : Additive (Abelianization (FundamentalGroup X x))) :
    homologyEquiv X ((Canon.Hurewicz.toHomology x).hom a) =
      (Abelianization.lift (Published2.Homology.hurewiczMap x) a.toMul).toAdd := by
  obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective a.toMul
  obtain rfl : Additive.ofMul (Abelianization.of p) = a := congrArg Additive.ofMul hp
  change _ = (Published2.Homology.hurewiczMap x p).toAdd
  rw [Published2.Homology.toAdd_hurewiczMap]
  induction p using Quotient.inductionOn with | _ γ
  apply (ModuleCat.mono_iff_injective ((singularChainComplexB ℤ X).homologyι 1)).1 inferInstance
  refine Eq.trans ?_ (Hurewicz.homologyι_loopClass_mk (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    (coeffEquiv ℤ) γ).symm
  let φ := (chainIso X).hom
  let z := (Canon.Hurewicz.toHomology x).hom (Additive.ofMul (Abelianization.of ⟦γ⟧))
  have h₁ := congrArg (fun f => f.hom z) (HomologicalComplex.homologyι_naturality φ 1)
  have h₂ := congrArg (fun f => f.hom (Additive.ofMul (Abelianization.of ⟦γ⟧)))
    (Canon.Hurewicz.toHomology_ι x)
  have h₃ := congrArg (fun f => f.hom (Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex γ)))
    (HomologicalComplex.p_opcyclesMap φ 1)
  refine h₁.trans ((congrArg (HomologicalComplex.opcyclesMap φ 1).hom h₂).trans (h₃.trans ?_))
  exact congrArg ((singularChainComplexB ℤ X).pOpcycles 1).hom
    (chainEquiv_toChain (Canon.Hurewicz.pathSimplex γ))

/-- The additive homomorphism `FurtherTheorems.hurewicz` is `Published2.Homology.hurewiczMap`. -/
theorem hurewicz_eq (x : X) (p : FundamentalGroup X x) :
    FurtherTheorems.hurewicz x (Additive.ofMul p) = (Published2.Homology.hurewiczMap x p).toAdd :=
  (FurtherTheorems.loopHomologyClass_eq_loopClass p).trans
    (Published2.Homology.toAdd_hurewiczMap x p).symm

end Published.Links.HurewiczMap

import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.GenericPurity
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MemberStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Constant
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Extension

/-!
# Generic purity and the stalks of the sections with support

On an open part of every closed substack of the quotient stack of a web, the sections of the
constant sheaf with support in the closed substack are a sheaf in one degree. Its stalks have rank
one, and the geometric Frobenius automorphism acts on them by a power of the number of elements of
the base field.

## Main results

* `WebsterWilliamson.Web.exists_extension_closedPart_iso`
-/

open CategoryTheory DerivedCategory Limits StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  {R : Type} [CommRing R] {M : ℕᵒᵖ ⥤ ModuleCat.{0} R}

/-- The stalks of a constant Weil sheaf with the Frobenius automorphism. -/
theorem nonempty_stalk_constantSystem_iso [Algebra.IsAlgebraic k F] (θ : Aut M)
    {P : (lisseEtaleTopology S F).Point} {n : ℕ} (f : frobeniusPoint^[n] P ≅ P) :
    Nonempty ((systemStalk f).obj (Weil.constantSystem S F θ) ≅ ⟨M, (θ ^ n).hom⟩) := by
  refine ⟨(Endofunctor.Algebra.isoMk (constantSystemStalk P θ) ?_).symm⟩
  exact (Category.assoc ..).symm.trans ((congrArg (· ≫ _)
    (constantSystemStalk_comp_sheafFiber θ f.hom)).trans
      (constantSystemStalk_comp_stalkFrobeniusPow θ n P))

variable [IsAlgClosure k F]

/-- The stalks of the restriction of a sheaf to the complement of an open substack, at the points of
the complement. -/
theorem nonempty_systemStalk_cokernel_iso {U : OpenPart S} {P : GeometricPoint S F}
    (hP : P.point ∉ U.1 F) {n : ℕ} (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint)
    (X : Charts.WeilSheaf S F R) : Nonempty ((toSystem S F R ⋙ systemStalk f).obj X ≅
      (cokernel (Charts.extensionByZeroAdjunction F R U).counit ⋙ toSystem S F R ⋙
        systemStalk f).obj X) := by
  have := isIso_systemStalk_map f _
    (isIso_memberStalk_cokernel_π (U := U) hP ((toSystem S F R).obj X))
  exact ⟨@asIso _ _ _ _ _ this ≪≫ (systemStalk f).mapIso ((cokernelCounitSquare
    (restrictionIso F R U) (Charts.extensionByZeroAdjunction F R U)
      (.ofIsRightAdjoint (Weil.restriction F U R))).symm.app X)⟩

end

namespace Web

variable {N : ℕ} {W : Web N} {k : Type} [Field k] [Fintype k] {U V : OpenPart (W.stack k)}

/-- **Generic purity** on the quotient stack of a web, with the stalks. In every open substack that
meets the complement of `U` there is a smaller one, where the sections of the constant sheaf with
support in the complement of `U` are a sheaf in the degree `2 r`. Its stalks at the points of the
complement have rank one, and Frobenius acts on them by the powers of `q ^ r`. -/
theorem exists_extension_closedPart_iso [Finite W.Vertex] [Finite W.Edge] (h : ¬ V.1 ≤ U.1)
    (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
    {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O]
    [HasFrobeniusForm ℤ_[ℓ] O] {q : Oˣ} (hq : (q : O) = Nat.card k) :
    ∃ (V' : OpenPart (W.stack k)) (r : ℕ) (X : Charts.WeilSheaf (W.stack k) F O), V'.1 ≤ V.1 ∧
      ¬ V'.1 ≤ U.1 ∧ IsZero ((Charts.restriction F O U).obj X) ∧
      Nonempty ((Charts.extension F O V' false).obj ((Charts.closedPart F O U true).obj
          ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))) ≅
        (Charts.extension F O V' false).obj (((Plus.singleFunctor _ 0).obj X)⟦(-(2 * r) : ℤ)⟧)) ∧
      ∀ P : GeometricPoint (W.stack k) F, P.point ∉ U.1 F → ∀ {n : ℕ}
        (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint), Nonempty ((systemStalk f).obj
          ((toSystem _ F O).obj X) ≅ ⟨adicQuotients ℓ O, (scalarAut _ (q ^ (r * n))).hom⟩) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨V', r, h₁, h₂, -, H⟩ := exists_openRestriction_closedPart_iso h F (ℓ := ℓ) (O := O) hq
  obtain ⟨e⟩ := H 1
  obtain ⟨E, -, ⟨i⟩⟩ := exists_extension_false_iso F V' O
  let adj := Charts.extensionByZeroAdjunction F O U
  have := (Charts.restrictionAdjunction F O U).leftAdjoint_preservesColimits
  obtain ⟨_, _⟩ := exact_cokernel_counit adj (Charts.restrictionAdjunction F O U)
  rw [mul_one, map_one, zero_sub] at e
  let Y := locallyConstantSheaf (S := W.stack k) F (adicQuotients ℓ O) (scalarAut _ (q ^ r)) ∅
  refine ⟨V', r, (cokernel adj.counit).obj Y, h₁, h₂, kernel_cokernel_counit adj Y,
    ⟨i.app _ ≪≫ E.mapIso (e ≪≫ (openRestriction F O V').mapDerivedPlus.mapIso ((shiftFunctor _
      (-(2 * r) : ℤ)).mapIso ((rightDerivedSingleIso (cokernel adj.counit)).app Y))) ≪≫
        i.symm.app _⟩, fun P hP n f ↦ ?_⟩
  obtain ⟨j⟩ := nonempty_systemStalk_cokernel_iso hP f Y
  obtain ⟨j'⟩ := nonempty_stalk_constantSystem_iso (S := W.stack k) (scalarAut (adicQuotients ℓ O)
    (q ^ r)) f
  rw [← map_pow, ← pow_mul] at j'
  exact ⟨j.symm ≪≫ (systemStalk f).mapIso (toSystemConstantIso _) ≪≫ j'⟩

end Web

end WebsterWilliamson

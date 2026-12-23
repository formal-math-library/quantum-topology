/-
Lie bialgebras over the power series ring as quasiclassical limits of QUE algebras.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.EnvelopingHopf
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.PrimitiveRecovery
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.QUELimit

/-!
# Lie bialgebras over the power series ring as quasiclassical limits

Let `a` be a Lie bialgebra over `k⟦ħ⟧` and `g` the Lie algebra to which it reduces modulo `ħ`.
The enveloping algebra of `a` is a co-Poisson deformation of `U(g)` whose primitive elements are
`a`.  So `a` is the quasiclassical limit of a QUE algebra.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.LimitLie`: the Lie algebra modulo `ħ`.

## Main results

* `FurtherTheorems.EtingofKazhdan.Quantisation.exists_limitFunctor_iso`: the quasiclassical limit.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory FormalHom
open FormalHom.SeriesModule (envObj)
open FurtherTheorems.LieQuantization
open scoped TensorProduct MonObj Polynomial

namespace FurtherTheorems.EtingofKazhdan

section Limit

variable {k : Type u} [Field k] (a : FormalLieBialgCat.{u, v} k)

/-- The Lie algebra to which a Lie bialgebra over `k⟦ħ⟧` reduces modulo `ħ`. -/
def LimitLie : Type v :=
  a.carrier

namespace LimitLie

instance : AddCommGroup (LimitLie a) :=
  a.addCommGroup

instance : Module k (LimitLie a) :=
  a.module

instance : LieRing (LimitLie a) where
  bracket x y := a.bracket 0 x y
  add_lie x y z := LinearMap.map_add₂ (a.bracket 0) x y z
  lie_add x y z := map_add (a.bracket 0 x) y z
  lie_self x := a.bracket_self 0 x
  leibniz_lie x y z := by
    have h := a.jacobi 0 x y z
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Finset.sum_singleton] at h
    exact h

instance : LieAlgebra k (LimitLie a) where
  lie_smul c x y := map_smul (a.bracket 0 x) c y

end LimitLie

/-- The Lie bialgebra over `k⟦ħ⟧` with the opposite cobracket. -/
def negFormal : FormalLieBialgCat.{u, v} k where
  carrier := a.carrier
  bracket := a.bracket
  cobracket := -a.cobracket
  bracket_self := a.bracket_self
  jacobi := a.jacobi
  cobracket_mem_span n x := neg_mem (a.cobracket_mem_span n x)
  coJacobi n x := by simpa using a.coJacobi n x
  cocycle n x y := by
    simp only [Pi.neg_apply, LinearMap.neg_apply, map_neg]
    rw [Finset.sum_neg_distrib, a.cocycle n x y, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by abel

/-- The opposite cobracket in the category of series. -/
theorem cobracket_negFormal : LieBialgObj.cobracket (L := seriesObj (negFormal a)) =
    -LieBialgObj.cobracket (L := seriesObj a) :=
  SeriesModule.hom_ext <| funext fun n => LinearMap.ext fun x => map_neg (TensorProduct.map
    (ULift.moduleEquiv : ULift.{u} a.carrier ≃ₗ[k] a.carrier).symm.toLinearMap
    (ULift.moduleEquiv : ULift.{u} a.carrier ≃ₗ[k] a.carrier).symm.toLinearMap)
      (a.cobracket n x.down)

end Limit

namespace Quantisation

variable (Q : Quantisation.{max u v} ℚ) {k : Type u} [Field k] [CharZero k]

/-- A Lie bialgebra over `k⟦ħ⟧` is the quasiclassical limit of a QUE algebra if the structure maps
of its enveloping algebra, for the opposite cobracket, are classical and reduce to those of
`U(g)`. -/
theorem exists_limitFunctor_iso (a : FormalLieBialgCat.{u, v} k)
    [MonObj (envObj k (LimitLie a))]
    (P : Enveloping (seriesObj (negFormal a)) (envObj k (LimitLie a)))
    (h0 : ∀ x, P.incl.series 0 x = UniversalEnvelopingAlgebra.ι k (show LimitLie a from x.down))
    (hP : HopfMaps.IsClassical.{max u v} P.maps (constantPart ℚ) Polynomial.X)
    (hP' : P.maps.IsEnveloping) :
    ∃ A, Nonempty ((Q.limitFunctor k).obj A ≅ a) := by
  obtain ⟨A, hA⟩ := Q.exists_queFunctor_obj_eq hP hP'
  refine ⟨A, ?_⟩
  change Nonempty ((primitiveFunctor k).obj ((Q.queFunctor k).obj A) ≅ a)
  rw [hA]
  refine CoPoissonEnv.nonempty_iso (A := CoPoissonEnv.ofMaps hP hP') (i := P.incl) ?_ ?_ ?_
    (LinearEquiv.refl k _) h0
  · exact P.isLieHom
  · have h : P.incl ≫ (P.comul - inl _ - inr _) = 0 := by
      rw [Preadditive.comp_sub, Preadditive.comp_sub, P.incl_comul]
      abel
    exact h
  · have h : P.incl ≫ (-P.cobracket) =
        -(LieBialgObj.cobracket (L := seriesObj (negFormal a)) ≫ (P.incl ⊗ₘ P.incl)) := by
      rw [Preadditive.comp_neg, P.incl_cobracket]
    refine h.trans ?_
    rw [cobracket_negFormal]
    exact (congrArg Neg.neg (Preadditive.neg_comp _ _)).trans (neg_neg _)

end Quantisation

end FurtherTheorems.EtingofKazhdan

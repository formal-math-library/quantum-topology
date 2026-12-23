import Canon.HigherFusion.Condensation.Proofs.Calculus.Calculus
import Canon.HigherFusion.Condensation.Proofs.Calculus.Products
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete.Witnesses.CoherentPairs
import Canon.Lemmas.HigherFusion.Condensation.CellsYoneda
import Canon.Lemmas.HigherFusion.Condensation.ChainObjects

/-!
# Composition of functors into spaces of arrows

In an (n+1)-fold Segal space a functor `φ` from `A` to the arrows from `a` to `b` and a functor `ψ`
from `A` to those from `b` to `c` have a composite, a functor from `A` to the arrows from `a` to
`c` with value the composite of `φ(x)` and `ψ(x)` at `x`. On classes of functors up to equivalence
it is an operation. If one of the two functors is constant this is the whiskering of the other with
an arrow.

## Main definitions

* `HigherFusion.Condensation.compClass hX φ ψ`: the composite of two classes.
* `HigherFusion.Condensation.constClass A p`: the class of the functor constant at `p`.

## Main results

* `HigherFusion.Condensation.compClass_eq`: the composite is the long edge of any functor to the
  composition witnesses with the given short edges.
* `HigherFusion.Condensation.evalAt_compClass`: the values of the composite.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {A : NUpleSimplicialSpace.{u} n}
  {a b c : X.Obj}

/-- A class of functors to the composition witnesses is a pair of classes of functors to the
arrows: those of its two short edges. -/
theorem bijective_edgeClasses (hX : IsNFoldSegal X) (a b c : X.Obj) :
    Function.Bijective fun t : SSet.π₀ (coherentNat A (X.compSpace a b c)) =>
      (SSet.mapπ₀ (coherentNat.postcomp A (X.compFirst a b c)) t,
        SSet.mapπ₀ (coherentNat.postcomp A (X.compSecond a b c)) t) := by
  have key := FurtherTheory.GappedBoundary.bijective_pair_of_lift (S := A) (X.compEdges a b c)
    (isWeakEquivalence_compEdges_app hX a b c) (kanComplex_compSpace_obj hX.kanComplex_level a b c)
    (kanComplex_homSpace_obj hX.kanComplex_level a b)
    (kanComplex_homSpace_obj hX.kanComplex_level b c)
  rw [compEdges, lift_fst, lift_snd] at key
  refine ⟨fun t t' h => ?_, fun ⟨φ, ψ⟩ => ?_⟩
  · obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective t
    obtain ⟨t', rfl⟩ := SSet.π₀.mk_surjective t'
    simp only [SSet.mapπ₀_mk, Prod.mk.injEq] at h
    exact (key ((coherentNat.postcomp A (X.compFirst a b c)).app (op ⦋0⦌) t)
      ((coherentNat.postcomp A (X.compSecond a b c)).app (op ⦋0⦌) t)).2 t t' h.1 h.2
  · obtain ⟨φ, rfl⟩ := SSet.π₀.mk_surjective φ
    obtain ⟨ψ, rfl⟩ := SSet.π₀.mk_surjective ψ
    obtain ⟨t, h₁, h₂⟩ := (key φ ψ).1
    exact ⟨SSet.π₀.mk t, Prod.ext ((SSet.mapπ₀_mk _ t).trans h₁) ((SSet.mapπ₀_mk _ t).trans h₂)⟩

/-- **The composite** of two classes of functors to spaces of arrows. -/
noncomputable def compClass (hX : IsNFoldSegal X) (φ : SSet.π₀ (coherentNat A (X.homSpace a b)))
    (ψ : SSet.π₀ (coherentNat A (X.homSpace b c))) : SSet.π₀ (coherentNat A (X.homSpace a c)) :=
  SSet.mapπ₀ (coherentNat.postcomp A (X.compComposite a b c))
    ((Equiv.ofBijective _ (bijective_edgeClasses hX a b c)).symm (φ, ψ))

/-- The composite of the short edges of a functor to the composition witnesses is its long
edge. -/
theorem compClass_eq (hX : IsNFoldSegal X) {φ : SSet.π₀ (coherentNat A (X.homSpace a b))}
    {ψ : SSet.π₀ (coherentNat A (X.homSpace b c))} (t : SSet.π₀ (coherentNat A (X.compSpace a b c)))
    (h₁ : SSet.mapπ₀ (coherentNat.postcomp A (X.compFirst a b c)) t = φ)
    (h₂ : SSet.mapπ₀ (coherentNat.postcomp A (X.compSecond a b c)) t = ψ) :
    compClass hX φ ψ = SSet.mapπ₀ (coherentNat.postcomp A (X.compComposite a b c)) t :=
  congrArg _ ((Equiv.symm_apply_eq _).2 (Prod.ext h₁.symm h₂.symm))

/-- Two classes of functors to spaces of arrows are the short edges of a functor to the composition
witnesses. -/
theorem exists_edgeClasses (hX : IsNFoldSegal X) (φ : SSet.π₀ (coherentNat A (X.homSpace a b)))
    (ψ : SSet.π₀ (coherentNat A (X.homSpace b c))) :
    ∃ t : SSet.π₀ (coherentNat A (X.compSpace a b c)),
      SSet.mapπ₀ (coherentNat.postcomp A (X.compFirst a b c)) t = φ ∧
        SSet.mapπ₀ (coherentNat.postcomp A (X.compSecond a b c)) t = ψ := by
  obtain ⟨t, ht⟩ := (bijective_edgeClasses hX a b c).2 (φ, ψ)
  exact ⟨t, congrArg Prod.fst ht, congrArg Prod.snd ht⟩

/-- **The values of a composite**: at an object `x` it is the composite of the values. -/
theorem evalAt_compClass (hX : IsNFoldSegal X) (x : A.Obj)
    (φ : SSet.π₀ (coherentNat A (X.homSpace a b))) (ψ : SSet.π₀ (coherentNat A (X.homSpace b c)))
    (t : (X.compSpace a b c).Obj)
    (h₁ : SSet.π₀.mk (objMap (X.compFirst a b c) t) =
      SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) x) φ)
    (h₂ : SSet.π₀.mk (objMap (X.compSecond a b c) t) =
      SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) x) ψ) :
    SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) x) (compClass hX φ ψ) =
      SSet.π₀.mk (objMap (X.compComposite a b c) t) := by
  obtain ⟨s, rfl, rfl⟩ := exists_edgeClasses hX φ ψ
  obtain ⟨u, hu⟩ := SSet.π₀.mk_surjective
    (SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) x) s)
  have key : ∀ {S : NUpleSimplicialSpace.{u} n} (f : X.compSpace a b c ⟶ S),
      SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) x)
        (SSet.mapπ₀ (coherentNat.postcomp A f) s) = SSet.π₀.mk (objMap f u) := fun f => by
    rw [← SSet.mapπ₀_comp_apply, coherentNat.postcomp_evalAt, SSet.mapπ₀_comp_apply, ← hu]
    exact SSet.mapπ₀_mk _ u
  rw [compClass_eq hX _ rfl rfl, key]
  exact π₀_mk_compComposite_congr hX u t ((key _).symm.trans h₁.symm) ((key _).symm.trans h₂.symm)

/-- Objects in one path component give equivalent constant functors. -/
theorem π₀_mk_constantAt_congr {S : NUpleSimplicialSpace.{u} n} {p p' : S.Obj}
    (h : SSet.π₀.mk p = SSet.π₀.mk p') :
    SSet.π₀.mk (coherentNat.ofNatTrans (constantAt p A)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (constantAt p' A)) := by
  let R : NUpleSimplicialSpace.{u} n := (representableFunctor.{u} n).obj (zeroIndex n)
  let o : R.Obj := (representableUniversalElement.{u} (zeroIndex n)).elt
  have hw : IsWeakEquivalence (coherentNat.evalAt (F := R) (G := S) (op (zeroIndex n)) o) :=
    (representableUniversalElement.{u} (zeroIndex n)).isWeakEquivalence_evalAt S
  have hv : ∀ y : S.Obj, SSet.mapπ₀ (coherentNat.evalAt (F := R) (G := S) (op (zeroIndex n)) o)
      (SSet.π₀.mk (coherentNat.ofNatTrans (constantAt y R))) = SSet.π₀.mk y := fun y => by
    rw [SSet.mapπ₀_mk, coherentNat.evalAt_ofNatTrans]
    exact congrArg SSet.π₀.mk (objMap_constantAt y o)
  have h' := congrArg (SSet.mapπ₀ (coherentNat.precomp (constantAt o A) S))
    (hw.bijective_mapπ₀.1 ((hv p).trans (h.trans (hv p').symm)))
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans,
    coherentNat.precomp_ofNatTrans, comp_constantAt, comp_constantAt] at h'

/-- The class of the functors from `A` that are constant at an object of the path component `p`. -/
def constClass (A : NUpleSimplicialSpace.{u} n) {S : NUpleSimplicialSpace.{u} n}
    (p : SSet.π₀ (S.obj (op (zeroIndex n)))) : SSet.π₀ (coherentNat A S) :=
  SSet.π₀.lift (fun p : S.Obj => SSet.π₀.mk (coherentNat.ofNatTrans (constantAt p A)))
    (fun _ _ e => π₀_mk_constantAt_congr (SSet.π₀.sound e)) p

/-- The class of a constant functor. -/
theorem constClass_mk {S : NUpleSimplicialSpace.{u} n} (p : S.Obj) :
    constClass A (SSet.π₀.mk p) = SSet.π₀.mk (coherentNat.ofNatTrans (constantAt p A)) :=
  rfl

/-- A constant functor has its constant value. -/
theorem evalAt_constClass {S : NUpleSimplicialSpace.{u} n}
    (p : SSet.π₀ (S.obj (op (zeroIndex n)))) (x : A.Obj) :
    SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) x) (constClass A p) = p := by
  obtain ⟨p, rfl⟩ := p.mk_surjective
  rw [constClass_mk, SSet.mapπ₀_mk, coherentNat.evalAt_ofNatTrans]
  exact congrArg SSet.π₀.mk (objMap_constantAt p x)

end HigherFusion.Condensation

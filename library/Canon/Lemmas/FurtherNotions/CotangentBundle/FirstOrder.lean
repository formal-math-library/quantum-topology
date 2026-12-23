import Canon.ClassicalLanglands.DModule.OrderFiltration
import Canon.Lemmas.FurtherNotions.CotangentBundle.FormAlgebra

/-!
# Products of operators of order at most one

The functions on an open act by multiplication on the operators of order at most one. Products of
such operators, in their symmetric algebra, have symbols.

## Main definitions

* `FurtherNotions.CotangentBundle.firstOrderModule`: operators of order at most one as a module.
* `FurtherNotions.CotangentBundle.firstOrderSymbol`: the symbol of a product of them.
-/

universe u

noncomputable section

namespace FurtherNotions.CotangentBundle

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- The additive structure of the operators of order at most one, as a shortcut for instance
search. -/
@[implicit_reducible]
def firstOrderMonoid (U : X.left.Opens) : AddCommMonoid (orderFiltration X U 1) :=
  inferInstance

attribute [local instance] firstOrderMonoid

/-- The functions on an open act by multiplication on the operators of order at most one. -/
@[implicit_reducible]
def firstOrderModule (U : X.left.Opens) : Module Γ(X.left, U) (orderFiltration X U 1) where
  smul a P := ⟨mulOn X U a * P.1,
    mul_mem_orderFiltration (p := 0) (fun _ => IsDifferentialOperatorLE.lsmul _) P.2⟩
  one_smul P := Subtype.ext (by change mulOn X U 1 * P.1 = P.1; rw [map_one, one_mul])
  mul_smul a b P := Subtype.ext (by
    change mulOn X U (a * b) * P.1 = mulOn X U a * (mulOn X U b * P.1)
    rw [map_mul, mul_assoc])
  smul_zero a := Subtype.ext (mul_zero _)
  smul_add a P Q := Subtype.ext (mul_add _ _ _)
  add_smul a b P := Subtype.ext (by
    change mulOn X U (a + b) * P.1 = mulOn X U a * P.1 + mulOn X U b * P.1
    rw [map_add, add_mul])
  zero_smul P := Subtype.ext (by change mulOn X U 0 * P.1 = 0; rw [map_zero, zero_mul])

attribute [local instance] firstOrderModule

/-- Restriction of the operators of order at most one. -/
def restrictFirstOrder {U V : X.left.Opens} (h : V ≤ U) :
    orderFiltration X U 1 →ₛₗ[(restrictSections X h).toRingHom] orderFiltration X V 1 where
  toFun P := ⟨restrictOperators X h P.1, restrictOperators_mem_orderFiltration X h P.2⟩
  map_add' _ _ := Subtype.ext (map_add (restrictOperators X h) _ _)
  map_smul' a _ := Subtype.ext ((map_mul (restrictOperators X h) _ _).trans (congrArg (· * _)
    (Subtype.ext (funext fun W => congrArg (Algebra.lsmul k k _)
      (restrictSections_restrictSections X h W.2 a).symm))))

theorem mapSymmetric_restrictFirstOrder_self (U : X.left.Opens) :
    mapSymmetric (restrictFirstOrder X (le_refl U)) = RingHom.id _ :=
  mapSymmetric_eq_id (restrictSections_self X U) fun _ => rfl

theorem mapSymmetric_restrictFirstOrder_comp {U V W : X.left.Opens} (h : V ≤ U) (h' : W ≤ V) :
    (mapSymmetric (restrictFirstOrder X h')).comp (mapSymmetric (restrictFirstOrder X h)) =
      mapSymmetric (restrictFirstOrder X (h'.trans h)) :=
  mapSymmetric_comp_eq (restrictSections_restrictSections X h h') fun _ => rfl

/-- The ring structure of `gr D_X(U)`, as a shortcut for instance search. -/
@[implicit_reducible]
def symbolsCommRing (U : X.left.Opens) : CommRing (SymbolRing X U) :=
  inferInstance

attribute [local instance] symbolsCommRing

variable {X} in
theorem functionSymbol_eq_principalSymbol {U : X.left.Opens} (a : Γ(X.left, U)) :
    functionSymbol X U a =
      principalSymbol (p := 0) (mulOn X U a) fun _ => IsDifferentialOperatorLE.lsmul _ :=
  congrArg (Ideal.Quotient.mk _)
    (Subtype.ext (Polynomial.monomial_zero_left (a := mulOn X U a)).symm)

/-- The symbols of products of operators of order at most one. -/
def firstOrderSymbol (U : X.left.Opens) :
    SymmetricAlgebra Γ(X.left, U) (orderFiltration X U 1) →+* SymbolRing X U :=
  letI := (functionSymbol X U).toAlgebra
  (SymmetricAlgebra.lift (R := Γ(X.left, U))
    { toFun := fun P : orderFiltration X U 1 => principalSymbol P.1 P.2
      map_add' := fun P Q => congrArg (Ideal.Quotient.mk _)
        (Subtype.ext ((Polynomial.monomial 1).map_add P.1 Q.1))
      map_smul' := fun a P => ((congrArg (· * principalSymbol P.1 P.2)
        (functionSymbol_eq_principalSymbol a)).trans (principalSymbol_mul _ P.2)).symm }).toRingHom

theorem firstOrderSymbol_comp (U : X.left.Opens) :
    (firstOrderSymbol X U).comp (algebraMap Γ(X.left, U) _) = functionSymbol X U :=
  letI := (functionSymbol X U).toAlgebra
  RingHom.ext fun a => AlgHom.commutes
    (SymmetricAlgebra.lift _ : SymmetricAlgebra Γ(X.left, U) (orderFiltration X U 1) →ₐ[_] _) a

end FurtherNotions.CotangentBundle

end

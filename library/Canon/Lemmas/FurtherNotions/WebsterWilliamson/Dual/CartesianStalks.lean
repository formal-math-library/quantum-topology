import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Localisation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.FrobeniusZeros
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StrataSupport

/-!
# The stalks of constructible complexes along a map of points

A map between geometric points gives isomorphisms of the stalks of the sheaves that are compatible
with inverse images. So a constructible complex has no stalks at a point, if it has none at the
image of the point in another scheme over the stack.

## Main results

* `WebsterWilliamson.isZeroAt_of_scheme_hom`
-/

open CategoryTheory DerivedCategory Idempotents

noncomputable section

namespace WebsterWilliamson

/-- A natural map that is an isomorphism at an object is one at its direct summands. -/
theorem isIso_app_of_retract {C D : Type*} [Category* C] [Category* D] {G H : C ⥤ D} (τ : G ⟶ H)
    {X Y : C} (r : Retract X Y) (h : IsIso (τ.app Y)) : IsIso (τ.app X) :=
  (MorphismProperty.isomorphisms D).of_retract (NatTrans.retractArrowApp τ r) h

/-- Isomorphic representations have the same elements that a member of the monoid fixes. -/
theorem eq_zero_of_iso {K H : Type*} [CommRing K] [Monoid H] {A B : Rep K H} (e : A ≅ B) {a : H}
    (h : ∀ v : A, A.ρ a v = v → v = 0) {v : B} (hv : B.ρ a v = v) : v = 0 :=
  (congr(($(e.inv_hom_id)).hom v)).symm.trans ((congrArg e.hom.hom (h _
    ((Rep.hom_comm_apply e.inv a v).symm.trans (congrArg _ hv)))).trans (map_zero _))

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

section

variable [Algebra.IsAlgebraic k F] {O : Type} [CommRing O] {P Q : (lisseEtaleTopology S F).Point}
  {n r : ℕ} (f : frobeniusPoint^[n] P ≅ P) (g : frobeniusPoint^[r] Q ≅ Q)

section

variable (i : (stalkSystem Q : WeilSystem S F O ⥤ _) ⟶ stalkSystem P)

/-- A map of the stalks of Weil sheaves gives a map of their products with the transition maps. -/
def transitionRepHom :
    (systemStalk g ⋙ productRep O) ⋙ Rep.resFunctor (.inr (Multiplicative ℕ) (Multiplicative ℕ)) ⟶
      (systemStalk f ⋙ productRep O) ⋙ Rep.resFunctor (.inr _ _) where
  app V := productRepHom (A := (systemStalk g).obj V) (B := (systemStalk f).obj V) (i.app V)
  naturality V W a := congrArg
    (productRepHom (A := (systemStalk g).obj V) (B := (systemStalk f).obj W)) (i.naturality a)

theorem isIso_transitionRepHom (V : WeilSystem S F O) [IsIso (i.app V)] :
    IsIso ((transitionRepHom f g i).app V) :=
  let j : (stalkSystem P).obj V ⟶ (stalkSystem Q).obj V := inv (i.app V)
  ⟨productRepHom (A := (systemStalk f).obj V) (B := (systemStalk g).obj V) j,
    congrArg (productRepHom (A := (systemStalk g).obj V) (B := (systemStalk g).obj V))
      (IsIso.hom_inv_id (i.app V)),
    congrArg (productRepHom (A := (systemStalk f).obj V) (B := (systemStalk f).obj V))
      (IsIso.inv_hom_id (i.app V))⟩

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- A map of the stalks of Weil sheaves gives a map of the stalks with coefficients in the algebraic
closure. -/
def largeTransitionHom (i : (stalkSystem Q : WeilSystem S F (IntegerRing E) ⥤ _) ⟶ stalkSystem P) :
    largeStalk E g ⋙ Rep.resFunctor (.inr (Multiplicative ℕ) (Multiplicative ℕ)) ⟶
      largeStalk E f ⋙ Rep.resFunctor (.inr _ _) :=
  let e : ((systemStalk g ⋙ productRep (IntegerRing E)) ⋙ extendRep _ (AlgebraicClosure ℚ_[ℓ]) _) ⋙
      Rep.resFunctor (.inr (Multiplicative ℕ) (Multiplicative ℕ)) ⟶
        ((systemStalk f ⋙ productRep (IntegerRing E)) ⋙ extendRep _ (AlgebraicClosure ℚ_[ℓ]) _) ⋙
          Rep.resFunctor (.inr _ _) :=
    Functor.whiskerRight (transitionRepHom f g i) (extendRep _ _ _)
  ScalarExtension.karoubiNatTrans <| (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (largeStalkIso E g).hom _ ≫ e ≫
      Functor.whiskerRight (largeStalkIso E f).inv _ ≫ (Functor.associator _ _ _).hom

theorem isIso_largeTransitionHom
    (i : (stalkSystem Q : WeilSystem S F (IntegerRing E) ⥤ _) ⟶ stalkSystem P)
    (V : WeilSystem S F (IntegerRing E)) [IsIso (i.app V)] :
    IsIso ((largeTransitionHom f g i).app ((ScalarExtension.of _ _ _ ⋙ toKaroubi _).obj V)) := by
  have h := isIso_transitionRepHom f g i V
  rw [largeTransitionHom, ScalarExtension.karoubiNatTrans_app]
  have h₁ := @Functor.map_isIso _ _ _ _ _ _ (extendRep _ (AlgebraicClosure ℚ_[ℓ]) _) _ h
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' inferInstance
    (IsIso.comp_isIso' h₁ inferInstance))

/-- A map of the stalks of Weil sheaves that is an isomorphism for `V` gives isomorphisms for the
direct summands of `V` with coefficients in the algebraic closure. -/
theorem nonempty_largeStalk_iso
    (i : (stalkSystem Q : WeilSystem S F (IntegerRing E) ⥤ _) ⟶ stalkSystem P)
    {V : WeilSystem S F (IntegerRing E)} [IsIso (i.app V)] {X : LargeSheaf S F E}
    (s : Retract X ((ScalarExtension.of _ _ _ ⋙ toKaroubi _).obj V)) :
    Nonempty ((largeStalk E g ⋙ Rep.resFunctor (.inr (Multiplicative ℕ) (Multiplicative ℕ))).obj X ≅
      (largeStalk E f ⋙ Rep.resFunctor (.inr _ _)).obj X) :=
  have := isIso_app_of_retract _ s (isIso_largeTransitionHom f g i V)
  ⟨asIso ((largeTransitionHom f g i).app X)⟩

end

variable [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} {P Q : GeometricPoint S F} {r : ℕ}
  (g : frobeniusPoint^[r] Q.toPoint ≅ Q.toPoint)

/-- A complex whose cohomology sheaves are compatible with inverse images has no stalks at a point,
if it has none at the image of the point. -/
theorem isZeroAt_of_toPoint_hom (π : P.toPoint ⟶ Q.toPoint)
    {L : Plus (WeilSystem S F (IntegerRing E))} (hL : cohomologyProperty (cartesianSystem S F _) L)
    {X : LargeComplex S F E} (t : Retract X ((ScalarExtension.of _ _ _ ⋙ toKaroubi _).obj L))
    (h : ∀ (j : ℤ) (v : (largeCohomology g j).obj X),
      ((largeCohomology g j).obj X).ρ (1, .ofAdd 1) v = v → v = 0) : IsZeroAt P X := by
  intro n f _ j v hv
  obtain ⟨s⟩ := nonempty_retract_of_iso (largeHomologyIso S F E j) t
  let i : (stalkSystem Q.toPoint : WeilSystem S F (IntegerRing E) ⥤ _) ⟶ stalkSystem P.toPoint :=
    Functor.whiskerLeft (forgetSystem S F _) ((Functor.whiskeringRight _ _ _).map π.sheafFiber)
  have : IsIso (i.app ((Plus.homologyFunctor _ j).obj L)) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun m ↦ (hL j m).isIso π
  obtain ⟨e⟩ := nonempty_largeStalk_iso f g i s
  exact eq_zero_of_iso e (h j) hv

/-- An object of the equivariant derived category has no stalks at a point, if it has none at the
image of the point under a map of schemes. -/
theorem isZeroAt_of_scheme_hom [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]
    (f : P.scheme ⟶ Q.scheme) (hf : P.value.comp f.algHom = Q.value)
    {X : Weil.RationalComplex S F E} (h : ∀ (j : ℤ) (v : (largeCohomology g j).obj
      ((toLarge S F E).obj X)), ((largeCohomology g j).obj ((toLarge S F E).obj X)).ρ
        (1, .ofAdd 1) v = v → v = 0) : IsZeroAt P ((toLarge S F E).obj X) := by
  obtain ⟨L, ⟨s⟩⟩ := Weil.exists_retract_ofLattice X
  obtain ⟨t⟩ := nonempty_retract_of_iso (toLargeIso S F E) s
  obtain ⟨π, -⟩ := GeometricPoint.exists_hom f hf
  exact isZeroAt_of_toPoint_hom g π (cohomologyProperty_cartesianSystem L.property) t h

end WebsterWilliamson

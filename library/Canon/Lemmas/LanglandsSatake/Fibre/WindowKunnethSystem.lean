import Canon.Lemmas.LanglandsSatake.Convolution.SmoothExternalSystem
import Canon.Lemmas.LanglandsSatake.Fibre.WindowKunneth
import Canon.Lemmas.LanglandsSatake.Fibre.PairingWindows

/-!
# Quasi-coherent modules in the system of external products of smooth spaces

The quasi-coherent modules on quasi-compact separated smooth spaces are closed under the external
products of the system, and there the products of their classes out of the point are bijective:
the Künneth inputs of the monoidal structure on the classes of windows, in the terms of the
system.

## Main definitions

* `LanglandsSatake.KunnethBijective`

## Main results

* `LanglandsSatake.quasicoherentModules_ext`
* `LanglandsSatake.KunnethBijective.pointInputs`
* `LanglandsSatake.kunnethBijective_smoothExternalSystem`
-/

noncomputable section

universe w u

open CategoryTheory Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

open SmoothSpace

variable {k : Type u} [Field k] [CharZero k]

/-- External products of quasi-coherent modules in the system are quasi-coherent. -/
theorem quasicoherentModules_ext {P Q : SmoothSpace k} {A : P.Modules} {B : Q.Modules}
    (hA : quasicoherentModules P A) (hB : quasicoherentModules Q B) :
    quasicoherentModules (((smoothExternalSystem k).tensor.obj P).obj Q)
      ((((smoothExternalSystem k).ext P Q).obj A).obj B) :=
  quasicoherentModules_externalProduct hA hB

/-- The Künneth formula out of the point for any spelling of the external product. -/
theorem bijective_product_of_heq_externalProduct {P Q : SmoothSpace k}
    [HasExt.{w} P.Modules] [HasExt.{w} Q.Modules] [EnoughInjectives P.Modules]
    [EnoughInjectives Q.Modules] {R : Over (Spec (CommRingCat.of k))}
    [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf R))]
    (hR : R = (P.toOver ⨯ Q.toOver))
    {F : SheafOfModules.{u} (differentialOperatorSheaf P.toOver) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Q.toOver) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf R)}
    (hF : HEq F (externalProduct P.toOver Q.toOver))
    [∀ X, (F.obj X).Additive] [∀ X, (F.obj X).Linear k]
    [∀ X, PreservesFiniteLimits (F.obj X)] [∀ X, PreservesFiniteColimits (F.obj X)]
    [∀ Y, (F.flip.obj Y).Additive] [∀ Y, (F.flip.obj Y).Linear k]
    [∀ Y, PreservesFiniteLimits (F.flip.obj Y)] [∀ Y, PreservesFiniteColimits (F.flip.obj Y)]
    (p : P ⟶ point k) (q : Q ⟶ point k) {A : P.Modules} {B : Q.Modules}
    (hA : quasicoherentModules P A) (hB : quasicoherentModules Q B) (n : ℕ) :
    Function.Bijective (ExtExternal.product (k := k) F A
      (((smoothPullbackSystem k).pull q).obj (SmoothSpace.pointModule k)) B
      (((smoothPullbackSystem k).pull p).obj (SmoothSpace.pointModule k)) n) := by
  subst hR
  obtain rfl := eq_of_heq hF
  have := hA.1
  have := hA.2.1
  have := hB.1
  have := hB.2.1
  exact bijective_product_pullPointModule p q hA.2.2 hB.2.2 n

section Generic

universe t v v' u' u''

variable (R : Type t) [Field R] {V : Type u'} [Category.{v'} V] {M : V → Type u''}
  [∀ P, Category.{v} (M P)] [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, Linear R (M P)]
  {Φ : PullbackSystem M} (E : ExternalSystem Φ)
  [∀ {P Q : V} (A : M P), Functor.Linear R ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear R ((E.ext P Q).flip.obj B)]

/-- The products of classes out of a point are bijective on the members of a class of modules. -/
def KunnethBijective {pt : V} (O : M pt) (good : ∀ P : V, ObjectProperty (M P)) : Prop :=
  ∀ {P Q : V} (p : P ⟶ pt) (q : Q ⟶ pt) {A : M P} {B : M Q}, good P A → good Q B → ∀ n,
    Function.Bijective (ExtExternal.product (k := R) (E.ext P Q) A
      ((Φ.pull q).obj O) B ((Φ.pull p).obj O) n)

variable {R E} in
/-- The Künneth inputs of the monoidal structure on windows, at a point with products whose unit
is `O`. -/
theorem KunnethBijective.pointInputs {N : AssociatorSystem E} (U : PointProducts N) {pt : V}
    {O : M pt} {good : ∀ P : V, ObjectProperty (M P)} (hpt : U.pt = pt) (hO : HEq U.O O)
    (h : KunnethBijective R E O good)
    (hb : ∀ {P : V} (p : P ⟶ pt) {A : M P}, good P A → ∃ d, ∀ n, d ≤ n →
      Subsingleton (Ext.{w} ((Φ.pull p).obj O) A n)) :
    (∀ {P Q : V} {A : M P} {B : M Q}, good P A → good Q B → ∀ n,
      Function.Bijective (ExtExternal.product (k := R) (E.ext P Q) A
        ((Φ.pull (U.terminal.from Q)).obj U.O) B ((Φ.pull (U.terminal.from P)).obj U.O) n)) ∧
    ∀ {P : V} {A : M P}, good P A → ∃ d, ∀ n, d ≤ n →
      Subsingleton (Ext.{w} ((Φ.pull (U.terminal.from P)).obj U.O) A n) := by
  subst hpt
  obtain rfl := eq_of_heq hO
  exact ⟨fun hA hB n => h _ _ hA hB n, fun hA => hb _ hA⟩

end Generic

variable [∀ P : SmoothSpace k, HasExt.{w} P.Modules]
  [∀ P : SmoothSpace k, EnoughInjectives P.Modules]
  [∀ {P Q : SmoothSpace k} (A : P.Modules),
    Functor.Linear k (((smoothExternalSystem k).ext P Q).obj A)]
  [∀ {P Q : SmoothSpace k} (B : Q.Modules),
    Functor.Linear k (((smoothExternalSystem k).ext P Q).flip.obj B)]

/-- **The Künneth formula out of the point** for quasi-coherent modules, in the system. -/
theorem kunnethBijective_smoothExternalSystem :
    KunnethBijective k (smoothExternalSystem k) (SmoothSpace.pointModule k) quasicoherentModules :=
  fun {P Q} p q {A B} hA hB n =>
  @bijective_product_of_heq_externalProduct k _ _ P Q _ _ _ _
    ((smoothExternalSystem k).tensor.obj P |>.obj Q).toOver
    (‹∀ P : SmoothSpace k, HasExt.{w} P.Modules› _) rfl
    ((smoothExternalSystem k).ext P Q) HEq.rfl _ _ _ _ _ _ _ _ p q A B hA hB n

end LanglandsSatake

end

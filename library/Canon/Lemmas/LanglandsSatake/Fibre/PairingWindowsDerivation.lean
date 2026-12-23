import Canon.Lemmas.LanglandsSatake.Fibre.PairClassesDerivation
import Canon.Lemmas.LanglandsSatake.Fibre.PairingWindows
import Canon.Lemmas.LanglandsSatake.Fibre.TransportDerivation

/-!
# Derivations of the monoidal structure of a convolution pairing

Let every window carry an even class of the functions that pulls back along the multiplication of
two windows to the sum of the classes of the factors.  If cup product with them is an endomorphism
`cup` of `F` on bottom classes and `cup` kills the unit, then `cup` is a derivation of the monoidal
structure of the pairing.

## Main results

* `LanglandsSatake.PairingWindows.isMonoidalDerivation`: the derivation.
-/

noncomputable section

universe t w v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory
open scoped TensorProduct

namespace LanglandsSatake

section Linear

variable {R : Type*} [CommRing R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
  [HasExt.{w} C] {A D : C}

variable (R D) in
/-- Composition of a family after a given one, as a linear map. -/
def gradedCompLinear (x : ∀ i, Ext.{w} A A i) :
    (∀ n, Ext.{w} A D n) →ₗ[R] ∀ n, Ext.{w} A D n where
  toFun y := gradedComp x y
  map_add' := gradedComp_add x
  map_smul' r y := gradedComp_smul r x y

end Linear

namespace PairingWindows

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)] {N : AssociatorSystem E}
  {U : PointProducts N} {C : Type u''} [Category.{v''} C] [MonoidalCategory C]
  (W : PairingWindows U C) {k : Type t} [CommRing k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]

/-- **The derivation.** The classes `c` of the windows pull back along the multiplications to the
sum of those that are, through `iota`, the products of the classes of the two factors with the
units. -/
theorem isMonoidalDerivation {F : C ⥤ ModuleCat.{t} k}
    (bottom : ∀ A b, F.obj A →ₗ[k] W.cl k A 0 b) (lift : ∀ A b c, F.obj A →ₗ[k] W.cl k A b c)
    (unit : F.obj (𝟙_ C))
    (hspec : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
      W.pair k A (𝟙_ C) 0 b c (bottom (A ⊗ 𝟙_ C) c ((F.map (ρ_ A).inv).hom x)) =
        W.box k A (𝟙_ C) 0 b c (lift A b c x) (bottom (𝟙_ C) b unit))
    (hcancel : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective fun x => W.box k A (𝟙_ C) 0 b c x (bottom (𝟙_ C) b unit))
    (hinj : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c))
    (μ : F.Monoidal) (hε : μ.toLaxMonoidal.ε.hom (1 : k) = unit)
    (hμ : ∀ A B : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ (x : F.obj A) (y : F.obj B),
      W.pair k A B 0 b c (bottom (A ⊗ B) c ((μ.toLaxMonoidal.μ A B).hom (x ⊗ₜ y))) =
        W.box k A B 0 b c (lift A b c x) (bottom B b y))
    (cup : F ⟶ F)
    (c : ∀ a b n, Ext.{w} ((Φ.pull (U.terminal.from (W.space a b))).obj U.O)
      ((Φ.pull (U.terminal.from (W.space a b))).obj U.O) n)
    (hc : ∀ a b, IsEven (c a b))
    (c₁ c₂ : ∀ a b c n, Ext.{w}
      ((Φ.pull (U.terminal.from ((E.tensor.obj (W.space b c)).obj (W.space a b)))).obj U.O)
      ((Φ.pull (U.terminal.from ((E.tensor.obj (W.space b c)).obj (W.space a b)))).obj U.O) n)
    (hmult : ∀ b c',
      gradedPre ((Φ.compMap (W.mult 0 b c') _ _ (U.terminal.hom_ext _ _)).app U.O)
          (gradedMap (Φ.pull (W.mult 0 b c')) (c 0 c')) =
        gradedPost (c₁ 0 b c' + c₂ 0 b c')
          ((Φ.compMap (W.mult 0 b c') _ _ (U.terminal.hom_ext _ _)).app U.O))
    (hfst : ∀ a b c', gradedPre (U.iota (W.space b c') (W.space a b))
        (E.extClasses (c b c') (gradedOf (𝟙 _))) =
      gradedPost (c₁ a b c') (U.iota (W.space b c') (W.space a b)))
    (hsnd : ∀ a b c', gradedPre (U.iota (W.space b c') (W.space a b))
        (E.extClasses (gradedOf (𝟙 _)) (c a b)) =
      gradedPost (c₂ a b c') (U.iota (W.space b c') (W.space a b)))
    (hbottom : ∀ A : C, ∃ n, ∀ b, n ≤ b → ∀ x,
      bottom A b ((cup.app A).hom x) = gradedComp (c 0 b) (bottom A b x))
    (hunit : (cup.app (𝟙_ C)).hom unit = 0) :
    letI := μ
    F.IsMonoidalDerivation cup :=
  isMonoidalDerivation_of_windows (W.box k) (W.pair k) bottom lift unit hspec hcancel hinj μ hε hμ
    cup (fun A a b => gradedCompLinear k (W.obj A a b) (c a b))
    (fun A B a b c' => gradedCompLinear k _ (c₁ a b c' + c₂ a b c')) hbottom
    (fun _ _ => ⟨0, fun b c' _ _ z =>
      Φ.actClasses_cup (U.terminal.hom_ext _ _) (hmult b c') (W.psi _ _ 0 b c') z⟩)
    (fun _ _ => ⟨0, fun b c' _ _ x y =>
      E.pointBox_cup_add (U.iota _ _) x y (hc 0 b) (hfst 0 b c') (hsnd 0 b c')⟩)
    hunit

end PairingWindows

end LanglandsSatake

end

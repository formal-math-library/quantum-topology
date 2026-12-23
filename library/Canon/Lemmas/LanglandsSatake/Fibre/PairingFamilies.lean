/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.MonoidalInputs

/-!
# Windows from families with named types

The fields of pairings on windows get names as types of families over arbitrary spaces, and the
inputs of the monoidal structure on cohomology are restated for such families. At concrete
families the statements are then compared head by head, without unfolding the record of windows.

## Main definitions

* `LanglandsSatake.PairingWindows.MultFamily`, `LanglandsSatake.PairingWindows.PsiFamily` and the
  laws `IsAssociativeMult`, `IsEvenFamily`, `IsNaturalFamily`, `IsAssociativeFamily`
* `LanglandsSatake.PairingWindows.ofFamilies`
* `LanglandsSatake.PairingWindows.FamilyBottom`

## Main results

* `LanglandsSatake.PairingWindows.exists_monoidal_cohomology_of_families`
-/

noncomputable section

universe w v v' v'' u u₁ u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
open CategoryTheory.FibreFunctor
open scoped TensorProduct

namespace LanglandsSatake

namespace PairingWindows

section Families

variable {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} (E : ExternalSystem Φ)

/-- Multiplications of consecutive windows. -/
def MultFamily (space : ℕ → ℕ → V) :=
  ∀ a b c : ℕ, (E.tensor.obj (space b c)).obj (space a b) ⟶ space a c

variable {E} [∀ P, HasExt.{w} (M P)]

/-- Associativity of a family of multiplications. -/
def IsAssociativeMult (N : AssociatorSystem E) {space : ℕ → ℕ → V}
    (mult : MultFamily E space) : Prop :=
  ∀ a b c e : ℕ, N.assocV (space c e) (space b c) (space a b) ≫
      E.tmap (𝟙 _) (mult a b c) ≫ mult a c e =
    E.tmap (mult b c e) (𝟙 _) ≫ mult a b e

variable {C : Type u''} [Category.{v''} C] [MonoidalCategory C] {space : ℕ → ℕ → V}

/-- Families of classes of a pairing on the windows. -/
def PsiFamily (mult : MultFamily E space) (obj : C → ∀ a b, M (space a b)) :=
  ∀ (A B : C) (a b c n : ℕ), Ext.{w} ((Φ.pull (mult a b c)).obj (obj (A ⊗ B) a c))
    (((E.ext _ _).obj (obj A b c)).obj (obj B a b)) n

variable {mult : MultFamily E space} {obj : C → ∀ a b, M (space a b)}

/-- The classes are even. -/
def IsEvenFamily (psi : PsiFamily mult obj) : Prop :=
  ∀ (A B : C) (a b c : ℕ), IsEven (psi A B a b c)

/-- The classes are natural from some gap on. -/
def IsNaturalFamily (hom : ∀ {A B : C}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b)
    (psi : PsiFamily mult obj) : Prop :=
  ∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
    ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
      gradedPre ((Φ.pull (mult a b c)).map (hom (f ⊗ₘ g) a c)) (psi A' B' a b c) =
        gradedPost (psi A B a b c) (E.emap (hom f b c) (hom g a b))

variable {N : AssociatorSystem E} [∀ P, EnoughInjectives (M P)]

/-- The classes are associative from some gap on. -/
def IsAssociativeFamily (hom : ∀ {A B : C}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b)
    (h : IsAssociativeMult N mult) (psi : PsiFamily mult obj) : Prop :=
  ∀ A B D : C, ∃ n, ∀ a b c e, a + n ≤ b → b + n ≤ c → c + n ≤ e →
    gradedComp (gradedPre
        ((Φ.compMap (E.tmap (mult b c e) (𝟙 (space a b))) (mult a b e) _ rfl).app _)
        (gradedMap (Φ.pull (E.tmap (mult b c e) (𝟙 (space a b)))) (psi (A ⊗ B) D a b e)))
      (gradedPre (E.theta (mult b c e) (𝟙 (space a b)) (obj (A ⊗ B) b e) (obj D a b))
        (E.extClasses (psi A B b c e) (gradedOf ((Φ.idMap _).app (obj D a b))))) =
    gradedPre ((Φ.pull (E.tmap (mult b c e) (𝟙 (space a b)) ≫ mult a b e)).map
          (hom (α_ A B D).hom a e) ≫
        (Φ.compMap (N.assocV _ _ _) (E.tmap (𝟙 (space c e)) (mult a b c) ≫ mult a c e) _
          (h a b c e)).app _)
      (gradedPost (gradedMap (Φ.pull (N.assocV _ _ _))
        (gradedComp (gradedPre
            ((Φ.compMap (E.tmap (𝟙 (space c e)) (mult a b c)) (mult a c e) _ rfl).app _)
            (gradedMap (Φ.pull (E.tmap (𝟙 (space c e)) (mult a b c)))
              (psi A (B ⊗ D) a c e)))
          (gradedPre (E.theta (𝟙 (space c e)) (mult a b c) (obj A c e) (obj (B ⊗ D) a c))
            (E.extClasses (gradedOf ((Φ.idMap _).app (obj A c e))) (psi B D a b c)))))
        (N.assocM _ _ _))

/-- Windows from families with their types named. -/
def ofFamilies (U : PointProducts N) (mult : MultFamily E space)
    (hom : ∀ {A B : C}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b)
    (h : IsAssociativeMult N mult) (psi : PsiFamily mult obj) (he : IsEvenFamily psi)
    (hn : IsNaturalFamily hom psi) (ha : IsAssociativeFamily hom h psi) : PairingWindows U C where
  space := space
  mult := mult
  mult_assoc := h
  obj := obj
  hom := hom
  psi := psi
  psi_even := he
  psi_natural := hn
  psi_assoc := ha

end Families

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

variable [MonoidalCategory (ρ.SatakeCategory P)]
  (hdelta : IsDeltaAtBasePoint ρ P (𝟙_ (ρ.SatakeCategory P)))
variable {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ Q, HasExt.{w} (M Q)] [∀ Q, EnoughInjectives (M Q)] [∀ Q, Linear k (M Q)]
  [∀ {Q R : V} (f : Q ⟶ R), Functor.Linear k (Φ.pull f)]
  [∀ {Q R : V} (A : M Q), Functor.Linear k ((E.ext Q R).obj A)]
  [∀ {Q R : V} (B : M R), Functor.Linear k ((E.ext Q R).flip.obj B)]
  {N : AssociatorSystem E} {U : PointProducts N}
  [∀ Q R, IsIso (U.iota Q R)] [∀ {Q R S : V} (g : Q ⟶ R) (f : R ⟶ S) (h : Q ⟶ S) (e : g ≫ f = h)
      (K : M S), IsIso ((Φ.compMap g f h e).app K)]
  {space : ℕ → ℕ → V} {mult : MultFamily E space} {obj : ρ.SatakeCategory P → ∀ a b, M (space a b)}
  {hom : ∀ {A B : ρ.SatakeCategory P}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b}
  [∀ (A B D : ρ.SatakeCategory P) a b c e,
    IsIso (N.assocM (obj A c e) (obj B b c) (obj D a b))]
  [∀ a b c e, IsIso (N.assocV (space c e) (space b c) (space a b))]
  (h : IsAssociativeMult N mult) {psi : PsiFamily mult obj} (he : IsEvenFamily psi)
  (hn : IsNaturalFamily hom psi) (ha : IsAssociativeFamily hom h psi)

variable (U obj) in
/-- Cohomology as classes on the bottom spaces of families. -/
abbrev FamilyBottom := ∀ A b, (ρ.cohomology P γ).obj A →ₗ[k] ∀ n,
  Ext.{w} ((Φ.pull (U.terminal.from (space 0 b))).obj U.O) (obj A 0 b) n

variable (bottom : FamilyBottom P ρ γ U obj) (unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)))

/-- `HasPairTransports` at the windows of families. -/
def HasFamilyTransports : Prop :=
  (ofFamilies U mult hom h psi he hn ha).HasPairTransports P ρ γ bottom

/-- `IsLeftNormalised` at the windows of families. -/
def IsLeftNormalisedFamily : Prop :=
  (ofFamilies U mult hom h psi he hn ha).IsLeftNormalised P ρ γ bottom unit

/-- `AddsDegrees` at the windows of families. -/
def FamilyAddsDegrees : Prop :=
  (ofFamilies U mult hom h psi he hn ha).AddsDegrees P ρ γ bottom unit

/-- `RestrictsWeights` at the windows of families. -/
def FamilyRestrictsWeights : Prop :=
  (ofFamilies U mult hom h psi he hn ha).RestrictsWeights P ρ γ bottom unit

/-- `LiftsExchange` at the windows of families. -/
def FamilyLiftsExchange : Prop :=
  (ofFamilies U mult hom h psi he hn ha).LiftsExchange P ρ γ bottom unit

variable
  -- the class of modules
  (good : ∀ Q : V, ObjectProperty (M Q))
  (hext : ∀ {Q R : V} {A : M Q} {B : M R}, good Q A → good R B →
    good ((E.tensor.obj Q).obj R) (((E.ext Q R).obj A).obj B))
  (hKb : ∀ {Q R : V} {A : M Q} {B : M R}, good Q A → good R B → ∀ n,
    Function.Bijective (ExtExternal.product (k := k) (E.ext Q R) A
      ((Φ.pull (U.terminal.from R)).obj U.O) B ((Φ.pull (U.terminal.from Q)).obj U.O) n))
  (hbound : ∀ {Q : V} {A : M Q}, good Q A → ∃ d, ∀ n, d ≤ n →
    Subsingleton (Ext.{w} ((Φ.pull (U.terminal.from Q)).obj U.O) A n))
  (hobj : ∀ A : ρ.SatakeCategory P, ∃ n, ∀ a b, a + n ≤ b → good (space a b) (obj A a b))
  (bottom_natural : ∀ {A B : ρ.SatakeCategory P} (f : A ⟶ B), ∃ n, ∀ b, n ≤ b → ∀ x,
    gradedPostLinear k _ (hom f 0 b) (bottom A b x) = bottom B b (((ρ.cohomology P γ).map f).hom x))
  (bottom_bijective : ∀ A, ∃ n, ∀ b, n ≤ b → Function.Bijective (bottom A b))
  (unit_bijective : Function.Bijective fun r : k => r • unit)
  (transport : HasFamilyTransports P ρ γ h he hn ha bottom)
  (left_normalised : IsLeftNormalisedFamily P ρ γ h he hn ha bottom unit)
  (hdegree : FamilyAddsDegrees P ρ γ h he hn ha bottom unit)
  -- the classes of the determinant lines
  (c : Fin ρ.count → ∀ a b n, Ext.{w} ((Φ.pull (U.terminal.from (space a b))).obj U.O)
    ((Φ.pull (U.terminal.from (space a b))).obj U.O) n)
  (hc : ∀ i a b, IsEven (c i a b))
  (c₁ c₂ : Fin ρ.count → ∀ a b c' n, Ext.{w}
    ((Φ.pull (U.terminal.from ((E.tensor.obj (space b c')).obj (space a b)))).obj U.O)
    ((Φ.pull (U.terminal.from ((E.tensor.obj (space b c')).obj (space a b)))).obj U.O) n)
  (hmult : ∀ i b c',
    gradedPre ((Φ.compMap (mult 0 b c') _ _ (U.terminal.hom_ext _ _)).app U.O)
        (gradedMap (Φ.pull (mult 0 b c')) (c i 0 c')) =
      gradedPost (c₁ i 0 b c' + c₂ i 0 b c')
        ((Φ.compMap (mult 0 b c') _ _ (U.terminal.hom_ext _ _)).app U.O))
  (hfst : ∀ i a b c', gradedPre (U.iota (space b c') (space a b))
      (E.extClasses (c i b c') (gradedOf (𝟙 _))) =
    gradedPost (c₁ i a b c') (U.iota (space b c') (space a b)))
  (hsnd : ∀ i a b c', gradedPre (U.iota (space b c') (space a b))
      (E.extClasses (gradedOf (𝟙 _)) (c i a b)) =
    gradedPost (c₂ i a b c') (U.iota (space b c') (space a b)))
  (hcup : ∀ i A, ∃ n, ∀ b, n ≤ b → ∀ x, bottom A b
    (((ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ)).app A).hom x) =
      gradedComp (c i 0 b) (bottom A b x))
  (hres : FamilyRestrictsWeights P ρ γ h he hn ha bottom unit)
  (hexchange : FamilyLiftsExchange P ρ γ h he hn ha bottom unit)

include hG hγ hdelta hext hKb hbound hobj bottom_natural bottom_bijective unit_bijective transport
  left_normalised hdegree hc hmult hfst hsnd hcup hres hexchange in
/-- **The monoidal structure on cohomology of convolution**, from families. -/
theorem exists_monoidal_cohomology_of_families :
    ∃ μ : (ρ.cohomology P γ).Monoidal,
      (ρ.cohomologyGrading P γ).IsMonoidal ∧
      (∀ wt : (ρ.cohomology P γ).Grading (X →+ ℤ),
        (∀ A l, wt.part A l = ρ.closureWeightPart P γ A l) → wt.IsMonoidal) ∧
      (∀ i, (ρ.cohomology P γ).IsMonoidalDerivation
        (ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ))) ∧
      ∀ A B : ρ.SatakeCategory P, ∃ s : A ⊗ B ⟶ B ⊗ A,
        Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map s =
          (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
            Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A :=
  haveI : ∀ (A B D : ρ.SatakeCategory P) a b c e,
      IsIso (N.assocM ((ofFamilies U mult hom h psi he hn ha).obj A c e)
        ((ofFamilies U mult hom h psi he hn ha).obj B b c)
        ((ofFamilies U mult hom h psi he hn ha).obj D a b)) := fun A B D a b c e =>
    inferInstanceAs (IsIso (N.assocM (obj A c e) (obj B b c) (obj D a b)))
  haveI : ∀ a b c e, IsIso (N.assocV ((ofFamilies U mult hom h psi he hn ha).space c e)
      ((ofFamilies U mult hom h psi he hn ha).space b c)
      ((ofFamilies U mult hom h psi he hn ha).space a b)) := fun a b c e =>
    inferInstanceAs (IsIso (N.assocV (space c e) (space b c) (space a b)))
  (ofFamilies U mult hom h psi he hn ha).exists_monoidal_cohomology_of_inputs hG P ρ γ hγ hdelta
    bottom unit good hext hKb hbound hobj bottom_natural bottom_bijective unit_bijective transport
    left_normalised hdegree c hc c₁ c₂ hmult hfst hsnd hcup hres hexchange

end PairingWindows

end LanglandsSatake

end

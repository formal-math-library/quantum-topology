/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.WindowSliceData

/-!
# Transports of pairs from slices on the windows of families

If from some gap on every pair of objects and each object with the unit have families of products
over one choice of slices of the family of the first object, then the windows have transports of
pairs.

## Main results

* `LanglandsSatake.PairingWindows.hasFamilyTransports_of_slices`
-/

noncomputable section

universe w v v' v'' u u₁ u' u'' t

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
open scoped TensorProduct

namespace LanglandsSatake.PairingWindows

section Generic

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {N : AssociatorSystem E} (U : PointProducts N) {C : Type u''} [Category.{v''} C]
  [MonoidalCategory C] {k : Type t} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]
  (F : C ⥤ ModuleCat.{t} k) {space : ℕ → ℕ → V} (obj : C → ∀ a b, M (space a b))
  {mult : MultFamily E space} (psi : PsiFamily mult obj)
  (bottom : ∀ A b, F.obj A →ₗ[k] ∀ n,
    Ext.{w} ((Φ.pull (U.terminal.from (space 0 b))).obj U.O) (obj A 0 b) n)

/-- One window carries the slices of the family of `A` with those of both products. -/
def HasWindowSlices (A B : C) (b c : ℕ) : Prop :=
  ∃ D : ObjectSlices (k := k) U F obj A b c,
    (∃ (L : PairFamilySlices mult D B) (Good : _) (GoodCls : _),
      IsPairFamily psi bottom L Good GoodCls) ∧
    ∃ (L : PairFamilySlices mult D (𝟙_ C)) (Good : _) (GoodCls : _),
      IsPairFamily psi bottom L Good GoodCls

variable {U F obj psi bottom} {hom : ∀ {A B : C}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b}
  (h : IsAssociativeMult N mult) (he : IsEvenFamily psi) (hn : IsNaturalFamily hom psi)
  (ha : IsAssociativeFamily hom h psi)

/-- Transports of pairs from slices, for any functor to vector spaces. -/
theorem exists_transports_of_slices (hiota : ∀ P Q, IsIso (U.iota P Q))
    (hcomp : ∀ {P Q R : V} (g : P ⟶ Q) (f : Q ⟶ R) (g' : P ⟶ R) (e : g ≫ f = g') (K : M R),
      IsIso ((Φ.compMap g f g' e).app K))
    (bottom_bijective : ∀ A, ∃ n, ∀ b, n ≤ b → Function.Bijective (bottom A b))
    (hdata : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → HasWindowSlices U F obj psi bottom A B b c) :
    ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      ∃ T : FactorTransport.{t, w} k (F.obj A) ((ofFamilies U mult hom h psi he hn ha).cl k A b c),
        Nonempty (PairTransport T
          ((ofFamilies U mult hom h psi he hn ha).bottomBox k bottom A B b c)
          ((ofFamilies U mult hom h psi he hn ha).pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c)) ∧
        Nonempty (PairTransport T
          ((ofFamilies U mult hom h psi he hn ha).bottomBox k bottom A (𝟙_ C) b c)
          ((ofFamilies U mult hom h psi he hn ha).pair k A (𝟙_ C) 0 b c ∘ₗ
            bottom (A ⊗ 𝟙_ C) c)) := by
  intro A B
  obtain ⟨n, hdata⟩ := hdata A B
  obtain ⟨n₁, h₁⟩ := bottom_bijective B
  obtain ⟨n₂, h₂⟩ := bottom_bijective (A ⊗ B)
  obtain ⟨n₃, h₃⟩ := bottom_bijective (𝟙_ C)
  obtain ⟨n₄, h₄⟩ := bottom_bijective (A ⊗ 𝟙_ C)
  refine ⟨n + (n₁ + n₂ + n₃ + n₄), fun b c hb hc => ?_⟩
  obtain ⟨D, ⟨L, _, _, hL⟩, ⟨L', _, _, hL'⟩⟩ := hdata b c (by omega) (by omega)
  obtain ⟨-, -, -, -, -, -, S, -, -⟩ := hL.exists_pairTransport h he hn ha hiota hcomp
    (h₁ b (by omega)) (h₂ c (by omega))
  obtain ⟨-, -, -, -, -, -, S', -, -⟩ := hL'.exists_pairTransport h he hn ha hiota hcomp
    (h₃ b (by omega)) (h₄ c (by omega))
  exact ⟨_, ⟨S⟩, ⟨S'⟩⟩

end Generic

section Cohomology

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))

variable [MonoidalCategory (ρ.SatakeCategory P)]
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
  (h : IsAssociativeMult N mult) {psi : PsiFamily mult obj} (he : IsEvenFamily psi)
  (hn : IsNaturalFamily hom psi) (ha : IsAssociativeFamily hom h psi)
  (bottom : FamilyBottom P ρ γ U obj)

/-- **Transports of pairs from slices.** -/
theorem hasFamilyTransports_of_slices
    (bottom_bijective : ∀ A, ∃ n, ∀ b, n ≤ b → Function.Bijective (bottom A b))
    (hdata : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      HasWindowSlices U (ρ.cohomology P γ) obj psi bottom A B b c) :
    HasFamilyTransports P ρ γ h he hn ha bottom :=
  exists_transports_of_slices h he hn ha (fun _ _ => inferInstance)
    (fun _ _ _ _ _ => inferInstance) bottom_bijective hdata

end Cohomology

end LanglandsSatake.PairingWindows

end

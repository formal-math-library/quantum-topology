/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.WindowSliceData
import Canon.Lemmas.LanglandsSatake.Fibre.WindowsRestrictWeights

/-!
# Weights restrict in products from the families of pairs

For windows of families let, at some late levels, slices of the family of the first object serve
the family of the pair and that of the pair with the unit. If the classes of these families that
read injectively at the second point as a product of two classes are at the first one those of a class of the
sum of their degrees and, in that degree, of their weights, then products of weights restrict to
zero on the other closures.

## Main results

* `LanglandsSatake.PairingWindows.familyRestrictsWeights_of_pairFamilies`
-/

noncomputable section

universe w v v' u u₁ u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
open CategoryTheory.FibreFunctor
open scoped TensorProduct

namespace LanglandsSatake.PairingWindows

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
variable {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ Q, HasExt.{w} (M Q)] [∀ Q, EnoughInjectives (M Q)] [∀ Q, Linear k (M Q)]
  [∀ {Q R : V} (f : Q ⟶ R), Functor.Linear k (Φ.pull f)]
  [∀ {Q R : V} (A : M Q), Functor.Linear k ((E.ext Q R).obj A)]
  [∀ {Q R : V} (B : M R), Functor.Linear k ((E.ext Q R).flip.obj B)]
  {N : AssociatorSystem E} {U : PointProducts N} {space : ℕ → ℕ → V} {mult : MultFamily E space}
  {obj : ρ.SatakeCategory P → ∀ a b, M (space a b)}
  {hom : ∀ {A B : ρ.SatakeCategory P}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b}
  (h : IsAssociativeMult N mult) {psi : PsiFamily mult obj} (he : IsEvenFamily psi)
  (hn : IsNaturalFamily hom psi) (ha : IsAssociativeFamily hom h psi)
  (bottom : FamilyBottom P ρ γ U obj) (unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)))

include hG hγ in
set_option maxHeartbeats 400000 in
-- the classes on the windows of families are compared with those of the windows they form
/-- **Products of weights restrict to zero on the other closures**, from the families of the pairs
at some late levels. -/
theorem familyRestrictsWeights_of_pairFamilies (hunit : Function.Bijective fun r : k => r • unit)
    (hunit₀ : unit ∈ (ρ.cohomologyGrading P γ).part (𝟙_ _) 0)
    (hcancel : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective fun x => (ofFamilies U mult hom h psi he hn ha).box k A (𝟙_ _) 0 b c x
        (bottom (𝟙_ _) b unit))
    (hiota : ∀ Q R, IsIso (U.iota Q R))
    (hcomp : ∀ {Q R S : V} (g : Q ⟶ R) (f : R ⟶ S) (g' : Q ⟶ S) (e : g ≫ f = g') (K : M S),
      IsIso ((Φ.compMap g f g' e).app K))
    (hbottom : ∀ A, ∃ n, ∀ b, n ≤ b → Function.Bijective (bottom A b))
    (hdata : ∀ A B : ρ.SatakeCategory P,
      (∃ r, ∀ e, (ρ.cohomologyGrading P γ).part A e ≠ ⊥ → Even (e - r)) →
      (∃ r, ∀ e, (ρ.cohomologyGrading P γ).part B e ≠ ⊥ → Even (e - r)) →
      ∀ n, ∃ b c, n ≤ b ∧ b + n ≤ c ∧
      ∃ Ds : ObjectSlices (k := k) U (ρ.cohomology P γ) obj A b c,
        ∀ D, (D = B ∨ D = 𝟙_ (ρ.SatakeCategory P)) →
        ∃ (L : PairFamilySlices mult Ds D)
          (Good : ((∀ n, Ext.{w} L.unit₁ L.module₁ n) →
            (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj D) → Prop)
          (GoodCls : Ext.{w} L.family (L.push.obj (obj (A ⊗ D) 0 c)) 1 → Prop),
          IsPairFamily psi bottom L Good GoodCls ∧
          ∀ φ cls, Good φ → GoodCls cls →
            ∀ e : (ρ.cohomology P γ).obj (A ⊗ D) ≃ₗ[k] ∀ n, Ext.{w} L.unit L.family n,
            (∀ x, fibreRestrict k L.push L.gysin_bijective cls (e x) = bottom (A ⊗ D) c x) →
            (Function.Injective fun v => φ (L.fibre₁.restrict (e v))) →
            (∀ (i j : ℤ), ∀ x ∈ (ρ.cohomologyGrading P γ).part A i,
              ∀ y ∈ (ρ.cohomologyGrading P γ).part D j,
              ∀ v, φ (L.fibre₁.restrict (e v)) = x ⊗ₜ y →
              v ∈ (ρ.cohomologyGrading P γ).part (A ⊗ D) (i + j)) ∧
            ∀ (i j : X →+ ℤ), ∀ x ∈ ρ.closureWeightPart P γ A i,
              ∀ y ∈ ρ.closureWeightPart P γ D j,
              ∀ v, φ (L.fibre₁.restrict (e v)) = x ⊗ₜ y →
              v ∈ (ρ.cohomologyGrading P γ).part (A ⊗ D) ((i + j) P.twoRho) →
              v ∈ ρ.closureWeightPart P γ (A ⊗ D) (i + j)) :
    FamilyRestrictsWeights P ρ γ h he hn ha bottom unit := by
  refine restrictsWeights_of_readings hG P ρ γ hγ (ofFamilies U mult hom h psi he hn ha) bottom
    unit hunit hunit₀ hcancel ?_
  intro lift _ A B hA hB n
  refine Exists.elim (hbottom B) fun n₁ h₁ => Exists.elim (hbottom (𝟙_ _)) fun n₂ h₂ =>
    Exists.elim (hbottom (A ⊗ B)) fun n₃ h₃ => Exists.elim (hbottom (A ⊗ 𝟙_ _)) fun n₄ h₄ =>
    Exists.elim (hdata A B hA hB (n + n₁ + n₂ + n₃ + n₄)) ?_
  rintro b ⟨c, hb, hc, Ds, hD⟩
  refine ⟨b, c, by omega, by omega,
    factorTransport k Ds.fibre₀ Ds.fibre₁ Ds.surjective₁ Ds.source, fun D hDB => ?_⟩
  have hbij : Function.Bijective (bottom D b) ∧ Function.Bijective (bottom (A ⊗ D) c) := by
    rcases hDB with rfl | rfl
    exacts [⟨h₁ b (by omega), h₃ c (by omega)⟩, ⟨h₂ b (by omega), h₄ c (by omega)⟩]
  refine Exists.elim (hD D hDB) ?_
  rintro L ⟨Good, GoodCls, hL, hclauses⟩
  refine Exists.elim (hL.exists_pairTransport h he hn ha hiota hcomp hbij.1 hbij.2) ?_
  rintro φ ⟨hφ, cls, hcls, e, hbe, S, hres, hgen⟩
  have hinj : Function.Injective fun v => φ (L.fibre₁.restrict (e v)) := fun v v' h =>
    S.family_injective (S.res₁_injective ((hgen v).trans
      ((congrArg (fun t => S.box₁ (Ds.source.rTensor _ t)) h).trans (hgen v').symm)))
  exact ⟨S, fun v => φ (L.fibre₁.restrict (e v)), hres, hgen,
    (hclauses φ cls hφ hcls e hbe hinj).1, (hclauses φ cls hφ hcls e hbe hinj).2⟩

end LanglandsSatake.PairingWindows

end

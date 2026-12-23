/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.MonoidalOfKunneth

/-!
# The inputs of the monoidal structure on cohomology

For windows given abstractly the inputs that depend on the geometry get names: bottom classes, the
transports of pairs, and, for every choice of lifts, the normalisation of the unit, the degrees,
the weights and the exchange. At the windows of graphs they are then stated and compared without
unfolding the modules of classes.

## Main definitions

* `LanglandsSatake.PairingWindows.Bottom`
* `LanglandsSatake.PairingWindows.HasPairTransports`,
  `LanglandsSatake.PairingWindows.IsLeftNormalised`, `LanglandsSatake.PairingWindows.AddsDegrees`,
  `LanglandsSatake.PairingWindows.RestrictsWeights`, `LanglandsSatake.PairingWindows.LiftsExchange`

## Main results

* `LanglandsSatake.PairingWindows.exists_monoidal_cohomology_of_inputs`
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
  (W : PairingWindows U (ρ.SatakeCategory P))
  [∀ (A B D : ρ.SatakeCategory P) a b c e,
    IsIso (N.assocM (W.obj A c e) (W.obj B b c) (W.obj D a b))]
  [∀ a b c e, IsIso (N.assocV (W.space c e) (W.space b c) (W.space a b))]

/-- Bottom classes: cohomology as classes on the windows from level `0`. -/
abbrev Bottom := ∀ A b, (ρ.cohomology P γ).obj A →ₗ[k] W.cl k A 0 b

variable (bottom : W.Bottom P ρ γ) (unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)))

/-- Eventually every pair, and each object with the unit, is read by one transport. -/
def HasPairTransports : Prop :=
  ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      ∃ T : FactorTransport.{u, w} k ((ρ.cohomology P γ).obj A) (W.cl k A b c),
        Nonempty (PairTransport T (W.bottomBox k bottom A B b c)
          (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c)) ∧
        Nonempty (PairTransport T (W.bottomBox k bottom A (𝟙_ _) b c)
          (W.pair k A (𝟙_ _) 0 b c ∘ₗ bottom (A ⊗ 𝟙_ _) c))

/-- The product with the unit on the left is the projection, for every choice of lifts. -/
def IsLeftNormalised : Prop :=
  ∀ lift : ∀ A b c, (ρ.cohomology P γ).obj A →ₗ[k] W.cl k A b c,
      (∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
        W.pair k A (𝟙_ _) 0 b c (bottom (A ⊗ 𝟙_ _) c (((ρ.cohomology P γ).map (ρ_ A).inv).hom x)) =
          W.box k A (𝟙_ _) 0 b c (lift A b c x) (bottom (𝟙_ _) b unit)) →
      ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
        W.pair k (𝟙_ _) A 0 b c (bottom (𝟙_ _ ⊗ A) c (((ρ.cohomology P γ).map (λ_ A).inv).hom x)) =
          W.box k (𝟙_ _) A 0 b c (lift (𝟙_ _) b c unit) (bottom A b x)

/-- Every monoidal structure with the formula of the pairings adds degrees. -/
def AddsDegrees : Prop :=
  ∀ lift : ∀ A b c, (ρ.cohomology P γ).obj A →ₗ[k] W.cl k A b c,
      (∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
        W.pair k A (𝟙_ _) 0 b c (bottom (A ⊗ 𝟙_ _) c (((ρ.cohomology P γ).map (ρ_ A).inv).hom x)) =
          W.box k A (𝟙_ _) 0 b c (lift A b c x) (bottom (𝟙_ _) b unit)) →
      (∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
        Function.Injective fun x => W.box k A (𝟙_ _) 0 b c x (bottom (𝟙_ _) b unit)) →
      (∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
        Function.Injective (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c)) →
      ∀ μ : (ρ.cohomology P γ).Monoidal, μ.toLaxMonoidal.ε.hom (1 : k) = unit →
        (∀ A B, ∃ n, ∀ b c', n ≤ b → b + n ≤ c' → ∀ x y,
          W.pair k A B 0 b c' (bottom (A ⊗ B) c' ((μ.toLaxMonoidal.μ A B).hom (x ⊗ₜ y))) =
            W.box k A B 0 b c' (lift A b c' x) (bottom B b y)) →
        letI := μ
        (ρ.cohomologyGrading P γ).IsMonoidal

/-- Products of weight classes restrict to zero on the other closures, up to a twist. -/
def RestrictsWeights : Prop :=
  ∀ lift : ∀ A b c, (ρ.cohomology P γ).obj A →ₗ[k] W.cl k A b c,
      (∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
        W.pair k A (𝟙_ _) 0 b c (bottom (A ⊗ 𝟙_ _) c (((ρ.cohomology P γ).map (ρ_ A).inv).hom x)) =
          W.box k A (𝟙_ _) 0 b c (lift A b c x) (bottom (𝟙_ _) b unit)) →
      ∀ μ : (ρ.cohomology P γ).Monoidal, μ.toLaxMonoidal.ε.hom (1 : k) = unit →
        (∀ A B, ∃ n, ∀ b c', n ≤ b → b + n ≤ c' → ∀ x y,
          W.pair k A B 0 b c' (bottom (A ⊗ B) c' ((μ.toLaxMonoidal.μ A B).hom (x ⊗ₜ y))) =
            W.box k A B 0 b c' (lift A b c' x) (bottom B b y)) →
        ∀ A B : ρ.SatakeCategory P,
          (∃ r, ∀ e, (ρ.cohomologyGrading P γ).part A e ≠ ⊥ → Even (e - r)) →
          (∃ r, ∀ e, (ρ.cohomologyGrading P γ).part B e ≠ ⊥ → Even (e - r)) →
          ∃ θ : (ρ.cohomology P γ).obj A ≃ₗ[k] (ρ.cohomology P γ).obj A,
            (∀ e, ∀ x ∈ (ρ.cohomologyGrading P γ).part A e,
              θ x ∈ (ρ.cohomologyGrading P γ).part A e) ∧
            ∀ D, (D = B ∨ D = 𝟙_ (ρ.SatakeCategory P)) → ∀ (i j : X →+ ℤ),
            ∀ x ∈ ρ.closureWeightPart P γ A i, ∀ y ∈ ρ.closureWeightPart P γ D j,
              ∃ n₀, ∀ L, n₀ ≤ L →
                ∀ (hL : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj (A ⊗ D)) ≤ L)
                  (v : (pointPushforward (ρ.latticeAmbient L k) ((i + j) P.twoRho)).obj
                    (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj (A ⊗ D)) L)),
                  cohomologyLevel γ (A ⊗ D) hL (DirectSum.lof k ℤ (fun e =>
                    ((pointPushforward (ρ.latticeAmbient L k) e).obj
                      (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj (A ⊗ D)) L) : Type u))
                      ((i + j) P.twoRho) v) =
                    (μ.toLaxMonoidal.μ A D).hom (θ x ⊗ₜ[k] y) →
                  ∀ m : X →+ ℤ, m ≠ i + j → m P.twoRho = (i + j) P.twoRho →
                    ((deRhamRestriction (ρ.latticeAmbient L k)
                      (ρ.isClosed_semiInfiniteClosure P L m) ((i + j) P.twoRho)).app
                        (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj (A ⊗ D)) L)).hom v = 0

/-- The exchange of two factors lifts, up to twists. -/
def LiftsExchange : Prop :=
  ∀ lift : ∀ A b c, (ρ.cohomology P γ).obj A →ₗ[k] W.cl k A b c,
      (∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
        W.pair k A (𝟙_ _) 0 b c (bottom (A ⊗ 𝟙_ _) c (((ρ.cohomology P γ).map (ρ_ A).inv).hom x)) =
          W.box k A (𝟙_ _) 0 b c (lift A b c x) (bottom (𝟙_ _) b unit)) →
      ∀ μ : (ρ.cohomology P γ).Monoidal, μ.toLaxMonoidal.ε.hom (1 : k) = unit →
        (∀ A B, ∃ n, ∀ b c', n ≤ b → b + n ≤ c' → ∀ x y,
          W.pair k A B 0 b c' (bottom (A ⊗ B) c' ((μ.toLaxMonoidal.μ A B).hom (x ⊗ₜ y))) =
            W.box k A B 0 b c' (lift A b c' x) (bottom B b y)) →
        letI := μ
        ∀ A B : ρ.SatakeCategory P, ∃ θA θB θ₁ θ₁',
          (∃ s : A ⊗ 𝟙_ _ ⟶ 𝟙_ _ ⊗ A, ∀ x y, ((ρ.cohomology P γ).map s).hom
            (tensorImage (ρ.cohomology P γ) A (𝟙_ _) ((θA : _ ≃ₗ[k] _) x) y) =
              tensorImage (ρ.cohomology P γ) (𝟙_ _) A ((θ₁ : _ ≃ₗ[k] _) y) x) ∧
          (∃ s : B ⊗ 𝟙_ _ ⟶ 𝟙_ _ ⊗ B, ∀ x y, ((ρ.cohomology P γ).map s).hom
            (tensorImage (ρ.cohomology P γ) B (𝟙_ _) ((θB : _ ≃ₗ[k] _) x) y) =
              tensorImage (ρ.cohomology P γ) (𝟙_ _) B ((θ₁' : _ ≃ₗ[k] _) y) x) ∧
          ∃ s : A ⊗ B ⟶ B ⊗ A, ∀ x y, ((ρ.cohomology P γ).map s).hom
            (tensorImage (ρ.cohomology P γ) A B (θA x) y) =
              tensorImage (ρ.cohomology P γ) B A (θB y) x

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
  (hobj : ∀ A : ρ.SatakeCategory P, ∃ n, ∀ a b, a + n ≤ b → good (W.space a b) (W.obj A a b))
  (bottom_natural : ∀ {A B : ρ.SatakeCategory P} (f : A ⟶ B), ∃ n, ∀ b, n ≤ b → ∀ x,
    W.map k f 0 b (bottom A b x) = bottom B b (((ρ.cohomology P γ).map f).hom x))
  (bottom_bijective : ∀ A, ∃ n, ∀ b, n ≤ b → Function.Bijective (bottom A b))
  (unit_bijective : Function.Bijective fun r : k => r • unit)
  (transport : W.HasPairTransports P ρ γ bottom)
  (left_normalised : W.IsLeftNormalised P ρ γ bottom unit)
  (hdegree : W.AddsDegrees P ρ γ bottom unit)
  -- the classes of the determinant lines
  (c : Fin ρ.count → ∀ a b n, Ext.{w} ((Φ.pull (U.terminal.from (W.space a b))).obj U.O)
    ((Φ.pull (U.terminal.from (W.space a b))).obj U.O) n)
  (hc : ∀ i a b, IsEven (c i a b))
  (c₁ c₂ : Fin ρ.count → ∀ a b c' n, Ext.{w}
    ((Φ.pull (U.terminal.from ((E.tensor.obj (W.space b c')).obj (W.space a b)))).obj U.O)
    ((Φ.pull (U.terminal.from ((E.tensor.obj (W.space b c')).obj (W.space a b)))).obj U.O) n)
  (hmult : ∀ i b c',
    gradedPre ((Φ.compMap (W.mult 0 b c') _ _ (U.terminal.hom_ext _ _)).app U.O)
        (gradedMap (Φ.pull (W.mult 0 b c')) (c i 0 c')) =
      gradedPost (c₁ i 0 b c' + c₂ i 0 b c')
        ((Φ.compMap (W.mult 0 b c') _ _ (U.terminal.hom_ext _ _)).app U.O))
  (hfst : ∀ i a b c', gradedPre (U.iota (W.space b c') (W.space a b))
      (E.extClasses (c i b c') (gradedOf (𝟙 _))) =
    gradedPost (c₁ i a b c') (U.iota (W.space b c') (W.space a b)))
  (hsnd : ∀ i a b c', gradedPre (U.iota (W.space b c') (W.space a b))
      (E.extClasses (gradedOf (𝟙 _)) (c i a b)) =
    gradedPost (c₂ i a b c') (U.iota (W.space b c') (W.space a b)))
  (hcup : ∀ i A, ∃ n, ∀ b, n ≤ b → ∀ x, bottom A b
    (((ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ)).app A).hom x) =
      gradedComp (c i 0 b) (bottom A b x))
  (hres : W.RestrictsWeights P ρ γ bottom unit)
  (hexchange : W.LiftsExchange P ρ γ bottom unit)

include hG hγ hdelta hext hKb hbound hobj bottom_natural bottom_bijective unit_bijective transport
  left_normalised hdegree hc hmult hfst hsnd hcup hres hexchange in
/-- **The monoidal structure on cohomology of convolution**, from the named inputs. -/
theorem exists_monoidal_cohomology_of_inputs :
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
  exists_monoidal_cohomology_of_kunneth hG P ρ γ hγ hdelta W good hext hKb hbound hobj
    bottom bottom_natural bottom_bijective unit unit_bijective transport left_normalised hdegree
    c hc c₁ c₂ hmult hfst hsnd hcup hres hexchange

end LanglandsSatake.PairingWindows

end

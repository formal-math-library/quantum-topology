import Canon.LanglandsStatement.Satake.DeterminantClass
import Canon.Lemmas.LanglandsSatake.Fibre.CommutesWithCup
import Canon.Lemmas.LanglandsSatake.Fibre.CupWeights
import Canon.Lemmas.LanglandsSatake.Fibre.PairTransport
import Canon.Lemmas.LanglandsSatake.Fibre.PairingWindowsDerivation
import Canon.Lemmas.LanglandsSatake.Fibre.SwapTwist
import Canon.Lemmas.LanglandsSatake.Fibre.UnitLine
import Canon.Lemmas.LanglandsSatake.Fibre.WeightMonoidal
import Canon.Lemmas.LanglandsSatake.InvariantAlong.SatakeAbelian
import Canon.Lemmas.LanglandsSatake.Semisimple.CohomologyExact
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced

/-!
# The monoidal structure on cohomology from the windows of convolution

For a convolution structure on the Satake category, read on windows with bottom classes, lifts,
transports of pairs and classes of the determinant lines, cohomology is monoidal, adds degrees
and weights, has the cups as derivations and lifts the exchange of two factors.

## Main results

* `LanglandsSatake.PairingWindows.exists_monoidal_cohomology`: the monoidal structure on
  cohomology with its four properties.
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

include hG hγ hdelta

set_option maxHeartbeats 800000 in
-- cohomology is compared with germs by unfolding
/-- Weights add when degrees do and, for any pair of factors and a twist of the first one keeping
the degrees, the restrictions of the products with the second and with the unit to the other
semi-infinite closures vanish. -/
theorem isMonoidal_of_twist_of_restrictions [(ρ.cohomology P γ).Monoidal]
    (hgrading : (ρ.cohomologyGrading P γ).IsMonoidal)
    (h :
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
                  (Functor.LaxMonoidal.μ (ρ.cohomology P γ) A D).hom (θ x ⊗ₜ[k] y) →
                ∀ m : X →+ ℤ, m ≠ i + j → m P.twoRho = (i + j) P.twoRho →
                  ((deRhamRestriction (ρ.latticeAmbient L k)
                    (ρ.isClosed_semiInfiniteClosure P L m) ((i + j) P.twoRho)).app
                      (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj (A ⊗ D)) L)).hom v = 0)
    (wt : (ρ.cohomology P γ).Grading (X →+ ℤ))
    (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P γ A l) : wt.IsMonoidal := by
  have hbiSup := biSup_closureWeightPart_eq ρ P γ hG hγ
  have h := isMonoidal_weightGrading ρ P γ hG hγ
    (isIntersectionCohomologySystem_of_isDeltaAtBasePoint hG P ρ hdelta) fun A B hA hB => by
      obtain ⟨θ, hθ, hres⟩ := h A B hA hB
      refine ⟨θ, fun D hD i j x hx y hy => ⟨?_, hres D hD i j x hx y hy⟩⟩
      rw [AddMonoidHom.add_apply]
      exact hgrading.μ_mem (hθ _ x ((hbiSup A (i P.twoRho)).le
        (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem rfl hx))))
        ((hbiSup D (j P.twoRho)).le
          (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem rfl hy)))
  have hpart : wt.part = (weightGrading ρ P γ hG hγ).part :=
    funext fun A => funext fun l => hwt A l
  exact ⟨hpart ▸ h.ε_mem, fun hx hy => by rw [hpart] at hx hy ⊢; exact h.μ_mem hx hy⟩

/-- The cups with the determinant classes kill the unit of cohomology. -/
theorem cohomologyCupMap_unit_eq_zero [(ρ.cohomology P γ).Monoidal]
    (hgrading : (ρ.cohomologyGrading P γ).IsMonoidal) (i : Fin ρ.count) :
    ((ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ)).app (𝟙_ _)).hom
      ((Functor.LaxMonoidal.ε (ρ.cohomology P γ)).hom (1 : k)) = 0 := by
  refine app_unit_eq_zero_of_degree hgrading _ (two_ne_zero (α := ℤ)) fun x _ => ?_
  have hb : ∀ (A : ρ.SatakeCategory P) (e : ℤ),
      ⨆ (b : X →+ ℤ) (_ : b P.twoRho = e), (weightGrading ρ P γ hG hγ).part A b =
        (ρ.cohomologyGrading P γ).part A e := biSup_closureWeightPart_eq ρ P γ hG hγ
  rw [← hb]
  have h := determinantCup_mem_biSup_twoRho ρ P (weightGrading ρ P γ hG hγ) hb i (𝟙_ _) 0 x
    ((closureWeightPart_zero_of_isDeltaAtBasePoint hG P ρ γ hγ hdelta).ge Submodule.mem_top)
  simpa only [AddMonoidHom.zero_apply, zero_add] using h

omit hG hγ hdelta

variable {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ Q, HasExt.{w} (M Q)] [∀ Q, EnoughInjectives (M Q)] [∀ Q, Linear k (M Q)]
  [∀ {Q R : V} (f : Q ⟶ R), Functor.Linear k (Φ.pull f)]
  [∀ {Q R : V} (A : M Q), Functor.Linear k ((E.ext Q R).obj A)]
  [∀ {Q R : V} (B : M R), Functor.Linear k ((E.ext Q R).flip.obj B)]
  {N : AssociatorSystem E} {U : PointProducts N}
  (W : PairingWindows U (ρ.SatakeCategory P))
  -- bottom classes, lifts and cancellation
  (bottom : ∀ A b, (ρ.cohomology P γ).obj A →ₗ[k] W.cl k A 0 b)
  (bottom_natural : ∀ {A B : ρ.SatakeCategory P} (f : A ⟶ B), ∃ n, ∀ b, n ≤ b → ∀ x,
    W.map k f 0 b (bottom A b x) = bottom B b (((ρ.cohomology P γ).map f).hom x))
  (unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)))
  (unit_bijective : Function.Bijective fun r : k => r • unit)
  (lift : ∀ A b c, (ρ.cohomology P γ).obj A →ₗ[k] W.cl k A b c)
  (lift_spec : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
    W.pair k A (𝟙_ _) 0 b c (bottom (A ⊗ 𝟙_ _) c (((ρ.cohomology P γ).map (ρ_ A).inv).hom x)) =
      W.box k A (𝟙_ _) 0 b c (lift A b c x) (bottom (𝟙_ _) b unit))
  (left_normalised : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
    W.pair k (𝟙_ _) A 0 b c (bottom (𝟙_ _ ⊗ A) c (((ρ.cohomology P γ).map (λ_ A).inv).hom x)) =
      W.box k (𝟙_ _) A 0 b c (lift (𝟙_ _) b c unit) (bottom A b x))
  (cancel_box : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
    Function.Injective fun x => W.box k A (𝟙_ _) 0 b c x (bottom (𝟙_ _) b unit))
  (cancel_boxL : ∀ A B, ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e →
    Function.Injective fun x => W.boxL k A B (𝟙_ _) 0 b c e x (bottom (𝟙_ _) b unit))
  -- transports of pairs
  (box_injective : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
    Function.Injective (W.bottomBox k bottom A B b c))
  (transport : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
    ∃ T : FactorTransport.{u, w} k ((ρ.cohomology P γ).obj A) (W.cl k A b c),
      Nonempty (PairTransport T (W.bottomBox k bottom A B b c)
        (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c)) ∧
      Nonempty (PairTransport T (W.bottomBox k bottom A (𝟙_ _) b c)
        (W.pair k A (𝟙_ _) 0 b c ∘ₗ bottom (A ⊗ 𝟙_ _) c)))
  (triple_injective : ∀ A B D, ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e →
    Function.Injective (TensorProduct.lift ((W.boxR k A B D 0 b c e).compl₁₂ (lift A c e)
      (TensorProduct.lift ((W.box k B D 0 b c).compl₁₂ (lift B b c) (bottom D b))))))
  -- degrees
  (hdegree : ∀ μ : (ρ.cohomology P γ).Monoidal, μ.toLaxMonoidal.ε.hom (1 : k) = unit →
    (∀ A B, ∃ n, ∀ b c', n ≤ b → b + n ≤ c' → ∀ x y,
      W.pair k A B 0 b c' (bottom (A ⊗ B) c' ((μ.toLaxMonoidal.μ A B).hom (x ⊗ₜ y))) =
        W.box k A B 0 b c' (lift A b c' x) (bottom B b y)) →
    letI := μ
    (ρ.cohomologyGrading P γ).IsMonoidal)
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
  -- weights and exchange, up to twists of the first factor
  (hres : ∀ μ : (ρ.cohomology P γ).Monoidal, μ.toLaxMonoidal.ε.hom (1 : k) = unit →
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
                    (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj (A ⊗ D)) L)).hom v = 0)
  (hexchange : ∀ μ : (ρ.cohomology P γ).Monoidal, μ.toLaxMonoidal.ε.hom (1 : k) = unit →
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
          tensorImage (ρ.cohomology P γ) B A (θB y) x)

include hG hγ hdelta bottom_natural unit_bijective lift_spec left_normalised cancel_box
  cancel_boxL box_injective transport triple_injective hdegree hc hmult
  hfst hsnd hcup hres hexchange in
/-- **The monoidal structure on cohomology of convolution**: it adds degrees and weights, has the
cups as derivations and lifts the exchange. -/
theorem exists_monoidal_cohomology :
    ∃ μ : (ρ.cohomology P γ).Monoidal,
      (ρ.cohomologyGrading P γ).IsMonoidal ∧
      (∀ wt : (ρ.cohomology P γ).Grading (X →+ ℤ),
        (∀ A l, wt.part A l = ρ.closureWeightPart P γ A l) → wt.IsMonoidal) ∧
      (∀ i, (ρ.cohomology P γ).IsMonoidalDerivation
        (ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ))) ∧
      ∀ A B : ρ.SatakeCategory P, ∃ s : A ⊗ B ⟶ B ⊗ A,
        Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map s =
          (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
            Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A := by
  have := additive_cohomology ρ P γ
  have := linear_cohomology ρ P γ
  have := finite_cohomology hG P ρ γ hγ
  have := faithful_cohomology hG P ρ γ hγ
  have decomposition := W.decomposition_of_transport bottom unit unit_bijective lift lift_spec
    cancel_box box_injective transport
  obtain ⟨μ, hε, hμ⟩ := W.exists_monoidal bottom bottom_natural unit unit_bijective lift lift_spec
    left_normalised cancel_box cancel_boxL decomposition triple_injective
  have hgrading := hdegree μ hε hμ
  refine ⟨μ, hgrading, fun wt hwt => ?_, fun i => ?_, fun A B => ?_⟩
  · exact isMonoidal_of_twist_of_restrictions hG P ρ γ hγ hdelta hgrading (hres μ hε hμ) wt hwt
  · exact W.isMonoidalDerivation (F := ρ.cohomology P γ) bottom lift unit lift_spec cancel_box
      (fun A B => (decomposition A B).imp fun _ h b c' hb hc' => (h b c' hb hc').1) μ hε hμ
      (ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ))
      (c i) (hc i) (c₁ i) (c₂ i) (hmult i) (hfst i) (hsnd i) (hcup i)
      (hε ▸ cohomologyCupMap_unit_eq_zero hG P ρ γ hγ hdelta hgrading i)
  · obtain ⟨_, _⟩ := exact_cohomology hG P ρ γ hγ
    have : Algebra.Smooth k H := hG.1
    have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
    obtain ⟨hnm, hne, hfp, _, _⟩ := abelian_axioms_satakeCategory ρ P
    let _ : Abelian (ρ.SatakeCategory P) :=
      { toIsNormalMonoCategory := hnm
        toIsNormalEpiCategory := hne
        has_finite_products := hfp }
    obtain ⟨θA, θB, θ₁, θ₁', hA, hB, hAB⟩ := hexchange μ hε hμ A B
    exact exists_swap_of_twisted_swaps (ρ.cohomology P γ) θA θB θ₁ θ₁' hA hB hAB

end LanglandsSatake.PairingWindows

end

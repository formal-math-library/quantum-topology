/-
Quantum observables are a factorization algebra that deforms the classical observables flatly.
-/
import Canon.FieldTheory.BV.QuantumObservables
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Assembly.ClassicalAlgebra
import Canon.Lemmas.FieldTheory.BV.Quantum.Assembly.DescentLifts
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Bounded
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.BoundedLift
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Descent
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Kernel
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Limit
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.ProductLimit
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Dual
import Canon.Lemmas.FieldTheory.BV.Quantum.Differential.Bounded
import Canon.Lemmas.FieldTheory.BV.Quantum.Differential.Observables
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Compose
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Square
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Shrinking
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.Bounded
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.Exists
import Canon.Lemmas.FurtherTheory.BV.InteractionAlgebra
import Canon.Lemmas.FurtherTheory.FieldTheory.QuantumObservables.ClassicalLimitDifferential
import Canon.Lemmas.FurtherTheory.FieldTheory.QuantumObservables.ProductDifferential

/-!
# The deformation given by quantum observables

An algebra made of the observables whose differential and products are the ones of the definition
has no freedom: its differential and products are `differentialOf` and `productOf`.  So descent, the
differentiable structure and the reduction modulo `ħ` proved for these pass to every such algebra.

## Main results

* `FurtherTheory.QuantumObservables.differentialWith_limitOf`: the limit of the differential.
* `FurtherTheory.QuantumObservables.exists_algebra`: an algebra of the quantum observables.
* `FurtherTheory.QuantumObservables.descent`: descent with coefficientwise sums.
* `FurtherTheory.QuantumObservables.differentiableValues`: differentiable values.
* `FurtherTheory.QuantumObservables.flatDeformation`: the flat deformation.
* `BVTheory.Quantisation.IsObservablesAlgebra.exists_isFlatDeformation`: that of the observables of
  a quantisation of a theory.
-/

open scoped Manifold ContDiff
open MeasureTheory Set TopologicalSpace BVTheory BVTheory.QuantisationOf

noncomputable section

universe u

namespace FurtherTheory.QuantumObservables

-- `⊥ : Opens M` is that of the Heyting algebra of open sets, as in the definitions.
attribute [local instance 2000] HeytingAlgebra.toOrderBot

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)

/-- Kernels of differences of propagators are contraction kernels. -/
theorem isContractionKernel_of_difference (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2)
    (h : IsPropagatorDifference Φ Ψ P) : IsContractionKernel P :=
  h.isContractionKernel

/-- Parametrices exist within each neighbourhood of the diagonal. -/
theorem exists_within (G : GaugeFixing T) (W : Set (Fin 2 → M)) (hW : IsDiagonalNhd W) :
    ∃ Φ : Parametrix G, Φ.IsWithin W :=
  G.exists_isWithin hW

/-- Each observable has a differential. -/
theorem exists_differential (U : Opens M)
    (p : ℤ) : ∀ O : QuantumSeries G, I.IsObservable U p O.family →
    ∃ R : QuantumSeries G, I.IsObservable U (p + 1) R.family ∧
      I.IsObservableDifferential O.family R.family :=
  fun _ hO => I.exists_observableDifferential U.isOpen hO

/-- Observables on disjoint opens have products. -/
theorem exists_product {U V W : Opens M} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) (p q : ℤ) :
    ∀ A : QuantumSeries G, I.IsObservable U p A.family → ∀ B : QuantumSeries G,
      I.IsObservable V q B.family → ∃ R : QuantumSeries G, I.IsObservable W (p + q) R.family ∧
      I.IsSmallScaleProduct A.family B.family R.family ∧
        I.IsObservableProduct A.family B.family R.family :=
  fun A hA B hB => I.exists_product_observables (exists_within G)
    (fun {_ _ _ _ _ _} hP hQ hR {_ _ _ _} hO h₁ h₂ =>
      I.isObservableFlow_comp hP hQ hR hP.isContractionKernel hQ.isContractionKernel hO h₁ h₂)
    hU hV h p q A hA B hB

/-- Each observable has a classical limit. -/
theorem exists_limit (U : Opens M) (p : ℤ) : ∀ O : QuantumSeries G, I.IsObservable U p O.family →
    ∃ o, IsClassicalObservable (U : Set M) p o ∧ I.IsClassicalLimit O.family o :=
  fun _ hO => I.exists_isClassicalLimit (exists_within G) U.isOpen hO

/-- Bounded sets of classical observables have bounded lifts. -/
theorem exists_lifts (U : Opens M) (p : ℤ) :
    ∀ B ⊆ {O | IsClassicalObservable (U : Set M) p O},
      IsScalarlyBounded (observableValue (U : Set M)) B → ∃ A ⊆ {O | I.IsObservable U p O.family},
        IsScalarlyBounded (ObservableProbe.eval (G := G) (U := (U : Set M))) A ∧
          I.limitOf '' A = B :=
  fun _ hB hbd => I.exists_bounded_lift (exists_within G) U p hB hbd

/-- Every classical observable is a classical limit. -/
theorem exists_observable_limit (U : Opens M) (p : ℤ) (o : Jet T.bundle)
    (ho : IsClassicalObservable (U : Set M) p o) :
    ∃ O : QuantumSeries G, I.IsObservable U p O.family ∧ I.IsClassicalLimit O.family o := by
  obtain ⟨A, hA, -, hAo⟩ := exists_lifts I U p {o} (fun x hx => hx ▸ ho)
    fun i => ⟨|observableValue (U : Set M) i o|, fun x hx => le_of_eq (by rw [hx])⟩
  obtain ⟨O, hO, rfl⟩ := hAo.ge rfl
  exact ⟨O, hA hO, (I.limitOf_spec (exists_limit I) (hA hO)).2⟩

/-- The differential is an observable of the next degree. -/
theorem differential_spec (U : Opens M) (p : ℤ) {O : QuantumSeries G}
    (hO : I.IsObservable U p O.family) : I.IsObservable U (p + 1) (I.differentialOf O).family ∧
      I.IsObservableDifferential O.family (I.differentialOf O).family :=
  differentialOf_spec I exists_isRegularisedKernel (exists_differential I) hO

/-- The product is an observable on every open over the two factors. -/
theorem product_spec {U V W : Opens M} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q : ℤ}
    {A B : QuantumSeries G} (hA : I.IsObservable U p A.family) (hB : I.IsObservable V q B.family) :
    I.IsObservable W (p + q) (I.productOf A B).family ∧
      I.IsSmallScaleProduct A.family B.family (I.productOf A B).family ∧
        I.IsObservableProduct A.family B.family (I.productOf A B).family :=
  productOf_spec I exists_isPropagatorDifference (exists_within G) (exists_product I) hU hV h hA hB

/-- Two observables that are products of the same two observables are equal. -/
theorem product_unique {U V : Set M} {p q : ℤ} {A B R R' : QuantumSeries G}
    (hR : I.IsObservable U p R.family) (hR' : I.IsObservable V q R'.family)
    (h : I.IsObservableProduct A.family B.family R.family)
    (h' : I.IsObservableProduct A.family B.family R'.family) : R = R' :=
  I.eq_of_forall_testKernel hR hR' fun Φ i m w hw => by
    obtain ⟨W, hW, -, hs⟩ := h Φ i m
    obtain ⟨W', hW', -, hs'⟩ := h' Φ i m
    obtain ⟨Ψ, hΨ⟩ := exists_within G _ (hW.inter hW')
    obtain ⟨⟨P, S, hP, hS⟩, hu⟩ := hs Ψ (hΨ.trans inter_subset_left)
    exact (hu P hP S hS w hw).symm.trans
      ((hs' Ψ (hΨ.trans inter_subset_right)).2 P hP S hS w hw)

/-- The differential is a derivation of the product. -/
theorem differential_product {U V : Opens M} (h : Disjoint U V) (p q : ℤ) :
    ∀ A : QuantumSeries G, I.IsObservable U p A.family → ∀ B : QuantumSeries G,
      I.IsObservable V q B.family →
      I.differentialOf (I.productOf A B) = I.productOf (I.differentialOf A) B +
        p.negOnePow • I.productOf A (I.differentialOf B) :=
  fun A hA B hB => differentialOf_productOf I (exists_within G) (exists_differential I)
    (exists_product I) h p q A hA B hB

/-- The classical limit of a product is the product of the limits. -/
theorem limit_product {U V : Opens M} (h : Disjoint U V) (p q : ℤ) :
    ∀ A : QuantumSeries G, I.IsObservable U p A.family → ∀ B : QuantumSeries G,
      I.IsObservable V q B.family →
      I.limitOf (I.productOf A B) = observableMul (I.limitOf A) (I.limitOf B) := by
  intro A hA B hB
  obtain ⟨hR, hs, -⟩ := product_spec I (W := U ⊔ V) le_sup_left le_sup_right h hA hB
  obtain ⟨ha, hla⟩ := I.limitOf_spec (exists_limit I) hA
  obtain ⟨hb, hlb⟩ := I.limitOf_spec (exists_limit I) hB
  exact I.limitOf_eq
    (observableMul_mem (ha.mono (le_sup_left : U ≤ U ⊔ V)) (hb.mono (le_sup_right : V ≤ U ⊔ V)))
    (hs.isClassicalLimit isContractionKernel_of_difference
      (fun Φ Ψ => (exists_isPropagatorDifference Φ Ψ).imp fun _ hd => ⟨hd, hd.tsupport_subset⟩)
      (exists_within G) U.isOpen V.isOpen hA hB hR ha hb hla hlb)

/-- The differential of observables is linear and squares to zero. -/
theorem differential_laws (U : Opens M) (p : ℤ) :
    (∀ A : QuantumSeries G, I.IsObservable U p A.family →
      ∀ B : QuantumSeries G, I.IsObservable U p B.family →
      I.differentialOf (A + B) = I.differentialOf A + I.differentialOf B) ∧
    (∀ (c : PowerSeries ℝ) (A : QuantumSeries G), I.IsObservable U p A.family →
      I.differentialOf (c • A) = c • I.differentialOf A) ∧
    ∀ A : QuantumSeries G, I.IsObservable U p A.family →
      I.differentialOf (I.differentialOf A) = 0 :=
  ⟨fun _ hA _ hB => I.differentialOf_add (exists_differential I) hA hB,
    fun c _ hA => I.differentialOf_smul (exists_differential I) c hA,
    fun _ hA => I.differentialOf_differentialOf (exists_differential I) hA⟩

/-- An algebra of the quantum observables with their differential and products. -/
theorem exists_algebra :
    ∃ (F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M)
      (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G),
      F.IsAlgebraOfElements e (fun (U : Opens M) p => {O | I.IsObservable U p O.family})
          (QuantumSeries.one G) I.productOf I.differentialOf ∧
        (∀ (U : Opens M) p (A : QuantumSeries G), I.IsObservable U p A.family →
          I.IsObservableDifferential A.family (I.differentialOf A).family) ∧
        ∀ (U V : Opens M), Disjoint U V → ∀ p q (A : QuantumSeries G), I.IsObservable U p A.family →
          ∀ B : QuantumSeries G, I.IsObservable V q B.family →
            I.IsObservableProduct A.family B.family (I.productOf A B).family :=
  exists_algebraOfOperations I isContractionKernel_of_difference exists_isPropagatorDifference
    exists_isRegularisedKernel (exists_within G) (exists_differential I) (exists_product I)
    (fun U p => (differential_laws I U p).1) (fun U p => (differential_laws I U p).2.1)
    (fun U p => (differential_laws I U p).2.2) (differential_product I)

variable {I} (hS : T.IsClassicalInteraction S₀)
include hS

/-- **The classical limit commutes with the differentials.** -/
theorem differentialWith_limitOf {U : Opens M} {p : ℤ} {O : QuantumSeries G}
    (hO : I.IsObservable U p O.family) :
    T.differentialWith S₀ (I.limitOf O) = I.limitOf (I.differentialOf O) := by
  obtain ⟨ho, -⟩ := I.limitOf_spec (exists_limit I) hO
  obtain ⟨hd, -⟩ := I.limitOf_spec (exists_limit I) (differential_spec I U p hO).1
  have hw := hS.differentialWith_mem U.isOpen ho
  exact funext fun k => (hw.isDistribution k).ext_testKernel (hd.isDistribution k)
    (hw.hasCompactSupportIn k).isCompact_distSupport
    (hd.hasCompactSupportIn k).isCompact_distSupport
    fun w h => (T.differentialWith_apply S₀ _ h.1).trans
      (isObservableDifferential_limitOf hS I (exists_within G) (exists_differential I) hO k w
        h).symm

omit [SecondCountableTopology M] in
/-- The classical observables satisfy descent for Weiss covers with coefficientwise sums. -/
theorem satisfiesSeriesDescent_classical :
    SatisfiesSeriesDescent (P := fun k => Functional T.bundle k)
      (fun (U : Opens M) p => {O | IsClassicalObservable (U : Set M) p O})
      (T.differentialWith S₀) :=
  satisfiesSeriesDescent_of_exact (isLocallyFiniteComplex_observables
    (fun U => (hS.isCommDGAlgebraOn U).d_mem) (fun _ _ _ _ hO hO' _ =>
      hS.differentialWith_congr hO.isDistribution hO'.isDistribution)
    (fun _ _ O O' _ _ => T.differentialWith_add S₀ O O') fun U => (hS.isCommDGAlgebraOn U).d_d)
    (fun _ _ _ => isClassicalObservable_iff_coeff)
    fun _ _ _ hV _ _ => isStablePiece_observableTerms.cech_exact hV

omit hS
variable {F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
  {mul : QuantumSeries G → QuantumSeries G → QuantumSeries G}
  {d : QuantumSeries G → QuantumSeries G}
  (he : F.IsAlgebraOfElements e (fun (U : Opens M) p => {O | I.IsObservable U p O.family})
    (QuantumSeries.one G) mul d)
include he

/-- The differential of an algebra of the observables is the one of observables. -/
theorem differentialOf_eq_of_elements
    (hd : ∀ (U : Opens M) p (O : QuantumSeries G), I.IsObservable U p O.family →
      I.IsObservableDifferential O.family (d O).family) {U : Opens M} {p : ℤ}
    {O : QuantumSeries G} (hO : I.IsObservable U p O.family) : I.differentialOf O = d O := by
  obtain ⟨a, ha⟩ := (he.range_eq U p).symm.subset hO
  have hmem : I.IsObservable U (p + 1) (d O).family :=
    (he.range_eq U (p + 1)).subset ⟨_, by rw [he.map_d, ha]⟩
  exact I.differentialOf_eq exists_isRegularisedKernel hmem (hd U p O hO)

/-- The product of an algebra of the observables is the one of observables. -/
theorem productOf_eq_of_elements (hm : ∀ (U V : Opens M), Disjoint U V → ∀ p q,
      ∀ A : QuantumSeries G, I.IsObservable U p A.family →
      ∀ B : QuantumSeries G, I.IsObservable V q B.family →
        I.IsObservableProduct A.family B.family (mul A B).family)
    {U V : Opens M} (h : Disjoint U V) {p q : ℤ} {A B : QuantumSeries G}
    (hA : I.IsObservable U p A.family) (hB : I.IsObservable V q B.family) :
    I.productOf A B = mul A B := by
  obtain ⟨hR, -, hp⟩ := product_spec I (W := U ⊔ V) le_sup_left le_sup_right h hA hB
  obtain ⟨a, ha⟩ := (he.range_eq U p).symm.subset hA
  obtain ⟨b, hb⟩ := (he.range_eq V q).symm.subset hB
  have hmem : I.IsObservable (U ⊔ V : Opens M) (p + q) (mul A B).family :=
    (he.range_eq (U ⊔ V) (p + q)).subset
      ⟨F.mul le_sup_left le_sup_right h rfl a b, by rw [he.map_mul, ha, hb]⟩
  exact product_unique I hR hmem hp (hm U V h p q A hA B hB)

variable (hd : ∀ (U : Opens M) p (O : QuantumSeries G), I.IsObservable U p O.family →
    I.IsObservableDifferential O.family (d O).family)
include hd

/-- An algebra of the observables satisfies descent for Weiss covers with coefficientwise sums. -/
theorem descent (hS : T.IsClassicalInteraction S₀) :
    SatisfiesSeriesDescent (P := fun a : ℕ × ℕ => Parametrix G → Functional T.bundle a.2)
      (fun (U : Opens M) p => {O : QuantumSeries G | I.IsObservable U p O.family}) d := by
  obtain ⟨depLift, hdepLift⟩ :=
    I.exists_local_lifts (exists_within G) (exists_limit I) (exists_lifts I)
  choose dep hdep using fun a : ℕ × ℕ => exists_finset_weight_le (2 * a.1 + a.2)
  have heq := fun (U : Opens M) p (O : QuantumSeries G) (hO : I.IsObservable U p O.family) =>
    differentialOf_eq_of_elements he hd (U := U) (p := p) hO
  have hspec := fun (U : Opens M) p (O : QuantumSeries G) (hO : I.IsObservable U p O.family) =>
    differential_spec I U p hO
  refine I.observables_satisfiesSeriesDescent isContractionKernel_of_difference
    (dcl := T.differentialWith S₀) (π := I.limitOf) (dep := dep) (dep₀ := fun k => {(0, k)})
    (depLift := depLift) (fun U p O hO => heq U p O hO ▸ (hspec U p O hO).1)
    (fun U p A hA B hB => ?_) (fun U p O hO c => ?_) (fun U p O hO => ?_)
    (fun U p O hO a h => ?_) (fun U p O hO => ?_)
    (fun U p O hO k h => I.limitOf_apply_eq_zero (exists_limit I) hO
      (h (0, k) (Finset.mem_singleton_self _)))
    (fun U p O hO => ⟨I.exists_eq_X_smul_of_limitOf_eq_zero (exists_within G) hO,
      fun ⟨O', hO', e'⟩ => by
        rw [e', I.limitOf_smul (exists_limit I) _ hO', PowerSeries.constantCoeff_X, zero_smul]⟩)
    hdepLift (satisfiesSeriesDescent_classical hS)
  · rw [← heq U p _ (I.isObservable_add isContractionKernel_of_difference hA hB),
      (differential_laws I U p).1 A hA B hB, heq U p A hA, heq U p B hB]
  · rw [← heq U p _ (I.isObservable_powerSeries_smul isContractionKernel_of_difference c hO),
      (differential_laws I U p).2.1 c O hO, heq U p O hO]
  · rw [← heq U p O hO, ← heq U (p + 1) _ (hspec U p O hO).1,
      (differential_laws I U p).2.2 O hO]
  · rw [← heq U p O hO]
    exact differentialOf_apply_eq_zero I exists_isRegularisedKernel (exists_differential I) hO
      fun b hb => h b (hdep a b hb)
  · refine ⟨(I.limitOf_spec (exists_limit I) hO).1, ?_,
      fun O' hO' => I.limitOf_add (exists_limit I) hO hO'⟩
    rw [← heq U p O hO, differentialWith_limitOf hS hO]

variable (hm : ∀ (U V : Opens M), Disjoint U V → ∀ p q (A : QuantumSeries G),
    I.IsObservable U p A.family → ∀ B : QuantumSeries G, I.IsObservable V q B.family →
      I.IsObservableProduct A.family B.family (mul A B).family)
include hm

/-- An algebra of the observables is a prefactorization algebra in differentiable complexes. -/
theorem differentiableValues : FurtherNotions.PrefactorizationAlgebra.IsDifferentiable F fun U p =>
    {φ | ∃ ψ ∈ I.observablesDual (U : Set M) p, φ = fun a => ψ (e U p a)} := by
  have hex := exists_isPropagatorDifference (G := G)
  have hmem : ∀ (U : Opens M) p a, I.IsObservable U p (e U p a).family := fun U p a =>
    (he.range_eq U p).subset ⟨a, rfl⟩
  have hsub : ∀ (U : Opens M) p (A : Set ((F.obj U).X p)),
      e U p '' A ⊆ {O | I.IsObservable U p O.family} := fun U p A => by
    rintro _ ⟨a, -, rfl⟩
    exact hmem U p a
  -- boundedness is read on the bounded sets of observables
  have hb : ∀ (U : Opens M) p (A : Set ((F.obj U).X p)),
      IsScalarlyBounded (fun φ : {φ : (F.obj U).X p → ℝ |
          ∃ ψ ∈ I.observablesDual (U : Set M) p, φ = fun a => ψ (e U p a)} => φ.1) A ↔
        IsScalarlyBounded (ObservableProbe.eval (G := G) (U := (U : Set M))) (e U p '' A) := by
    intro U p A
    rw [← I.isScalarlyBounded_observablesDual_iff hex (exists_within G) U.isOpen (hsub U p A)]
    refine ⟨fun h ψ => ?_, ?_⟩
    · obtain ⟨C, hC⟩ := h ⟨_, ψ.1, ψ.2, rfl⟩
      exact ⟨C, by rintro _ ⟨a, ha, rfl⟩; exact hC a ha⟩
    · rintro h ⟨_, ψ, hψ, rfl⟩
      obtain ⟨C, hC⟩ := h ⟨ψ, hψ⟩
      exact ⟨C, fun a ha => hC _ ⟨a, ha, rfl⟩⟩
  have hr : ∀ (U : Opens M) p (r : ℝ) (a : (F.obj U).X p),
      e U p (algebraMap ℝ (PowerSeries ℝ) r • a) = r • e U p a := fun U p r a => by
    rw [map_smul]
    funext b Φ s
    rw [QuantumSeries.smul_apply, PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk]
    rfl
  have hconv := fun (U : Opens M) p =>
    I.isConvenientOn_observablesDual (p := p) hex (exists_within G) U.isOpen
  refine ⟨fun U p => ?_, fun U p B _ hB => ?_, fun {U W} hW p B _ hB => ?_,
    fun {U V W} hU hV h {p q r} hr A B hA hB => ?_⟩
  · let := Module.compHom ((F.obj U).X p) (algebraMap ℝ (PowerSeries ℝ))
    refine ⟨⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial, ?_, ?_, fun a _ ha => ?_,
      fun x t B _ _ hB ht hx => ?_⟩, fun _ _ _ => trivial, fun r a _ => rfl,
      fun A hA B _ hB => ?_⟩
    · rintro ⟨_, ψ, hψ, rfl⟩ a _ b _
      show ψ (e U p (a + b)) = _
      rw [map_add, hψ.1 _ (hmem U p a) _ (hmem U p b)]
    · rintro ⟨_, ψ, hψ, rfl⟩ r a _
      show ψ (e U p (algebraMap ℝ (PowerSeries ℝ) r • a)) = _
      rw [hr, hψ.2.1 r _ (hmem U p a)]
    · refine he.injective U p ?_
      rw [map_zero]
      exact (hconv U p).eq_zero _ (hmem U p a) fun ψ => ha ⟨_, ψ.1, ψ.2, rfl⟩
    · obtain ⟨O, hO, hlim⟩ := (hconv U p).exists_tendsto (fun j => e U p (x j)) t (e U p '' B)
        (fun j => hmem U p _) (hsub U p B)
        ((I.isScalarlyBounded_observablesDual_iff hex (exists_within G) U.isOpen
          (hsub U p B)).2 ((hb U p B).1 hB)) ht fun j k => by
            obtain ⟨b, hb, hjk⟩ := hx j k
            refine ⟨_, ⟨b, hb, rfl⟩, ?_⟩
            rw [← map_sub, hjk]
            exact hr U p _ _
      obtain ⟨a, rfl⟩ := (he.range_eq U p).symm.subset hO
      refine ⟨a, trivial, ?_⟩
      rintro ⟨_, ψ, hψ, rfl⟩
      exact hlim ⟨ψ, hψ⟩
    · rw [hb] at hB ⊢
      convert I.isScalarlyBounded_smul_observables hex (exists_within G) U.isOpen (hsub U p B) hA
        hB using 1
      ext O
      constructor
      · rintro ⟨_, ⟨c, hc, a, ha, rfl⟩, rfl⟩
        exact ⟨c, hc, _, ⟨a, ha, rfl⟩, (map_smul _ _ _).symm⟩
      · rintro ⟨c, hc, _, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨_, ⟨c, hc, a, ha, rfl⟩, map_smul _ _ _⟩
  · rw [hb] at hB ⊢
    convert I.isScalarlyBoundedMap_differentialOf hex (exists_within G) (exists_differential I) U p
      (e U p '' B) (hsub U p B) hB using 1
    rw [image_image, image_image]
    exact image_congr fun a _ => (he.map_d U p a).trans
      (differentialOf_eq_of_elements he hd (hmem U p a)).symm
  · rw [hb] at hB ⊢
    convert isScalarlyBoundedMap_eval_id hW _ (e U p '' B) (hsub U p B) hB using 1
    rw [image_image, image_id]
    exact image_congr fun a _ => he.map_extend hW p a
  · rw [hb] at hA hB ⊢
    convert I.isScalarlyBounded_image2_productOf hex (exists_within G) (exists_product I) hU hV h
      (hsub U p A) (hsub V q B) hA hB using 1
    rw [image_image2, image2_image_left, image2_image_right]
    exact image2_congr fun a _ b _ => (he.map_mul hU hV h hr a b).trans
      (productOf_eq_of_elements he hm h (hmem U p a) (hmem V q b)).symm

/-- An algebra of the observables is a flat deformation of the classical observables. -/
theorem flatDeformation (hS : T.IsClassicalInteraction S₀) :
    ∃ π, I.IsFlatDeformation F e π := by
  have hex := exists_isPropagatorDifference (G := G)
  have hlim := exists_limit I
  have hker := fun (U : Opens M) p (O : QuantumSeries G) (hO : I.IsObservable U p O.family) =>
    I.exists_eq_X_smul_of_limitOf_eq_zero (exists_within G) (U := U) (p := p) hO
  have hmem : ∀ (U : Opens M) p a, I.IsObservable U p (e U p a).family := fun U p a =>
    (he.range_eq U p).subset ⟨a, rfl⟩
  have hbdd := fun (U : Opens M) p {B : Set (QuantumSeries G)}
      (hB : B ⊆ {O | I.IsObservable U p O.family}) =>
    I.isScalarlyBounded_eval_iff_isBoundedObservables hex (exists_within G) U.isOpen hB
  have hdiv : ∀ (U : Opens M) p (O : QuantumSeries G),
      I.IsObservable U p ((PowerSeries.X : PowerSeries ℝ) • O).family →
        I.IsObservable U p O.family := fun U p O hO => by
    have hlim0 : I.IsClassicalLimit ((PowerSeries.X : PowerSeries ℝ) • O).family 0 :=
      fun Φ _ _ k w _ => by
        refine tendsto_const_nhds.congr fun j => ?_
        show (0 : ℝ) = ((PowerSeries.X : PowerSeries ℝ) • O) (0, k) (Φ j) w
        rw [QuantumSeries.smul_apply]
        simp
    obtain ⟨O', hO', heq⟩ := hker U p _ hO
      (I.limitOf_eq ((classicalSubmodule T.bundle (U : Set M) p).zero_mem) hlim0)
    have hinj : O = O' := funext fun a => by
      have h1 := congrFun heq (1 + a.1, a.2)
      rw [← pow_one (PowerSeries.X : PowerSeries ℝ)] at h1
      rwa [QuantumSeries.X_pow_smul_add, QuantumSeries.X_pow_smul_add] at h1
    exact hinj ▸ hO'
  refine ⟨fun U p => AddMonoidHom.mk' (fun a => I.limitOf (e U p a)) fun a b => by
      rw [map_add, I.limitOf_add hlim (hmem U p a) (hmem U p b)],
    fun U p => (flat_isAdicComplete I (he.injective U p) (he.range_eq U p) (hdiv U p)).1,
    fun U p => (flat_isAdicComplete I (he.injective U p) (he.range_eq U p) (hdiv U p)).2,
    fun U p a => (I.limitOf_spec hlim (hmem U p a)).2, fun U p => ?_, fun U p c a => ?_,
    fun U p a => ?_, fun U p a => ?_, fun h p a => congrArg I.limitOf (he.map_extend h p a),
    fun {U V W} hU hV h {p q r} hr a b => ?_, ?_, fun U p B hB => ?_, fun U p B hB hbd => ?_⟩
  · ext o
    refine ⟨?_, fun ho => ?_⟩
    · rintro ⟨a, rfl⟩
      exact (I.limitOf_spec hlim (hmem U p a)).1
    · obtain ⟨O, hO, h⟩ := exists_observable_limit I U p o ho
      obtain ⟨a, rfl⟩ := (he.range_eq U p).symm.subset hO
      exact ⟨a, I.limitOf_eq ho h⟩
  · show I.limitOf (e U p (c • a)) = _
    rw [map_smul]
    exact I.limitOf_smul hlim c (hmem U p a)
  · refine ⟨fun ha => ?_, ?_⟩
    · obtain ⟨O', hO', heq⟩ := hker U p _ (hmem U p a) ha
      obtain ⟨b, rfl⟩ := (he.range_eq U p).symm.subset hO'
      exact ⟨b, he.injective U p (by rw [map_smul, heq])⟩
    · rintro ⟨b, rfl⟩
      show I.limitOf (e U p (_ • b)) = 0
      rw [map_smul, I.limitOf_smul hlim _ (hmem U p b), PowerSeries.constantCoeff_X, zero_smul]
  · show T.IsDifferentialFor S₀ (I.limitOf (e U p a)) (I.limitOf (e U (p + 1) _))
    rw [he.map_d, ← differentialOf_eq_of_elements he hd (hmem U p a)]
    exact isObservableDifferential_limitOf hS I (exists_within G) (exists_differential I)
      (hmem U p a)
  · show I.limitOf (e W r _) = observableMul (I.limitOf (e U p a)) (I.limitOf (e V q b))
    rw [he.map_mul hU hV h hr, ← productOf_eq_of_elements he hm h (hmem U p a) (hmem V q b)]
    exact limit_product I h p q _ (hmem U p a) _ (hmem V q b)
  · show I.limitOf (e ⊥ 0 F.one) = _
    rw [he.map_one]
    refine I.limitOf_eq (observableOne_mem ((⊥ : Opens M) : Set M)) fun Φ _ _ k w _ => ?_
    refine tendsto_const_nhds.congr fun j => ?_
    rcases k with _ | k <;> rfl
  · intro i
    obtain ⟨C, hC⟩ := I.isScalarlyBoundedMap_limitOf (exists_within G) U p (e U p '' B)
      (by rintro _ ⟨a, -, rfl⟩; exact hmem U p a)
      ((hbdd U p (by rintro _ ⟨a, -, rfl⟩; exact hmem U p a)).2 hB) i
    exact ⟨C, by rintro _ ⟨a, ha, rfl⟩; exact hC _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩⟩
  · have hB' : B ⊆ {O | IsClassicalObservable (U : Set M) p O} := fun o ho => by
      obtain ⟨a, rfl⟩ := hB ho
      exact (I.limitOf_spec hlim (hmem U p a)).1
    obtain ⟨A, hA, hAbd, hAB⟩ := exists_lifts I U p B hB' hbd
    have : e U p '' (e U p ⁻¹' A) = A :=
      Set.image_preimage_eq_of_subset (hA.trans (he.range_eq U p).ge)
    refine ⟨e U p ⁻¹' A, this.symm ▸ (hbdd U p hA).1 hAbd, ?_⟩
    rw [← hAB, ← this, Set.image_image, this]
    rfl

end FurtherTheory.QuantumObservables

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation.IsObservablesAlgebra

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {I : Quantisation G}
  {F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
  {mul : QuantumSeries G → QuantumSeries G → QuantumSeries G}
  {d : QuantumSeries G → QuantumSeries G} (h : I.IsObservablesAlgebra F e mul d)
include h

/-- The differential of the algebra of observables is the one of observables. -/
theorem differentialOf_eq {U : Opens M} {p : ℤ} {O : QuantumSeries G}
    (hO : I.IsObservable U p O.family) : I.differentialOf O = d O := by
  rw [I.isObservablesAlgebra_iff] at h
  rw [I.isObservable_eq] at hO
  exact FurtherTheory.QuantumObservables.differentialOf_eq_of_elements h.toIsAlgebraOfElements
    h.isObservableOperations.1 hO

/-- The algebra of observables is a prefactorization algebra in differentiable complexes. -/
theorem isDifferentiable : FurtherNotions.PrefactorizationAlgebra.IsDifferentiable F fun U p =>
    {φ | ∃ ψ ∈ I.observablesDual (U : Set M) p, φ = fun a => ψ (e U p a)} := by
  rw [I.isObservablesAlgebra_iff] at h
  rw [I.observablesDual_eq]
  exact FurtherTheory.QuantumObservables.differentiableValues h.toIsAlgebraOfElements
    h.isObservableOperations.1 h.isObservableOperations.2

/-- The algebra of observables is a flat deformation of the classical observables. -/
theorem exists_isFlatDeformation : ∃ π, I.IsFlatDeformation F e π := by
  rw [I.isObservablesAlgebra_iff] at h
  obtain ⟨π, hπ⟩ := FurtherTheory.QuantumObservables.flatDeformation h.toIsAlgebraOfElements
    h.isObservableOperations.1 h.isObservableOperations.2 T.isClassicalInteraction
  exact ⟨π, I.isFlatDeformation_iff.2 hπ⟩

end BVTheory.Quantisation.IsObservablesAlgebra

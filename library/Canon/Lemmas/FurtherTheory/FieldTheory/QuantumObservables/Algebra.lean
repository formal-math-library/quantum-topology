/-
The operations of the prefactorization algebra of quantum observables.
-/
import Canon.Lemmas.FieldTheory.AlgebraOfDisjoint
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Assembly.Operations
import Canon.Lemmas.FieldTheory.BV.Quantum.FlatComplete
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.Laws
import Canon.Lemmas.FieldTheory.BV.Quantum.Stabilisation

/-!
# The prefactorization algebra of quantum observables

From the differential of each observable and the product of each two observables on disjoint
opens, with their laws, the observables form a prefactorization algebra over `ℝ[[ħ]]`.

## Main definitions

* `FurtherTheory.QuantumObservables.observablesSubmodule`: the observables as submodules.

## Main results

* `FurtherTheory.QuantumObservables.exists_algebraOfOperations`: the algebra.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

noncomputable section

universe u

open BVTheory BVTheory.QuantisationOf

namespace FurtherTheory.QuantumObservables

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] {T : ClassicalTheory n M}
  {G : GaugeFixing T} {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)
  (hker : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2),
    IsPropagatorDifference Φ Ψ P → IsContractionKernel P)

/-- The observables of degree `p` on `U` as a submodule over `ℝ[[ħ]]`. -/
def observablesSubmodule (U : Opens M) (p : ℤ) : Submodule (PowerSeries ℝ) (QuantumSeries G) where
  carrier := {O | I.IsObservable U p O.family}
  add_mem' := I.isObservable_add hker
  zero_mem' := I.isObservable_zero hker U.isOpen
  smul_mem' c _ := I.isObservable_powerSeries_smul hker c

variable (hex : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
  (hK : ∀ Φ : Parametrix G, ∃ K, IsRegularisedKernel Φ K)
  (hwithin : ∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
  (hdiff : ∀ (U : Opens M) p (O : QuantumSeries G), I.IsObservable U p O.family →
    ∃ R : QuantumSeries G, I.IsObservable U (p + 1) R.family ∧
      I.IsObservableDifferential O.family R.family)
  (hprod : ∀ {U V W : Opens M}, U ≤ W → V ≤ W → Disjoint U V → ∀ p q,
    ∀ A : QuantumSeries G, I.IsObservable U p A.family →
    ∀ B : QuantumSeries G, I.IsObservable V q B.family →
      ∃ R : QuantumSeries G, I.IsObservable W (p + q) R.family ∧
        I.IsSmallScaleProduct A.family B.family R.family ∧
          I.IsObservableProduct A.family B.family R.family)
include hex hK hwithin hdiff hprod hker

omit hex hwithin hprod hker in
/-- The differential of an observable is an observable on the same open. -/
theorem differentialOf_spec {U : Opens M} {p : ℤ} {O : QuantumSeries G}
    (hO : I.IsObservable U p O.family) : I.IsObservable U (p + 1) (I.differentialOf O).family ∧
      I.IsObservableDifferential O.family (I.differentialOf O).family := by
  obtain ⟨R, hR, h⟩ := hdiff U p O hO
  rw [I.differentialOf_eq hK hR h]
  exact ⟨hR, h⟩

omit hex hwithin hprod hker in
/-- A coefficient of the differential sees those of at most its weight. -/
theorem differentialOf_apply_eq_zero {U : Opens M} {p : ℤ} {O : QuantumSeries G}
    (hO : I.IsObservable U p O.family) {a : ℕ × ℕ}
    (h : ∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ 2 * a.1 + a.2 → O b = 0) : I.differentialOf O a = 0 := by
  obtain ⟨hR, hdO⟩ := differentialOf_spec I hK hdiff hO
  obtain ⟨i, m⟩ := a
  funext Φ
  obtain ⟨K, hKΦ⟩ := hK Φ
  refine (hR.isDistribution Φ i m).ext_testKernel
    (observableTerms T.bundle m (univ : Set M) p).zero_mem.1
    (hR.hasCompactSupportIn Φ i m).isCompact_distSupport (by simp [distSupport_zero]) fun w hw => ?_
  have hz : ∀ j l, 2 * j + l ≤ 2 * i + m → O.family Φ j l = 0 := fun j l hjl =>
    congrFun (h (j, l) hjl) Φ
  show (I.differentialOf O).family Φ i m w = 0
  rw [hdO Φ K hKΦ i m w hw, regularisedBracket,
    seriesCross_eq_zero (I.isInteraction Φ) (fun j l hjl => hz j l hjl.le), hz i m le_rfl]
  rcases i with _ | i
  · simp [hbarShift, opDerivation]
  · simp [hbarShift, opDerivation, bvLaplacian, contract, hz i (2 + m) (by omega)]

omit hK hdiff hker in
/-- The product of observables on disjoint opens is an observable on every open over both. -/
theorem productOf_spec {U V W : Opens M} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q : ℤ}
    {A B : QuantumSeries G} (hA : I.IsObservable U p A.family) (hB : I.IsObservable V q B.family) :
    I.IsObservable W (p + q) (I.productOf A B).family ∧
      I.IsSmallScaleProduct A.family B.family (I.productOf A B).family ∧
        I.IsObservableProduct A.family B.family (I.productOf A B).family := by
  obtain ⟨R, hR, hs, hp⟩ := hprod hU hV h p q A hA B hB
  rw [I.productOf_eq hex hwithin hR hs]
  exact ⟨hR, hs, hp⟩

/-- **The prefactorization algebra of quantum observables**, from the laws of the operations. -/
theorem exists_algebraOfOperations
    (hdiff_add : ∀ (U : Opens M) p (A : QuantumSeries G), I.IsObservable U p A.family →
      ∀ B : QuantumSeries G, I.IsObservable U p B.family →
      I.differentialOf (A + B) = I.differentialOf A + I.differentialOf B)
    (hdiff_smul : ∀ (U : Opens M) p, ∀ (c : PowerSeries ℝ) (A : QuantumSeries G),
      I.IsObservable U p A.family →
      I.differentialOf (c • A) = c • I.differentialOf A)
    (hdiff_sq : ∀ (U : Opens M) p (A : QuantumSeries G), I.IsObservable U p A.family →
      I.differentialOf (I.differentialOf A) = 0)
    (hleib : ∀ {U V : Opens M}, Disjoint U V → ∀ p q (A : QuantumSeries G),
      I.IsObservable U p A.family → ∀ B : QuantumSeries G, I.IsObservable V q B.family →
      I.differentialOf (I.productOf A B) = I.productOf (I.differentialOf A) B +
        p.negOnePow • I.productOf A (I.differentialOf B)) :
    ∃ (F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M)
      (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G),
      F.IsAlgebraOfElements e (fun (U : Opens M) p => {O | I.IsObservable U p O.family})
          (QuantumSeries.one G) I.productOf I.differentialOf ∧
        (∀ (U : Opens M) p (A : QuantumSeries G), I.IsObservable U p A.family →
          I.IsObservableDifferential A.family (I.differentialOf A).family) ∧
        ∀ (U V : Opens M), Disjoint U V → ∀ p q (A : QuantumSeries G), I.IsObservable U p A.family →
          ∀ B : QuantumSeries G, I.IsObservable V q B.family →
            I.IsObservableProduct A.family B.family (I.productOf A B).family := by
  have hd := fun (U : Opens M) p (A : QuantumSeries G) (hA : I.IsObservable U p A.family) =>
    differentialOf_spec I hK hdiff hA
  have hm : ∀ {U V W : Opens M}, U ≤ W → V ≤ W → Disjoint U V → ∀ p q (A : QuantumSeries G),
      I.IsObservable U p A.family → ∀ B : QuantumSeries G, I.IsObservable V q B.family →
      I.IsObservable W (p + q) (I.productOf A B).family ∧
        I.IsSmallScaleProduct A.family B.family (I.productOf A B).family ∧
          I.IsObservableProduct A.family B.family (I.productOf A B).family :=
    fun hU hV h p q A hA B hB => productOf_spec I hex hwithin hprod hU hV h hA hB
  have hm' : ∀ {U V : Opens M}, Disjoint U V → ∀ p q (A : QuantumSeries G),
      I.IsObservable U p A.family → ∀ B : QuantumSeries G, I.IsObservable V q B.family →
      I.IsObservable (U ⊔ V : Opens M) (p + q) (I.productOf A B).family ∧
        I.IsSmallScaleProduct A.family B.family (I.productOf A B).family :=
    fun h p q A hA B hB =>
      ⟨(hm le_sup_left le_sup_right h p q A hA B hB).1,
        (hm le_sup_left le_sup_right h p q A hA B hB).2.1⟩
  obtain ⟨F, e, he⟩ := exists_isAlgebraOfElements_of_disjoint
    (fun (U : Opens M) p => observablesSubmodule I hker U p) (QuantumSeries.one G) I.productOf
    I.differentialOf
    (fun {U W} h p A hA => hA.mono W.isOpen h)
    (I.isObservable_one (⊥ : Opens M).isOpen)
    (fun U p A hA => (hd U p A hA).1) hdiff_add hdiff_smul hdiff_sq
    (fun hU hV h p q A hA B hB => (hm hU hV h p q A hA B hB).1)
    (fun {U V} h p q A hA A' hA' B hB =>
      IsSmallScaleProduct.eq_add_left hex hwithin hker hA hA' hB (hm' h p q A hA B hB).1
        (hm' h p q A' hA' B hB).1
        (hm' h p q _ (I.isObservable_add hker hA hA') B hB).1 (hm' h p q A hA B hB).2
        (hm' h p q A' hA' B hB).2 (hm' h p q _ (I.isObservable_add hker hA hA') B hB).2)
    (fun {U V} h p q c A hA B hB =>
      IsSmallScaleProduct.eq_smul_left hex hwithin hker c hA hB (hm' h p q A hA B hB).1
        (hm' h p q _ (I.isObservable_powerSeries_smul hker c hA) B hB).1
        (hm' h p q A hA B hB).2
        (hm' h p q _ (I.isObservable_powerSeries_smul hker c hA) B hB).2)
    (fun {U V} h p q A hA B hB =>
      IsSmallScaleProduct.eq_negOnePow_smul hex hwithin hker hA hB (hm' h p q A hA B hB).1
        (add_comm q p ▸ (hm' h.symm q p B hB A hA).1) (hm' h p q A hA B hB).2
        (hm' h.symm q p B hB A hA).2)
    (fun {U U' U''} h h' h'' p q r A hA B hB C hC => by
      have hAB := hm' h p q A hA B hB
      have hBC := hm' h' q r B hB C hC
      have h₁ : Disjoint (U ⊔ U') U'' := disjoint_sup_left.2 ⟨h'', h'⟩
      have h₂ : Disjoint U (U' ⊔ U'') := disjoint_sup_right.2 ⟨h, h''⟩
      have hL := hm (W := (⊤ : Opens M)) le_top le_top h₁ _ r _ hAB.1 C hC
      have hR := hm (W := (⊤ : Opens M)) le_top le_top h₂ p _ A hA _ hBC.1
      exact IsSmallScaleProduct.assoc hex hwithin hA hB hC hAB.1 hBC.1 hL.1 hR.1 hAB.2 hL.2.1
        hBC.2 hR.2.1)
    (fun U p A hA => by
      have h := hm' (disjoint_bot_left (a := U)) 0 p _
        (I.isObservable_one (⊥ : Opens M).isOpen) A hA
      exact IsSmallScaleProduct.eq_of_one hex hwithin hA h.1 h.2)
    hleib
  exact ⟨F, e, he, fun U p A hA => (hd U p A hA).2,
    fun U V h p q A hA B hB => (hm le_sup_left le_sup_right h p q A hA B hB).2.2⟩

omit hker hex hK hwithin hdiff hprod in
/-- The modules of observables are flat and `ħ`-adically complete. -/
theorem flat_isAdicComplete {U : Set M} {p : ℤ} {N : Type*} [AddCommGroup N]
    [Module (PowerSeries ℝ) N] {e : N →ₗ[PowerSeries ℝ] QuantumSeries G}
    (he : Function.Injective e) (hrange : Set.range e = {O | I.IsObservable U p O.family})
    (hdiv : ∀ O : QuantumSeries G, I.IsObservable U p ((PowerSeries.X : PowerSeries ℝ) • O).family →
      I.IsObservable U p O.family) :
    Module.Flat (PowerSeries ℝ) N ∧
      IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries ℝ)}) N := by
  refine ⟨QuantumSeries.flat_of_injective he, QuantumSeries.isAdicComplete_of_injective he
    (fun O hO => ?_) fun f hf hstab => ?_⟩
  · rw [hrange] at hO ⊢
    exact hdiv O hO
  rw [hrange] at hf ⊢
  refine I.isObservable_of_stabilises (Os := fun N => f (N + 1)) (fun N => hf _) fun a N ha => ?_
  have : a.1 ≤ seriesRank a := le_trans (by omega) (weight_le_seriesRank a)
  exact (hstab a (N + 1) (by omega)).symm

end FurtherTheory.QuantumObservables

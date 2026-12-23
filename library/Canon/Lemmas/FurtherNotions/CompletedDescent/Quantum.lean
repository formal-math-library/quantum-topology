/-
The filtration of quantum observables by weight.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.KernelProperties
import Canon.Lemmas.FieldTheory.BV.Quantum.Stabilisation
import Canon.Lemmas.FurtherNotions.CompletedDescent.Classical

/-!
# Quantum observables are complete for their weight

The coefficient at `ħ^i` of degree `k` has weight `2 i + k`.  The linearised flow, the differential
and the products do not lower the weights, and a series that is approached coefficient by
coefficient by observables is one.

* `FurtherNotions.PrefactorizationAlgebra.isCompleteFiltration_quantumObservables`.
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace BVTheory

noncomputable section

universe u

namespace FurtherNotions.PrefactorizationAlgebra

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The lowest weights of two series in `ħ` add up in their product. -/
theorem seriesMul_eq_zero {E : FieldBundle n M} {A B : Series E}
    (hA : ∀ i m, IsDistribution (A i m)) {j k i m : ℕ} (hj : ∀ a b, 2 * a + b < j → A a b = 0)
    (hk : ∀ a b, 2 * a + b < k → B a b = 0) (h : 2 * i + m < j + k) : seriesMul A B i m = 0 := by
  rw [seriesMul, Finset.sum_apply]
  refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun p _ => ?_
  have hp := Finset.mem_antidiagonal.mp p.2
  rw [Finset.mem_antidiagonal] at hq
  rcases lt_or_ge (2 * q.1 + p.1.1) j with h' | h'
  · rw [hj _ _ h', shuffleProduct_zero_left]
    rfl
  · rw [hk _ _ (by omega), shuffleProduct_zero_right (hA _ _)]
    rfl

variable [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {k : ℕ}

/-- Multiplication by a series in `ħ` does not lower the weight. -/
theorem seriesSMul_eq_zero {O : QuantumSeries G} (h : ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → O a = 0)
    (c : PowerSeries ℝ) {a : ℕ × ℕ} (ha : 2 * a.1 + a.2 < k) : (c • O) a = 0 := by
  funext Φ s
  rw [QuantumSeries.smul_apply, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [Finset.mem_antidiagonal] at hq
  rw [PowerSeries.coeff_mk, h (q.2, a.2) (by simp only; omega)]
  exact mul_zero _

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] {S₀ : Jet T.bundle} {I : QuantisationOf G S₀}
  {U V W : Set M} {p q r : ℤ}

/-- The product of observables on disjoint opens adds the lowest weights. -/
theorem observableProduct_eq_zero {A B C : QuantumSeries G} (hA : I.IsObservable U p A.family)
    (hC : I.IsObservable W r C.family) (h : I.IsObservableProduct A.family B.family C.family)
    {j : ℕ}
    (hj : ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < j → A a = 0)
    (hk : ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → B a = 0) {a : ℕ × ℕ} (ha : 2 * a.1 + a.2 < j + k) :
    C a = 0 := by
  obtain ⟨i, m⟩ := a
  funext Φ
  obtain ⟨D, -, ⟨Ψ, hΨ⟩, h⟩ := h Φ i m
  obtain ⟨⟨P, R, hP, hR⟩, h⟩ := h Ψ hΨ
  have hlow : R i m = 0 := hR.coeff_eq_zero (N := seriesRank (0, j + k)) (fun a b hab w _ => by
    have hab' := seriesRank_lt_iff.1 hab
    simp only at hab'
    exact congrFun (seriesMul_eq_zero (hA.isDistribution Ψ)
      (fun a b h => congrFun (hj (a, b) h) Ψ) (fun a b h => congrFun (hk (a, b) h) Ψ)
      (by omega)) w) (seriesRank_lt_of_weight_lt (by simpa using ha))
  exact (hC.isDistribution Φ i m).ext_of_testKernel (observableTerms T.bundle m W r).zero_mem.1
    fun w hw => (h P hP R hR w hw).symm.trans (congrFun hlow w)

variable [BorelSpace M] [SecondCountableTopology M]

/-- The differential of observables does not lower the weight. -/
theorem observableDifferential_eq_zero {O O' : QuantumSeries G} (hO' : I.IsObservable U p O'.family)
    (hd : I.IsObservableDifferential O.family O'.family)
    (h : ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → O a = 0) {a : ℕ × ℕ} (ha : 2 * a.1 + a.2 < k) :
    O' a = 0 := by
  obtain ⟨i, m⟩ := a
  funext Φ
  obtain ⟨K, hK⟩ := exists_isRegularisedKernel Φ
  have hz : ∀ j l, 2 * j + l < k → O.family Φ j l = 0 := fun j l hj => congrFun (h (j, l) hj) Φ
  refine (hO'.isDistribution Φ i m).ext_of_testKernel
    (observableTerms T.bundle m U p).zero_mem.1 fun w hw => ?_
  rw [hd Φ K hK i m w hw, hz i m ha, regularisedBracket,
    seriesCross_eq_zero (I.isInteraction Φ) fun j l h => hz j l (h.trans ha)]
  rcases i with _ | i
  · simp [opDerivation, hbarShift]
  · simp only [hbarShift]
    rw [hz i (2 + m) (by simp only at ha; omega)]
    simp [opDerivation, bvLaplacian, contract]

/-- **Quantum observables are complete for the filtration by weight.** -/
theorem isCompleteFiltration_quantumObservables {F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M}
    {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
    {mul : QuantumSeries G → QuantumSeries G → QuantumSeries G}
    {d : QuantumSeries G → QuantumSeries G}
    (hF : F.IsAlgebraOfElements e (fun U p => {O | I.IsObservable U p O.family})
      (QuantumSeries.one G) mul d)
    (hd : ∀ (U : Opens M) (p : ℤ) (O : QuantumSeries G), I.IsObservable U p O.family →
      I.IsObservableDifferential O.family (d O).family)
    (hmul : ∀ U U' : Opens M, Disjoint U U' → ∀ p q (O : QuantumSeries G),
      I.IsObservable U p O.family →
      ∀ O' : QuantumSeries G, I.IsObservable U' q O'.family →
        I.IsObservableProduct O.family O'.family (mul O O').family) :
    IsCompleteFiltration F fun k U p => {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0} := by
  let : Module (PowerSeries ℝ) (∀ a : ℕ × ℕ, Parametrix G → Functional T.bundle a.2) :=
    inferInstanceAs (Module (PowerSeries ℝ) (QuantumSeries G))
  refine isCompleteFiltration_of_elements (α := ℕ × ℕ)
    (P := fun a : ℕ × ℕ => Parametrix G → Functional T.bundle a.2) (wt := fun a => 2 * a.1 + a.2)
    hF (fun k c O hO a ha => seriesSMul_eq_zero (G := G) hO c ha) (fun U p O hO k hk a ha => ?_)
    (fun U V hUV p q A hA B hB j k hj hk a ha => ?_)
    fun U p O hO h => I.isObservable_of_stabilises hO fun a N hN =>
      (h a N ((weight_le_seriesRank a).trans_lt hN)).symm
  · exact observableDifferential_eq_zero (hF.d_mem hO) (hd U p O hO) hk ha
  · exact observableProduct_eq_zero hA (hF.mul_mem hUV hA hB) (hmul U V hUV p q A hA B hB) hj hk ha

end FurtherNotions.PrefactorizationAlgebra

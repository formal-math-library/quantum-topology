/-
Quantum observables satisfy descent for Weiss covers with completed direct sums.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FurtherTheory.FieldTheory.QuantumObservables.Deformation
import Canon.Lemmas.FurtherNotions.CompletedDescent.ClassicalDescent
import Canon.Lemmas.FurtherNotions.CompletedDescent.Extension
import Canon.Lemmas.FurtherNotions.CompletedDescent.Quantum

/-!
# Descent for quantum observables with completed direct sums

The quantum observables without coefficients of weight below `N` are an extension of the classical
ones without coefficients of degree below `N` by `ħ` times those without coefficients of weight
below `N - 2`.  So they satisfy descent by induction on `N`, and the observables form a
factorization algebra with values in complete filtered complexes.

* `FurtherNotions.PrefactorizationAlgebra.satisfiesSeriesDescent_quantumObservables`: descent for each
  step of the filtration.
* `FurtherNotions.PrefactorizationAlgebra.satisfiesCompletedWeissDescent_quantumObservables`: descent
  with completed direct sums.
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace BVTheory BVTheory.QuantisationOf
  FurtherTheory.QuantumObservables

noncomputable section

universe u

namespace FurtherNotions.PrefactorizationAlgebra

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle} {I : QuantisationOf G S₀}
  {F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
  {mul : QuantumSeries G → QuantumSeries G → QuantumSeries G}
  {d : QuantumSeries G → QuantumSeries G}
  (hF : F.IsAlgebraOfElements e (fun (U : Opens M) p => {O | I.IsObservable U p O.family})
    (QuantumSeries.one G) mul d)
  (hd : ∀ (U : Opens M) (p : ℤ) (O : QuantumSeries G), I.IsObservable U p O.family →
    I.IsObservableDifferential O.family (d O).family)
  (hS : T.IsClassicalInteraction S₀)
include hF hd hS

/-- The quantum observables form complexes with sums. -/
theorem isSummableComplex_quantumObservables :
    SeriesDescent.IsSummableComplex (P := fun a : ℕ × ℕ => Parametrix G → Functional T.bundle a.2)
      (fun (U : Opens M) p => {O : QuantumSeries G | I.IsObservable U p O.family}) d
      fun a => Finset.range (2 * a.1 + a.2 + 1) ×ˢ Finset.range (2 * a.1 + a.2 + 1) := by
  have hP := isContractionKernel_of_difference (G := G)
  have hdep : ∀ (U : Opens M) q (x : QuantumSeries G), I.IsObservable U q x.family → ∀ a : ℕ × ℕ,
      (∀ b ∈ Finset.range (2 * a.1 + a.2 + 1) ×ˢ Finset.range (2 * a.1 + a.2 + 1), x b = 0) →
        d x a = 0 := fun U q x hx a h => observableDifferential_eq_zero (hF.d_mem hx) (hd U q x hx)
    (k := 2 * a.1 + a.2 + 1) (fun b hb => h b (Finset.mem_product.2
      ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩)) (Nat.lt_succ_self _)
  exact ⟨fun U => (descent hF hd hS U PUnit (fun _ => U)
      ⟨fun _ => le_rfl, fun _ hs => ⟨⟨⟩, hs⟩⟩).target,
    fun {_ V} h q _ hO => hO.mono V.isOpen (SetLike.coe_subset_coe.2 h), hdep,
    fun U q J x hx hfin => I.isObservable_finsum hP U.isOpen hx hfin,
    fun U q J x hx hfin => SeriesDescent.map_finsum_apply
      (T := {O : QuantumSeries G | I.IsObservable U q O.family}) (I.isObservable_zero hP U.isOpen)
      (fun _ ha _ hb => I.isObservable_add hP ha hb)
      (fun x hx hfin => I.isObservable_finsum hP U.isOpen hx hfin)
      (fun x hx y hy => hF.d_add hx hy) (hdep U q) hx hfin⟩

/-- **The quantum observables without coefficients of low weight satisfy descent.** -/
theorem satisfiesSeriesDescent_quantumObservables (N : ℕ) :
    SatisfiesSeriesDescent (P := fun a : ℕ × ℕ => Parametrix G → Functional T.bundle a.2)
      (fun (U : Opens M) p => {O : QuantumSeries G | I.IsObservable U p O.family ∧
        ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < N → O a = 0}) d := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases N with _ | N
  · have h0 : (fun (U : Opens M) p => {O : QuantumSeries G | I.IsObservable U p O.family ∧
        ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < 0 → O a = 0}) =
          fun (U : Opens M) p => {O | I.IsObservable U p O.family} :=
      funext fun U => funext fun p => Set.ext fun O => and_iff_left fun a ha =>
        absurd ha (Nat.not_lt_zero _)
    exact (congrArg (SatisfiesSeriesDescent (P := fun a : ℕ × ℕ => Parametrix G →
      Functional T.bundle a.2) · d) h0).mpr (descent hF hd hS)
  have hsum := fun N => (isSummableComplex_quantumObservables hF hd hS).truncation
    (r := fun a => 2 * a.1 + a.2 < N) fun U q x hx h0 a ha =>
      observableDifferential_eq_zero (hF.d_mem hx) (hd U q x hx) h0 ha
  have hsmul : ∀ (U : Opens M) q (x : QuantumSeries G), I.IsObservable U q x.family →
      ∀ c : PowerSeries ℝ, d (c • x) = c • d x := fun U q x hx c => by
    obtain ⟨a, rfl⟩ := (hF.range_eq U q).superset hx
    rw [← map_smul, ← hF.map_d, ← hF.map_d, map_smul, map_smul]
  obtain ⟨Fcl, ecl, hcl, -⟩ := hS.exists_isAlgebraOfElements
  let shift : QuantumSeries G →+ QuantumSeries G :=
    DistribSMul.toAddMonoidHom _ ((PowerSeries.X : PowerSeries ℝ) ^ 1)
  have hshift : ∀ (x : QuantumSeries G) (a : ℕ × ℕ), shift x (1 + a.1, a.2) = x a := fun x a =>
    QuantumSeries.X_pow_smul_add 1 a.1 a.2 x
  have hshift0 : ∀ (x : QuantumSeries G) k, shift x (0, k) = 0 := fun x k =>
    QuantumSeries.X_pow_smul_of_lt x one_pos
  refine satisfiesSeriesDescent_of_extension (shift := shift) (π := I.limitOf)
    (depShift := fun a => {(a.1 - 1, a.2)}) (depUnshift := fun a => {(1 + a.1, a.2)})
    (dep₀ := fun k => {(0, k)}) (depLift := fun a => Finset.range (2 * a.1 + a.2 + 1))
    (hsum (N + 1 - 2)) (hsum (N + 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (ih (N + 1 - 2) (by omega))
    (satisfiesSeriesDescent_classicalObservables hcl (fun _ _ _ _ hO hO' _ =>
      hS.differentialWith_congr hO.isDistribution hO'.isDistribution) (N + 1))
  · -- the classical limit
    rintro U q x ⟨hx, hx0⟩
    refine ⟨⟨(I.limitOf_spec (exists_limit I) hx).1, fun k hk =>
      I.limitOf_apply_eq_zero (exists_limit I) hx (hx0 (0, k) (by simpa using hk))⟩, ?_,
      fun y hy => I.limitOf_add (exists_limit I) hx hy.1⟩
    rw [← differentialOf_eq_of_elements hF hd hx, differentialWith_limitOf hS hx]
  · exact fun U q x hx k h => I.limitOf_apply_eq_zero (exists_limit I) hx.1
      (h (0, k) (Finset.mem_singleton_self _))
  · -- multiplication by `ħ`
    rintro U q x ⟨hx, hx0⟩
    refine ⟨⟨I.isObservable_powerSeries_smul isContractionKernel_of_difference _ hx, ?_⟩,
      hsmul U q x hx _⟩
    rintro ⟨_ | i, k⟩ ha
    · exact hshift0 x k
    · rw [add_comm i 1]
      exact (hshift x (i, k)).trans (hx0 (i, k) (by simp only at ha ⊢; omega))
  · rintro x ⟨_ | i, k⟩ h
    · exact hshift0 x k
    · rw [add_comm i 1]
      exact (hshift x (i, k)).trans (h (i, k) (by simp))
  · exact fun x a h => (hshift x a).symm.trans (h _ (Finset.mem_singleton_self _))
  · rintro U q x ⟨hx, hx0⟩
    refine ⟨fun h => ?_, fun ⟨y, _, hy⟩ => funext fun k =>
      I.limitOf_apply_eq_zero (exists_limit I) hx ((congrFun hy (0, k)).trans (hshift0 y k))⟩
    obtain ⟨y, hy, rfl⟩ := I.exists_eq_X_smul_of_limitOf_eq_zero (exists_within G) hx h
    have hy' : (PowerSeries.X : PowerSeries ℝ) • y = shift y :=
      congrArg (· • y) (pow_one (PowerSeries.X : PowerSeries ℝ)).symm
    refine ⟨y, ⟨hy, fun a ha => ?_⟩, hy'⟩
    rw [← hshift y a, ← hy']
    exact hx0 _ (by simp only; omega)
  · rintro U q o ⟨ho, ho0⟩
    obtain ⟨x, hx, hxo, h⟩ := I.exists_lift_finite (exists_limit I)
      isContractionKernel_of_difference exists_isPropagatorDifference (exists_within G)
      (exists_observable_limit I) ho
    exact ⟨x, ⟨hx, fun a ha => h a fun k hk =>
      ho0 k (by rw [Finset.mem_range] at hk; omega)⟩, hxo, h⟩

/-- **The quantum observables satisfy descent** with completed direct sums. -/
theorem satisfiesCompletedWeissDescent_quantumObservables
    (hmul : ∀ U U' : Opens M, Disjoint U U' → ∀ p q (O : QuantumSeries G),
      I.IsObservable U p O.family → ∀ O' : QuantumSeries G, I.IsObservable U' q O'.family →
        I.IsObservableProduct O.family O'.family (mul O O').family) :
    SatisfiesCompletedWeissDescent F fun k U p =>
      {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0} := by
  let : Module (PowerSeries ℝ) (∀ a : ℕ × ℕ, Parametrix G → Functional T.bundle a.2) :=
    inferInstanceAs (Module (PowerSeries ℝ) (QuantumSeries G))
  refine satisfiesCompletedWeissDescent_of_elements
    (P := fun a : ℕ × ℕ => Parametrix G → Functional T.bundle a.2) (wt := fun a => 2 * a.1 + a.2)
    (isCompleteFiltration_quantumObservables hF hd hmul) hF
    (fun k => (Finset.range k ×ˢ Finset.range k).finite_toSet.subset fun a ha => ?_)
    (satisfiesSeriesDescent_quantumObservables hF hd hS)
  have ha : 2 * a.1 + a.2 < k := ha
  exact Finset.mem_coe.2 (Finset.mem_product.2
    ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩)

end FurtherNotions.PrefactorizationAlgebra

/-- The algebra of observables of a quantisation of a theory satisfies descent with completed direct
sums. -/
theorem BVTheory.Quantisation.IsObservablesAlgebra.satisfiesCompletedWeissDescent {n : ℕ}
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {I : Quantisation G}
    {F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M}
    {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
    {mul : QuantumSeries G → QuantumSeries G → QuantumSeries G}
    {d : QuantumSeries G → QuantumSeries G} (h : I.IsObservablesAlgebra F e mul d) :
    FurtherNotions.PrefactorizationAlgebra.SatisfiesCompletedWeissDescent F fun k U p =>
      {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0} := by
  rw [I.isObservablesAlgebra_iff] at h
  exact FurtherNotions.PrefactorizationAlgebra.satisfiesCompletedWeissDescent_quantumObservables
    h.toIsAlgebraOfElements h.isObservableOperations.1 T.isClassicalInteraction
    h.isObservableOperations.2

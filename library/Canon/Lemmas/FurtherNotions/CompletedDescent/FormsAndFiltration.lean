/-
Linear forms on observables and the filtration by the order of the terms.
-/
import Canon.Lemmas.FieldTheory.BV.Convenient.Algebra
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FurtherNotions.CompletedDescent.FamilyLift
import Canon.Lemmas.FurtherNotions.CompletedDescent.LInfinityDescent
import Canon.Lemmas.FurtherNotions.CompletedDescent.QuantumDescent
import Canon.Lemmas.FurtherNotions.CompletedDescent.SmoothLimits

/-!
# Linear forms and steps of the filtration

The observables of a field theory are filtered by the order of their terms.  Each bounded linear
form on them vanishes on some step of the filtration, so limits of smooth maps for this filtration
are smooth.  The steps are cut out by linear forms, so they are convenient vector spaces.

## Main results

* `FurtherNotions.PrefactorizationAlgebra.exists_forall_eq_zero_quantumObservables`,
  `FurtherNotions.PrefactorizationAlgebra.isConvenientOn_step_quantumObservables`: the two facts for
  quantum observables.
* `FurtherNotions.PrefactorizationAlgebra.exists_forall_eq_zero_observables`,
  `FurtherNotions.PrefactorizationAlgebra.isConvenientOn_step_observables`: the same for classical
  observables.
-/

open scoped Manifold ContDiff Topology
open Filter Set TopologicalSpace PrefactorizationAlgebra BVTheory BVTheory.QuantisationOf
  FurtherTheory.QuantumObservables

noncomputable section

universe u

namespace FurtherNotions.PrefactorizationAlgebra

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]

section Quantum

variable [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle}
  {I : QuantisationOf G S₀}
  {F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
  {mul : QuantumSeries G → QuantumSeries G → QuantumSeries G}
  {d : QuantumSeries G → QuantumSeries G}
  (hF : F.IsAlgebraOfElements e (fun (U : Opens M) p => {O | I.IsObservable U p O.family})
    (QuantumSeries.one G) mul d)
include hF

/-- Each bounded linear form on quantum observables vanishes on a step of the filtration. -/
theorem exists_forall_eq_zero_quantumObservables (U : Opens M) (p : ℤ)
    {φ : (F.obj U).X p → ℝ}
    (hφ : φ ∈ {φ : (F.obj U).X p → ℝ | ∃ ψ ∈ I.observablesDual (U : Set M) p,
      φ = fun a => ψ (e U p a)}) :
    ∃ k, ∀ x ∈ {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0}, φ x = 0 := by
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  have hW := exists_within G
  have hconv := I.isConvenientOn_eval (p := p) exists_isPropagatorDifference hW U.isOpen
  obtain ⟨k, hk⟩ := SmoothLimits.exists_forall_eq_zero
    (ψ := fun q : ObservableProbe G (U : Set M) => q.eval) (φ := ψ)
    (S := fun k => {O | I.IsObservable U p O.family ∧ ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → O a = 0})
    (fun j k hjk O hO => ⟨hO.1, fun a ha => hO.2 a (ha.trans_le hjk)⟩)
    (fun k c O hO => ⟨hconv.smul_mem c O hO.1, fun a ha => by
      change c • O a = 0
      rw [hO.2 a ha, smul_zero]⟩)
    (fun q => ⟨2 * q.index.1 + q.index.2 + 1, fun O hO => by
      have h0 := hO.2 q.index (Nat.lt_succ_self _)
      simp [ObservableProbe.eval, h0]⟩)
    (fun c O hO => hψ.2.1 c O hO.1)
    fun B hB hb => hψ.2.2 B (fun O hO => (hB hO).1)
      ((I.isScalarlyBounded_eval_iff_isBoundedObservables exists_isPropagatorDifference hW U.isOpen
        fun O hO => (hB hO).1).1 hb)
  exact ⟨k, fun x hx => hk _ ⟨(hF.range_eq U p).subset ⟨x, rfl⟩, hx⟩⟩

variable (hd : ∀ (U : Opens M) (p : ℤ) (O : QuantumSeries G), I.IsObservable U p O.family →
    I.IsObservableDifferential O.family (d O).family)
  (hmul : ∀ U U' : Opens M, Disjoint U U' → ∀ p q (O : QuantumSeries G),
    I.IsObservable U p O.family → ∀ O' : QuantumSeries G, I.IsObservable U' q O'.family →
      I.IsObservableProduct O.family O'.family (mul O O').family)
  (hI : T.IsClassicalInteraction S₀)
include hd hI hmul

/-- **The steps of the filtration are convenient vector spaces** for the bounded linear forms on
quantum observables. -/
theorem isConvenientOn_step_quantumObservables (k : ℕ) (U : Opens M) (p : ℤ) :
    letI := Module.compHom ((F.obj U).X p) (algebraMap ℝ (PowerSeries ℝ))
    IsConvenientOn (fun φ : {φ : (F.obj U).X p → ℝ | ∃ ψ ∈ I.observablesDual (U : Set M) p,
      φ = fun a => ψ (e U p a)} => φ.1) {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0} := by
  let _ := Module.compHom ((F.obj U).X p) (algebraMap ℝ (PowerSeries ℝ))
  have hW := exists_within G
  have hO (x : (F.obj U).X p) : I.IsObservable U p (e U p x).family :=
    (hF.range_eq U p).subset ⟨x, rfl⟩
  obtain ⟨N, hN⟩ := (isCompleteFiltration_quantumObservables hF hd hmul).exists_submodule k U p
  refine IsConvenientOn.of_limits (@IsDifferentiableSeriesModule.toIsConvenientOn _ _ _ (_) (_) _ _
    ((differentiableValues hF hd hmul).isDifferentiableSeriesModule U p)) (subset_univ _)
    (hN ▸ N.zero_mem) (fun x hx y hy => ?_) (fun c x hx => ?_) fun x hx a _ hlim b hb => ?_
  · rw [← hN] at hx hy ⊢
    exact N.add_mem hx hy
  · rw [← hN] at hx ⊢
    exact N.smul_mem (algebraMap ℝ (PowerSeries ℝ) c) hx
  · funext Φ
    refine ((hO a).isDistribution Φ b.1 b.2).ext_testKernel
      ((observableTerms T.bundle b.2 (univ : Set M) 0).zero_mem.1)
      ((hO a).hasCompactSupportIn Φ b.1 b.2).isCompact_distSupport (by simp [distSupport_zero])
      fun w hw => ?_
    have h1 := hlim ⟨_, _, I.observableProbe_eval_mem_dual (p := p) exists_isPropagatorDifference hW
      U.isOpen (ObservableProbe.single U b Φ w hw), rfl⟩
    simp only [ObservableProbe.eval_single b Φ hw ((hO _).isDistribution Φ b.1 b.2)] at h1
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun j =>
      (congrArg (fun f : Parametrix G → Functional T.bundle b.2 => f Φ w) (hx j b hb)).symm)

end Quantum

section Classical

variable {T : LInfinityTheory n M} {F : PrefactorizationAlgebra.{u} ℝ M}
  {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] in
/-- The pairing with a section sees one coefficient, so it vanishes on a step of the filtration. -/
theorem exists_forall_eq_zero_observables (U : Opens M) (p : ℤ) {φ : (F.obj U).X p → ℝ}
    (hφ : φ ∈ {φ : (F.obj U).X p → ℝ | ∃ s, φ = fun a => observableValue (U : Set M) s (e U p a)}) :
    ∃ k, ∀ x ∈ {x | ∀ j < k, e U p x j = 0}, φ x = 0 := by
  obtain ⟨s, rfl⟩ := hφ
  exact ⟨s.degree + 1, fun x hx => observableValue_of_coeff_eq_zero (hx _ (Nat.lt_succ_self _))⟩

/-- **The steps of the filtration are convenient vector spaces** for the pairings of classical
observables with sections. -/
theorem isConvenientOn_step_observables (hF : T.IsObservablesAlgebra F e) (k : ℕ) (U : Opens M)
    (p : ℤ) :
    letI := Module.compHom ((F.obj U).X p) (algebraMap ℝ ℝ)
    IsConvenientOn (fun φ : {φ : (F.obj U).X p → ℝ | ∃ s,
      φ = fun a => observableValue (U : Set M) s (e U p a)} => φ.1) {x | ∀ j < k, e U p x j = 0} := by
  let _ := Module.compHom ((F.obj U).X p) (algebraMap ℝ ℝ)
  have hO (x : (F.obj U).X p) : IsClassicalObservable (U : Set M) p (e U p x) :=
    IsAlgebraOfElements.apply_mem hF U p x
  obtain ⟨N, hN⟩ := (satisfiesCompletedWeissDescent_observables hF).1.exists_submodule k U p
  refine IsConvenientOn.of_limits (hF.isConvenientOn U p) (subset_univ _)
    (hN ▸ N.zero_mem) (fun x hx y hy => ?_) (fun c x hx => ?_) fun x hx a _ hlim j hj => ?_
  · rw [← hN] at hx hy ⊢
    exact N.add_mem hx hy
  · rw [← hN] at hx ⊢
    exact N.smul_mem c hx
  · refine ((hO a).isDistribution j).ext_testKernel
      ((observableTerms T.bundle j (univ : Set M) 0).zero_mem.1)
      ((hO a).hasCompactSupportIn j).isCompact_distSupport (by simp [distSupport_zero])
      fun w hw => ?_
    have h1 := hlim ⟨_, ⟨j, w, hw.1.contMDiffOn⟩, rfl⟩
    simp only [observableValue_smooth U.isOpen (hO _) hw.1] at h1
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun i =>
      (congrFun (hx i j hj) w).symm)

end Classical

end FurtherNotions.PrefactorizationAlgebra

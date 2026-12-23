/-
Connections over an orbifold which is the three-sphere have no parallel sections.
-/
import Canon.Lemmas.InstantonFloer.PerturbationSpace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.Irreducible
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.SingularForms.CriticalPoints
import Canon.Lemmas.FurtherProofs.SingularForms.Variation

/-!
# Parallel sections

The connections over the orbifold of a link with an arc are singular connections, and these are
irreducible.

## Main results

* `FurtherProofs.Orbifold.IsSphere.covForm_toForm`: covariant derivatives over the orbifold.
* `FurtherProofs.Orbifold.IsSphere.eq_zero_of_covForm`: there are no parallel sections.
-/

open scoped Manifold Quaternion Topology
open Set SingularInstanton
open FurtherProofs.InstantonKnot (readForm readPair)

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {r : X → ℍ[ℝ]} {G R : Gram} {A₀ : Form}

/-- **Covariant derivatives** of sections. -/
theorem covForm_toForm {V : Set ℍ[ℝ]} (h : IsSphere V G A₀ R F r) {ξ : ℍ[ℝ] → ℍ[ℝ]}
    (hξ : SmoothOn ξ V) {f : X → ℍ[ℝ]} (hf : ∀ x, r x ∈ V → f x = ξ (r x)) (B : Form) {x : X}
    (hx : r x ∈ V) :
    F.covForm (toForm V R r F (B - A₀)) f x = readForm R r (covDeriv B ξ) x := by
  have hx' : (r ∘ proj) (lift x : Cover I X) ∈ V := by rwa [Function.comp_apply, proj_lift]
  have h1 : f ∘ proj =ᶠ[𝓝 (lift x : Cover I X)] ξ ∘ r ∘ proj := by
    filter_upwards [h.isThin.isClosed.isOpen_compl.mem_nhds (not_not.2 hx')] with y hy using
      hf _ (not_not.1 hy)
  refine PiLp.ext fun i => ?_
  have h2 : F.deriv i f x = ∑ c, R (r x) i c • covDeriv A₀ ξ c (r x) := by
    refine ((InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq (F := F.onCover.toMetricBundle)
      h1 i).trans (h.isReading.deriv_comp hξ hx' i)).trans ?_
    rw [Function.comp_apply, proj_lift]
  rw [QuaternionBundle.covForm_apply, h2, toForm_apply _ hx, hf x hx]
  simp only [readForm, Ring.lie_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, covDeriv]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Pi.sub_apply, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← smul_add]
  congr 1
  noncomm_ring

variable [I.Boundaryless] [CompactSpace (Cover I X)]

/-- **Connections** over the orbifold have no parallel sections. -/
theorem eq_zero_of_covForm {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsSphere Γ.complement G A₀ R F r) (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀)
    {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnection a) {f : X → ℍ[ℝ]} (hf : F.IsSmooth f)
    (h0 : ∀ x, (f x).re = 0) (hp : F.covForm a f = 0) : f = 0 := by
  have hB : A₀ + ofForm Γ.complement R r a ∈ configurationSpace Γ.complement G A₀ :=
    h.add_ofForm_mem ha
  have hBa : toForm Γ.complement R r F (A₀ + ofForm Γ.complement R r a - A₀) = a := by
    rw [add_sub_cancel_left, h.toForm_ofForm ha]
  have hs : (F.prod F.forms).IsSmooth fun x => WithLp.toLp 2 (f x, (0 : PiLp 2 fun _ => ℍ[ℝ])) :=
    MetricBundle.isSmooth_prod.2 ⟨hf, MetricBundle.isSmooth_zero⟩
  have hu := h.isOrbifoldSmooth_ofSection hs fun x => ⟨h0 x, fun _ => rfl⟩
  set ξ := (ofSection Γ.complement R r fun x =>
    WithLp.toLp 2 (f x, (0 : PiLp 2 fun _ => ℍ[ℝ]))).1 with hξ
  have hf1 (x : X) (hx : r x ∈ Γ.complement) : f x = ξ (r x) := by
    change f x = Γ.complement.indicator (Function.extend r (fun x => f x) 0) (r x)
    rw [indicator_of_mem hx, h.injective.extend_apply]
  have h1 {x : ℍ[ℝ]} (hx : x ∈ Γ.complement) : ξ x = 0 := by
    refine InstantonKnot.Model.eq_zero_of_parallel hA hG hB hu.1 (fun x hx => (hu.2.2.1 x hx).1)
      (fun j x hx => ?_) hx
    obtain ⟨x, rfl⟩ := h.subset_range hx
    have h2 := h.covForm_toForm hu.1 hf1 (A₀ + ofForm Γ.complement R r a) hx
    rw [hBa, hp] at h2
    have h3 := ((h.readPair_eq_zero_iff hx).1 (WithLp.ofLp_injective 2 (Prod.ext rfl h2.symm) :
      readPair R r (0, covDeriv _ ξ) x = 0)).2 j
    simpa only [covDeriv, Ring.lie_def] using h3
  have h2 := h.eq_of_eqOn hs (MetricBundle.isSmooth_zero (F := F.prod F.forms)) fun x hx => by
    rw [hf1 x hx, h1 hx]
    rfl
  exact funext fun x => congrArg WithLp.fst (congrFun h2 x)

end FurtherProofs.Orbifold.IsSphere

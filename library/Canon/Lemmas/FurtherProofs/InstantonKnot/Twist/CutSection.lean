/-
Sections of a bundle over an open set, cut off near its boundary.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.RemoveCurve

/-!
# Sections over an open set

A section of the adjoint bundle over an open set is given by a function in a frame of a lift of the
bundle.  Multiplied by a function with support in the open set it becomes a section on the whole
manifold.

## Main results

* `FurtherProofs.InstantonKnot.LiftFrame.exists_isZeroForm`: sections with a given covariant
  derivative near a closed subset.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace InstantonWeb InstantonWeb.FlatModel GaugeAnalysis GaugeAnalysis.Marking
open InstantonFloer.Closed (OrientedFrame)
open FarTopology.Excision.ParallelFrame FurtherProofs.InstantonKnot.Official

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.LiftFrame

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {B b : FrameOneForm A}

/-- **A section over an open set whose covariant derivative is `b`** gives one on the manifold with
this property on a closed subset. -/
theorem exists_isZeroForm (e : OrientedFrame o) {U : Opens M} {L : SpinLift P U}
    (σ : LiftFrame L) (hB : P.IsConnection B) (hb : P.IsOneForm b) {ξ : U → ℍ[ℝ]}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ)
    (h : InstantonFloer.Closed.covDeriv (openFrame e U) (σ.form e B) ξ = σ.read e b) {K : Set M}
    (hK : IsClosed K) (hKU : K ⊆ U) : ∃ γ, P.IsZeroForm γ ∧ ∀ i, ∀ x ∈ A.domain i,
      A.chart i x ∈ K → ∀ μ, covDeriv B γ i x μ = b i x μ := by
  classical
  obtain ⟨V, hV, hKV, hVU⟩ := normal_exists_closure_subset hK U.isOpen hKU
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) (𝓡 3) hK
    (hKV.trans (hV.subset_interior_iff.2 subset_closure))
  set f : M → ℍ[ℝ] := Function.extend Subtype.val ξ 0
  have hf (u : U) : f u = ξ u := Subtype.val_injective.extend_apply _ _ u
  let S (m : M) : End3 := skewOf (χ m • f m)
  have hS0 {m : M} (hm : m ∉ closure V) : S m = 0 := by
    show skewOf (χ m • f m) = 0
    rw [hχ0 m hm, zero_smul, map_zero]
  let γ : FrameZeroForm A := fun i => (A.domain i).indicator fun x =>
    σ.turn i x * S (A.chart i x) * star (σ.turn i x)
  have hγ : ∀ {i x}, x ∈ A.domain i → γ i x = σ.turn i x * S (A.chart i x) * star (σ.turn i x) :=
    fun hx => indicator_of_mem hx _
  refine ⟨γ, ⟨fun i x hx => ?_, fun i x hx => indicator_of_notMem hx _, fun i x => ?_,
    fun i j W ψ hl r hr _ => ?_⟩, fun i x hx hxK μ => ?_⟩
  · have h1 : γ i =ᶠ[𝓝[A.domain i] x] fun x => σ.turn i x * S (A.chart i x) * star (σ.turn i x) :=
      eventually_of_mem self_mem_nhdsWithin fun r hr => hγ hr
    refine ContDiffWithinAt.congr_of_eventuallyEq (ContDiffAt.contDiffWithinAt ?_) h1 (hγ hx)
    by_cases hU : A.chart i x ∈ U
    · have h2 := σ.contDiffAt_turn hx hU
      have h3 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f (A.chart i x) :=
        contMDiffAt_subtype_iff.1 ((hξ.congr hf) ⟨_, hU⟩)
      have h4 := ((χ.contMDiff.contMDiffAt.smul h3).comp x
        (A.contMDiffAt_chart i _ hx (isRegularPoint_of_mem hx).2)).contDiffAt
      exact (h2.mul (skewOf.contDiff.contDiffAt.comp x h4)).mul
        ((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.contDiffAt.comp x h2)
    · have h2 : ∀ᶠ r in 𝓝 x, A.chart i r ∉ closure V :=
        ((A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hx)).eventually
          (isClosed_closure.isOpen_compl.mem_nhds fun h => hU (hVU h))
      refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq (h2.mono fun r hr => ?_)
      beta_reduce
      rw [hS0 hr, mul_zero, zero_mul]
  · by_cases hx : x ∈ A.domain i
    · rw [hγ hx, star_mul, star_mul, star_star, star_skewOf, neg_mul, mul_neg, mul_assoc]
    · rw [show γ i x = 0 from indicator_of_notMem hx _, star_zero_end3, neg_zero]
  · have h1 := (hl.2.2.2.2 r hr).symm
    rw [hγ (hl.2.1 hr), hγ (hl.2.2.1 hr), ← h1]
    by_cases hU : A.chart i r ∈ U
    · obtain ⟨q, hq⟩ := exists_lifts (P.isRotation i j r (ψ r) (isRegularPoint_of_mem (hl.2.1 hr))
        (isRegularPoint_of_mem (hl.2.2.1 hr)) h1)
      rw [← σ.transition_mul_turn (hl.2.1 hr) (hl.2.2.1 hr) h1 hU, star_mul]
      simp only [mul_assoc, star_mul_self_of_lifts hq, mul_one]
    · rw [hS0 fun h => hU (hVU h)]
      simp only [mul_zero, zero_mul]
  · have hU := hKU hxK
    obtain ⟨hd, hd'⟩ := fderiv_comp_chart e hξ hf hx hU
    have h1 := pderiv_turned e σ hB hB hx hU (S := fun r => skewOf (f (A.chart i r)))
      (skewOf.differentiableAt.comp x hd) (β := fun a => skewOf (σ.read e b a ⟨_, hU⟩))
      (fun a => by
        have h1 := congrFun (congrFun h a) ⟨_, hU⟩
        rw [InstantonFloer.Closed.covDeriv, ← eq_sub_iff_add_eq, ← hd' a, ← hf ⟨_, hU⟩] at h1
        refine (congrArg (fun T : Coord 3 →L[ℝ] End3 => T _)
          (skewOf.hasFDerivAt.comp x hd.hasFDerivAt).fderiv).trans ?_
        rw [ContinuousLinearMap.comp_apply, h1, map_sub, skewOf_lie]
        abel) (fun a => σ.turn_mul_skewOf_read e hb hx hU a) μ
    have h2 : ∀ᶠ r in 𝓝 x, γ i r = σ.turn i r * skewOf (f (A.chart i r)) * star (σ.turn i r) := by
      have hi := (A.isOpen_domain i).mem_nhds hx
      filter_upwards [hi, ((A.continuousOn_chart i).continuousAt hi).eventually
        (hχ1.filter_mono (nhds_le_nhdsSet hxK))] with r hr hr'
      rw [hγ hr]
      show σ.turn i r * skewOf (χ (A.chart i r) • f (A.chart i r)) * _ = _
      rw [hr', one_smul]
    rw [covDeriv, pderiv_congr h2, h1, h2.self_of_nhds]
    abel

end FurtherProofs.InstantonKnot.LiftFrame

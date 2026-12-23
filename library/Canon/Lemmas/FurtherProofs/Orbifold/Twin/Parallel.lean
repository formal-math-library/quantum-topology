/-
Parallel functions over a part of a manifold.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.SeparatingTrace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.OpenCurve
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.FlatPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Traces

/-!
# Parallel functions over a part of a manifold

The transports of a connection round the loops in a connected open set span all quaternions, or they
commute with an imaginary quaternion, and then the connection has a parallel function there.

## Main results

* `FurtherProofs.Orbifold.exists_parallel_of_span_ne_top`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set TopologicalSpace InstantonFloer.Closed FarTopology.InstantonClosed
open FurtherProofs.InstantonKnot (frameSpeed_openFrame openFrame)

noncomputable section

namespace FurtherProofs.Orbifold

/-- Quaternions which contain all products span all quaternions, or they commute with an imaginary
quaternion. -/
private theorem exists_commute {S : Set ℍ[ℝ]} (h1 : 1 ∈ S) (hmul : ∀ p ∈ S, ∀ q ∈ S, p * q ∈ S)
    (hS : Submodule.span ℝ S ≠ ⊤) :
    ∃ u : ℍ[ℝ], u ≠ 0 ∧ u.re = 0 ∧ ∀ q ∈ S, Commute u q := by
  have h2 : ∀ p ∈ S, ∀ q ∈ S, Commute p q := by
    by_contra! h
    obtain ⟨a, ha, b, hb, hab⟩ := h
    refine hS (Submodule.orthogonal_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2 fun p hp => ?_))
    have h3 (s : ℍ[ℝ]) (hs : s ∈ S) : (star p * s).re = ((0 : ℍ[ℝ]) * s).re := by
      have h4 : ⟪s, p⟫ = 0 := (Submodule.mem_orthogonal _ p).1 hp s (Submodule.subset_span hs)
      rw [Quaternion.inner_def, Quaternion.re_mul] at h4
      rw [zero_mul, Quaternion.re_zero, Quaternion.re_mul]
      linarith
    have h4 := eq_of_re_mul_eq hab (by simpa using h3 1 h1) (h3 a ha) (h3 b hb)
      (h3 _ (hmul a ha b hb))
    exact star_eq_zero.1 h4
  by_cases h3 : ∃ s ∈ S, s.im ≠ 0
  · obtain ⟨s, hs, h0⟩ := h3
    refine ⟨s.im, h0, rfl, fun q hq => ?_⟩
    rw [← Quaternion.sub_re_self]
    exact (h2 s hs q hq).sub_left (Quaternion.coe_commutes s.re q)
  · push Not at h3
    refine ⟨⟨0, 1, 0, 0⟩, fun h => one_ne_zero (congrArg (fun q : ℍ[ℝ] => q.imI) h), rfl,
      fun q hq => ?_⟩
    rw [← Quaternion.re_add_im q, h3 q hq, add_zero]
    exact (Quaternion.coe_commutes q.re _).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {A : Form M}
  (hA : IsConnection A) {R : Set M} (hR : IsOpen R) (hR' : IsPreconnected R) {x : M} (hx : x ∈ R)
include hA hR hR' hx

/-- A quaternion which commutes with the transports round the loops in a part is the value of a
parallel function there. -/
private theorem exists_parallel {u : ℍ[ℝ]} (hu : u.re = 0)
    (h : ∀ q ∈ loopTransports e A R x, Commute u q) :
    ∃ ξ : M → ℍ[ℝ], ξ x = u ∧ (∀ y, (ξ y).re = 0) ∧
      ∀ y ∈ R, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ y ∧ ∀ i, covDeriv e A ξ i y = 0 := by
  let Y : Opens M := ⟨R, hR⟩
  have : PreconnectedSpace Y := Subtype.preconnectedSpace hR'
  let B : Form Y := fun i y => A i y
  have hB : IsConnection B := fun i => ⟨(hA i).1.comp contMDiff_subtype_val, fun y => (hA i).2 y⟩
  obtain ⟨ξ, hξ, hξ0, hξx, hd⟩ := exists_covDeriv_eq_neg (openFrame e Y) (b := 0) hB
    (fun _ => ⟨contMDiff_const, fun _ => rfl⟩) ⟨x, hx⟩ hu fun c hc => by
      have h1 : alongCurve e A (fun τ => (c τ : M)) = alongCurve (openFrame e Y) B c :=
        funext fun τ => by
          rw [alongCurve_eq_frameSpeed, alongCurve_eq_frameSpeed, frameSpeed_openFrame e hc.1]
      have h2 : Commute u (curveTransport (openFrame e Y) B c 1) := by
        rw [curveTransport, ← h1]
        exact h _ ⟨_, ⟨contMDiff_subtype_val.comp hc.1, fun τ hτ => congrArg _ (hc.2.1 τ hτ),
          fun τ hτ => congrArg _ (hc.2.2 τ hτ)⟩, range_subset_iff.2 fun τ => (c τ).2, rfl⟩
      have h3 (τ : ℝ) : alongCurve (openFrame e Y) 0 c τ = 0 := by
        rw [alongCurve_eq_frameSpeed]
        exact Finset.sum_eq_zero fun i _ => smul_zero _
      rw [mul_assoc, h2.eq, ← mul_assoc, (star_mul_curveTransport _ hc.1 hB 1).1, one_mul, sub_self]
      simp [curveVariation, h3]
  have h1 (y : Y) : Function.extend Subtype.val ξ 0 (y : M) = ξ y :=
    Subtype.val_injective.extend_apply _ _ y
  refine ⟨Function.extend Subtype.val ξ 0, (h1 ⟨x, hx⟩).trans hξx, fun y => ?_, fun y hy => ?_⟩
  · by_cases hy : y ∈ R
    · exact (congrArg _ (h1 ⟨y, hy⟩)).trans (hξ0 _)
    · rw [Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => hy (hz ▸ z.2)]
      rfl
  · lift y to Y using hy
    have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (Function.extend Subtype.val ξ 0) (y : M) :=
      contMDiffAt_subtype_iff.1 ((hξ y).congr_of_eventuallyEq (.of_forall h1))
    have h3 := mfderiv_comp y (h2.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    rw [Manifold.mfderiv_opens_subtype_val] at h3
    have h4 : Function.extend Subtype.val ξ 0 ∘ (Subtype.val : Y → M) = ξ := funext h1
    rw [neg_zero] at hd
    refine ⟨h2, fun i => Eq.trans ?_ (congrFun (congrFun hd i) y)⟩
    refine congrArg₂ (· + ·) ?_ (congrArg (⁅A i y, ·⁆) (h1 y))
    exact (DFunLike.congr_fun h3 (e.toFun i y)).symm.trans
      (congrArg ((openFrame e Y).deriv i · y) h4)

/-- **Transports which do not span all quaternions** leave a parallel function. -/
theorem exists_parallel_of_span_ne_top (h : Submodule.span ℝ (loopTransports e A R x) ≠ ⊤) :
    ∃ ξ : M → ℍ[ℝ], ξ x ≠ 0 ∧ (∀ y, (ξ y).re = 0) ∧
      ∀ y ∈ R, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ y ∧ ∀ i, covDeriv e A ξ i y = 0 := by
  have h1 : curveTransport e A (fun _ => x) 1 = 1 := by
    have h2 := curveTransport_comp e (c := fun _ => x) contMDiff_const hA (ψ := fun _ => 0)
      contDiff_const 1
    rwa [curveTransport_zero e contMDiff_const hA, one_mul, star_one] at h2
  obtain ⟨u, hu, hu0, huR⟩ := exists_commute (S := loopTransports e A R x)
    ⟨_, isFlatPath_const x, range_subset_iff.2 fun _ => hx, h1⟩ (by
      rintro _ ⟨c, hc, hcR, rfl⟩ _ ⟨c', hc', hcR', rfl⟩
      obtain ⟨w, hw, hwR, hwT⟩ := exists_trans_subset e hc' hc
      exact ⟨w, hw, hwR.trans (union_subset hcR' hcR), (hwT A A hA hA).1⟩) h
  obtain ⟨ξ, hξ, h⟩ := exists_parallel e hA hR hR' hx hu0 huR
  exact ⟨ξ, hξ.trans_ne hu, h⟩

end FurtherProofs.Orbifold

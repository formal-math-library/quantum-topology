/-
The propagator in dimension one without residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.FixedForms
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.HomotopyKernel
import Canon.Lemmas.Manifold.CompactCutoff
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Existence

/-!
# The propagator in dimension one without residual fields

## Main results

* `FurtherTheorems.BVBFVGluing.propagator_eq_of_subsingleton`: it is unique.
-/

open Function Module Set
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {P : PolarisedManifold 0}

/-- Without classes relative to one part there are none relative to the other. -/
theorem subsingleton_cohomologyB (hP : ∀ k, Subsingleton (P.cohomologyA k)) (k : ℕ) :
    Subsingleton (P.cohomologyB k) := by
  obtain ⟨g⟩ := nonempty_gaugeFixing P
  obtain ⟨c⟩ := nonempty_residualBases g
  by_cases hk : k < 0 + 2
  · obtain ⟨p, hp, rfl⟩ : ∃ p, p < 0 + 2 ∧ k = 0 + 1 - p := ⟨0 + 1 - k, by omega, by omega⟩
    have := hP p
    have h0 : IsEmpty (Fin (c.rank ⟨p, hp⟩)) := ⟨fun i =>
      (c.basisA ⟨p, hp⟩).ne_zero i (Subsingleton.elim _ _)⟩
    exact ⟨fun x y => (c.basisB ⟨p, hp⟩).repr.injective (Subsingleton.elim _ _)⟩
  · exact ⟨fun x y => (P.cohomologyB_eq_zero (by omega) x).trans
      (P.cohomologyB_eq_zero (by omega) y).symm⟩

/-- **The propagator is unique** on a manifold of dimension one without residual fields. -/
theorem propagator_eq_of_subsingleton (hP : ∀ k, Subsingleton (P.cohomologyA k))
    (g g' : GaugeFixing P) {z : P.M × P.M} (hz : z.1 ≠ z.2) :
    g'.propagator z = g.propagator z := by
  have hPB := subsingleton_cohomologyB hP
  have hA : g.repA = g'.repA := funext fun k => LinearMap.ext fun x => by
    rw [(hP k).elim x 0, map_zero, map_zero]
  have hB : g.repB = g'.repB := funext fun k => LinearMap.ext fun x => by
    rw [(hPB k).elim x 0, map_zero, map_zero]
  set II := (𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hz
  -- a smooth form that agrees near the pair
  obtain ⟨f, hf, -, hfO, hf1, -⟩ := exists_contMDiff_eq_one_nhdsSet II
    (isCompact_singleton (x := z)) (hU.prod hV) (singleton_subset_iff.2 ⟨hxU, hyV⟩)
  have hne : ∀ w ∈ U ×ˢ V, w.1 ≠ w.2 := fun w hw h => disjoint_left.1 hUV hw.1 (h ▸ hw.2)
  have hcut : ∀ g : GaugeFixing P, IsSmoothForm II fun w => f w • g.propagator w := fun g =>
    IsSmoothFormOn.isSmoothForm (IsSmoothFormOn.fun_smul (U := U ×ˢ V)
      (fun w hw => g.isPropagator.1.contDiffWithinAt w (hne w hw.2)) hf hfO)
  have hf1' : ∀ᶠ w in 𝓝 z, f w = 1 := eventually_nhdsSet_iff_forall.1 hf1 z rfl
  obtain ⟨U', hU', V', hV', hUV'⟩ := mem_nhds_prod_iff.1 hf1'
  set ζ : P.PairForm 0 := (fun w => f w • g'.propagator w) - fun w => f w • g.propagator w
  have hζ : IsSmoothForm II ζ := (smoothForms II (P.M × P.M) 0).sub_mem (hcut g') (hcut g)
  have h0 : ζ (z.1, z.2) = 0 := by
    refine apply_eq_zero_of_forall_pairing_pullback P.orientation P.orientation hζ
      (f := id) contMDiff_id Topology.IsInducing.id (g := id) contMDiff_id Topology.IsInducing.id
      (by rw [mfderiv_id]; exact injective_id) (by rw [mfderiv_id]; exact injective_id) hU' hV'
      fun p q hpq u v hu hv huU hvV => ?_
    rw [pullback_id, pullback_id]
    have hdim : p + q = 2 := by simpa using hpq
    by_cases hp : p = 1
    swap
    · refine pairing_externalWedge_eq_zero_of_forall fun x y => ?_
      rcases lt_or_gt_of_ne hp with h | h
      · exact .inr (.inr (congrFun (eq_zero_of_finrank_lt (I := 𝓡∂ (0 + 1))
          (by rw [finrank_euclideanSpace_fin]; omega) v) y))
      · exact .inr (.inl (congrFun (eq_zero_of_finrank_lt (I := 𝓡∂ (0 + 1))
          (by rw [finrank_euclideanSpace_fin]; omega) u) x))
    subst hp
    obtain rfl : q = 1 := by omega
    have hrel : ∀ (s : Set P.N) {w : P.PointForm 1}, IsSmoothForm (𝓡∂ (0 + 1)) w →
        w ∈ relativeForms (𝓡∂ (0 + 1)) P.M (𝓡 0) P.incl s 1 := fun s w hw => ⟨hw, fun y _ =>
      congrFun (eq_zero_of_finrank_lt (I := 𝓡 0) (by rw [finrank_euclideanSpace_fin]; omega)
        (pullback (𝓡 0) (𝓡∂ (0 + 1)) P.incl w)) y⟩
    let u' : P.closedB 1 := ⟨⟨u, hrel _ hu⟩, LinearMap.mem_ker.2
      (eq_zero_of_finrank_lt (I := 𝓡∂ (0 + 1)) (by rw [finrank_euclideanSpace_fin]; omega) _)⟩
    obtain ⟨b, hb⟩ : u ∈ relativeExactForms (𝓡∂ (0 + 1)) P.M (𝓡 0) P.incl P.bPart 1 :=
      (Submodule.Quotient.mk_eq_zero _ (x := u')).1 ((hPB 1).elim (P.classB 1 u') 0)
    have key := (GaugeFixing.kernelPairing_eq_of_dim_one hA hB (p := 1) (q := 0) rfl b.2
      (hrel _ hv)).1
    have hb' : Manifold.extDeriv (𝓡∂ (0 + 1)) b.1 = u := hb
    have hpair : ∀ g : GaugeFixing P, kernelPairing P g.propagator (Manifold.extDeriv _ b.1) v =
        (-1) ^ ((0 + 1) * 0) * (pairing (P.orientation.prod P.orientation)
          (fun w => f w • g.propagator w) (externalWedge u v) : ℂ) := fun g => by
      rw [hb', ← kernelPairing_eq_pairing (hcut g) hu hv]
      refine kernelPairing_congr_kernel fun x y _ _ _ hx hy => ?_
      have h1 : f (x, y) = 1 :=
        hUV' ⟨not_not.1 fun h => hx (huU x h), not_not.1 fun h => hy (hvV y h)⟩
      rw [h1, one_smul]
    rw [hpair, hpair] at key
    have key' := Complex.ofReal_injective (mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) key)
    rw [pairing_sub_left (P₁ := unrestricted) (P₂ := unrestricted) _ (by simp) isOpen_univ
      (IsSmoothForm.mem_smoothFormsOn_unrestricted (hcut g') _)
      (IsSmoothForm.mem_smoothFormsOn_unrestricted (hcut g) _)
      ⟨IsSmoothForm.mem_smoothFormsOn_unrestricted (isSmoothForm_externalWedge hu hv) _, univ,
        isCompact_univ, subset_rfl, fun z hz => absurd (mem_univ z) hz⟩, key', sub_self]
  have h1 := hf1'.self_of_nhds
  have h2 : f z • g'.propagator z - f z • g.propagator z = 0 := h0
  rwa [h1, one_smul, one_smul, sub_eq_zero] at h2

end FurtherTheorems.BVBFVGluing

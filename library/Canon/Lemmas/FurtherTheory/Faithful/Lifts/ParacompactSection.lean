/-
Global sections of flat bundles over paracompact spaces given by local sections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.FlatSection
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.ShrinkingLemma

/-!
# Sections of flat bundles over paracompact spaces

## Main results

* `FurtherTheory.Faithful.exists_uniform_choice`: in a paracompact space with an open set around
  every point one of these sets can be chosen for every point such that it contains a neighbourhood
  of a given point when the point is close to this.
* `FurtherTheory.Faithful.exists_flatSection_of_paracompactSpace`: local sections of a flat bundle
  over a paracompact space whose flat bundles are trivial give a global one.
-/

open Filter Set Topology

namespace FurtherTheory.Faithful

variable {X A : Type*} [TopologicalSpace X] [CommGroup A] [ParacompactSpace X] [T2Space X]
  {O : X → Set X}

omit [CommGroup A] in
/-- **A uniform choice** of the sets of an open cover. -/
theorem exists_uniform_choice (hO : ∀ x, IsOpen (O x)) (hxO : ∀ x, x ∈ O x) :
    ∃ m : X → X, ∀ x, ∃ N ∈ 𝓝 x, ∀ p ∈ N, N ⊆ O (m p) := by
  obtain ⟨v, hv, hvX, hvf, hvO⟩ := precise_refinement O hO
    (iUnion_eq_univ_iff.2 fun x => ⟨x, hxO x⟩)
  obtain ⟨w, hwX, -, hwv⟩ := exists_iUnion_eq_closure_subset hv hvf.point_finite hvX
  choose m hm using iUnion_eq_univ_iff.1 hwX
  refine ⟨m, fun x => ⟨_, inter_mem
    ((hvf.subset hwv).eventually_subset (fun _ => isClosed_closure) x)
    ((biInter_mem (hvf.point_finite x)).2 fun i hi => (hv i).mem_nhds hi), fun p hp q hq =>
      hvO _ (mem_iInter₂.1 hq.2 _ (hwv _ (hp.1 (subset_closure (hm p)))))⟩⟩

/-- **Local sections of a flat bundle** over an acyclic paracompact space, given by functions with
locally constant quotients, have a global section of the same kind. -/
theorem exists_flatSection_of_paracompactSpace [LocallyConnectedSpace X]
    (hX : IsFlatAcyclic A (univ : Set X)) {β : X → X → A} (hO : ∀ x, IsOpen (O x))
    (hxO : ∀ x, x ∈ O x)
    (hβ : ∀ x y, ∀ p ∈ O x ∩ O y, ∀ᶠ q in 𝓝 p, β x q / β y q = β x p / β y p) :
    ∃ b : X → A, ∀ x, ∀ p ∈ O x, ∀ᶠ q in 𝓝 p, b q / β x q = b p / β x p := by
  obtain ⟨m, hm⟩ := exists_uniform_choice hO hxO
  have hmO : ∀ p, p ∈ O (m p) := fun p =>
    let ⟨_, hN, h⟩ := hm p
    h p (mem_of_mem_nhds hN) (mem_of_mem_nhds hN)
  -- near every point the transport is that of one local section
  have key : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ p ∈ N, ∀ q ∈ N,
      (β (m p) p)⁻¹ * β (m p) q = (β (m x) p)⁻¹ * β (m x) q := fun x => by
    obtain ⟨N', hN', h⟩ := hm x
    obtain ⟨N, hN, hNo, hxN, hNc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
      inferInstance x _ hN'
    have hsub : ∀ p ∈ N, N ⊆ O (m p) := fun p hp => hN.trans (h p (hN hp))
    refine ⟨N, hNo.mem_nhds hxN, fun p hp q hq => ?_⟩
    have h := eq_of_isPreconnected hNc.isPreconnected (φ := fun q => β (m p) q / β (m x) q)
      (fun y hy => ⟨_, mem_nhdsWithin_of_mem_nhds
        (hβ (m p) (m x) y ⟨hsub p hp hy, hsub x hxN hy⟩), fun q hq => hq⟩) hp hq
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← div_eq_iff_eq_mul, ← div_eq_mul_inv]
    simpa using h.symm
  obtain ⟨b, hb⟩ := hX (fun p q => (β (m p) p)⁻¹ * β (m p) q) fun x _ => by
    obtain ⟨N, hN, h⟩ := key x
    refine ⟨N, mem_nhdsWithin_of_mem_nhds hN, fun p hp q hq r hr => ?_⟩
    simp only [h p hp q hq, h q hq r hr, h p hp r hr]
    rw [mul_assoc, mul_inv_cancel_left]
  refine ⟨b, fun x p hp => ?_⟩
  obtain ⟨N, hN, hNb⟩ := hb p (mem_univ p)
  rw [nhdsWithin_univ] at hN
  filter_upwards [hN, hβ (m p) x p ⟨hmO p, hp⟩] with q hq hq'
  rw [← hNb p (mem_of_mem_nhds hN) q hq, mul_div_assoc, mul_div_assoc, hq', ← mul_div_assoc,
    ← mul_div_assoc, inv_mul_cancel, mul_one]

end FurtherTheory.Faithful

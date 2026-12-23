/-
Flat bundles over quotients, and global sections of flat bundles given by local sections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Cocycle
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
# Sections of flat bundles

## Main results

* `FurtherTheory.Faithful.IsFlatAcyclic.of_isOpenMap`: flat bundles over the quotient of a space by
  an open map with preconnected fibres are trivial when those over the space are.
* `FurtherTheory.Faithful.exists_flatSection`: local sections of a flat bundle over a compact space
  whose flat bundles are trivial give a global one.
-/

open Set Topology Filter
open scoped Uniformity

namespace FurtherTheory.Faithful

variable {X Y A : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CommGroup A]

omit [CommGroup A] in
/-- A function that is constant near every point of a preconnected set is constant on it. -/
theorem eq_of_isPreconnected {U : Set X} (hU : IsPreconnected U) {φ : X → A}
    (hφ : ∀ x ∈ U, ∃ O ∈ 𝓝[U] x, ∀ p ∈ O, φ p = φ x) {p q : X} (hp : p ∈ U) (hq : q ∈ U) :
    φ p = φ q := by
  have := isPreconnected_iff_preconnectedSpace.1 hU
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun p : U => φ p)
    ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_) ⟨p, hp⟩ ⟨q, hq⟩
  obtain ⟨O, hO, h⟩ := hφ x x.2
  rw [nhdsWithin_eq_map_subtype_coe x.2, mem_map] at hO
  exact Filter.mem_of_superset hO fun p hp => h _ hp

/-- The quotient of an acyclic space by an open map with preconnected fibres is acyclic. -/
theorem IsFlatAcyclic.of_isOpenMap (hX : IsFlatAcyclic A (univ : Set X)) {π : X → Y}
    (hπ : Continuous π) (ho : IsOpenMap π) (hs : Function.Surjective π)
    (hf : ∀ y, IsPreconnected (π ⁻¹' {y})) : IsFlatAcyclic A (univ : Set Y) := by
  intro c hc
  obtain ⟨b, hb⟩ := hX _ (hc.comp hπ.continuousOn (mapsTo_univ _ _))
  have hfib : ∀ p q, π p = π q → b p = b q := fun p q hpq => by
    refine eq_of_isPreconnected (hf (π p)) (fun x hx => ?_) rfl hpq.symm
    obtain ⟨N, hN, h⟩ := hb x (mem_univ x)
    rw [nhdsWithin_univ] at hN
    refine ⟨N ∩ π ⁻¹' {π p}, inter_mem (mem_nhdsWithin_of_mem_nhds hN) self_mem_nhdsWithin,
      fun q hq => ?_⟩
    have h1 : b x * c (π x) (π q) = b q := h x (mem_of_mem_nhds hN) q hq.1
    rwa [show π x = π q from hx.trans hq.2.symm, hc.self (mem_univ _), mul_one, eq_comm] at h1
  refine ⟨fun y => b (Function.surjInv hs y), fun y _ => ?_⟩
  obtain ⟨N, hN, h⟩ := hb (Function.surjInv hs y) (mem_univ _)
  rw [nhdsWithin_univ] at hN ⊢
  refine ⟨π '' N, ?_, ?_⟩
  · simpa only [Function.surjInv_eq] using ho.image_mem_nhds hN
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    simp only [hfib _ p (Function.surjInv_eq hs _), hfib _ q (Function.surjInv_eq hs _),
      h p hp q hq]

/-- Local sections of a flat bundle over an acyclic compact space, given by functions with locally
constant quotients, have a global section of the same kind. -/
theorem exists_flatSection [CompactSpace X] [T2Space X]
    [LocallyConnectedSpace X] (hX : IsFlatAcyclic A (univ : Set X)) {O : X → Set X} {β : X → X → A}
    (hO : ∀ x, IsOpen (O x)) (hxO : ∀ x, x ∈ O x)
    (hβ : ∀ x y, ∀ p ∈ O x ∩ O y, ∀ᶠ q in 𝓝 p, β x q / β y q = β x p / β y p) :
    ∃ b : X → A, ∀ x, ∀ p ∈ O x, ∀ᶠ q in 𝓝 p, b q / β x q = b p / β x p := by
  let _ : UniformSpace X := uniformSpaceOfCompactR1
  obtain ⟨V, hV, hVO⟩ := lebesgue_number_lemma isCompact_univ hO fun x _ =>
    mem_iUnion.2 ⟨x, hxO x⟩
  choose! m hm using hVO
  obtain ⟨W, hW, hWs, hWV⟩ := comp_symm_of_uniformity hV
  have hmO : ∀ p, p ∈ O (m p) := fun p => hm p (mem_univ p) (UniformSpace.mem_ball_self p hV)
  -- near every point the transport is that of one local section
  have key : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ p ∈ N, ∀ q ∈ N,
      (β (m p) p)⁻¹ * β (m p) q = (β (m x) p)⁻¹ * β (m x) q := by
    intro x
    obtain ⟨N, hNW, hNo, hxN, hNc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
      inferInstance x _ (UniformSpace.ball_mem_nhds x hW)
    have hsub : ∀ p ∈ N, N ⊆ O (m p) := fun p hp q hq => hm p (mem_univ p)
      (hWV (SetRel.mem_comp.2 ⟨x, hWs (hNW hp), hNW hq⟩))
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

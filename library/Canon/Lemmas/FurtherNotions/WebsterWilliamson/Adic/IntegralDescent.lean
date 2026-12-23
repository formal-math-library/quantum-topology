import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Topology.Sober

/-!
# Generic properties along integral extensions

A property of the generic parts of all irreducible closed subsets upstairs in an integral extension
holds, locally upstairs, over a generic part of every irreducible closed subset downstairs.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_isOpen_of_isClosedMap`: the descent for a closed map without
  specialisations in its fibres.
* `FurtherNotions.WebsterWilliamson.exists_isOpen_comap`: the descent for an integral extension.
-/

open TopologicalSpace

namespace FurtherNotions.WebsterWilliamson

/-- Let a closed map have no specialisations in its fibres. If a property, inherited by smaller
parts, holds generically on every irreducible closed subset upstairs, it holds locally upstairs over
a generic part of the closure of every point downstairs. -/
theorem exists_isOpen_of_isClosedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NoetherianSpace X] [QuasiSober X] {φ : X → Y} (hφ : Continuous φ) (hφ' : IsClosedMap φ)
    (hs : ∀ x y, x ⤳ y → φ y ⤳ φ x → y ⤳ x) {Z : Set Y} {η : Y} (hη : IsGenericPoint η Z)
    {q : Set X → Prop}
    (hq : ∀ C, IsClosed C → IsIrreducible C → ∃ U, IsOpen U ∧ (C ∩ U).Nonempty ∧ q (C ∩ U))
    (hm : ∀ D D', D' ⊆ D → q D → q D') :
    ∃ W, IsOpen W ∧ (Z ∩ W).Nonempty ∧ ∀ x, φ x ∈ Z ∩ W →
      ∃ O, IsOpen O ∧ x ∈ O ∧ q (φ ⁻¹' (Z ∩ W) ∩ O) := by
  let O : Set X := ⋃₀ {U | IsOpen U ∧ q (φ ⁻¹' Z ∩ U)}
  have hO : IsOpen O := isOpen_sUnion fun U hU ↦ hU.1
  have hZ : IsClosed (φ ⁻¹' Z) := hη.isClosed.preimage hφ
  refine ⟨(φ '' (φ ⁻¹' Z \ O))ᶜ, (hφ' _ (hZ.sdiff hO)).isOpen_compl, ⟨η, hη.mem, ?_⟩,
    fun x hx ↦ ?_⟩
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    obtain ⟨S, hS, hSc, hSi, h⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
    obtain ⟨U, hU, ⟨y, hy, hyU⟩, hqU⟩ := hq (closure {x}) isClosed_closure
      isIrreducible_singleton.closure
    have hV : IsClosed (⋃₀ {t ∈ S | x ∉ t}) := by
      rw [Set.sUnion_eq_biUnion]
      exact (hS.subset (Set.sep_subset _ _)).isClosed_biUnion fun t ht ↦ hSc t ht.1
    refine hx' ⟨(⋃₀ {t ∈ S | x ∉ t})ᶜ ∩ U, ⟨hV.isOpen_compl.inter hU,
      hm (closure {x} ∩ U) _ (fun z hz ↦ ⟨?_, hz.2.2⟩) hqU⟩, fun ⟨t, ht, hxt⟩ ↦ ht.2 hxt,
      (specializes_iff_mem_closure.2 hy).mem_open hU hyU⟩
    obtain ⟨t, ht, hzt⟩ := h.subset hz.1
    have hxt : x ∈ t := by
      by_contra hxt
      exact hz.2.1 ⟨t, ⟨ht, hxt⟩, hzt⟩
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober (hSi t ht) (hSc t ht)
    have hξ' : φ ξ ∈ Z := h.superset ⟨t, ht, hξ.mem⟩
    exact specializes_iff_mem_closure.1
      ((hs _ _ (hξ.specializes hxt) (hη.specializes hξ')).trans (hξ.specializes hzt))
  · have : x ∈ O := by
      by_contra h
      exact hx.2 ⟨x, ⟨hx.1, h⟩, rfl⟩
    obtain ⟨U, ⟨hU, hU'⟩, hxU⟩ := this
    exact ⟨U, hU, hxU, hm _ _ (by gcongr; exact Set.inter_subset_left) hU'⟩

/-- If a property, inherited by smaller parts, holds generically on every irreducible closed subset
upstairs in an integral extension, it holds locally upstairs over a generic part of every
irreducible closed subset downstairs. -/
theorem exists_isOpen_comap {A B : Type*} [CommRing A] [CommRing B] [IsNoetherianRing A]
    {f : B →+* A} (hf : f.IsIntegral) {Z : Set (PrimeSpectrum B)} (hZ : IsClosed Z)
    (hZ' : IsIrreducible Z) {q : Set (PrimeSpectrum A) → Prop}
    (hq : ∀ C, IsClosed C → IsIrreducible C → ∃ U, IsOpen U ∧ (C ∩ U).Nonempty ∧ q (C ∩ U))
    (hm : ∀ D D', D' ⊆ D → q D → q D') :
    ∃ W, IsOpen W ∧ (Z ∩ W).Nonempty ∧ ∀ x, PrimeSpectrum.comap f x ∈ Z ∩ W →
      ∃ O, IsOpen O ∧ x ∈ O ∧ q (PrimeSpectrum.comap f ⁻¹' (Z ∩ W) ∩ O) := by
  obtain ⟨η, hη⟩ := QuasiSober.sober hZ' hZ
  refine exists_isOpen_of_isClosedMap (PrimeSpectrum.continuous_comap f)
    (PrimeSpectrum.isClosedMap_comap_of_isIntegral f hf) (fun x y h h' ↦ ?_) hη hq hm
  rw [← PrimeSpectrum.le_iff_specializes] at h h' ⊢
  by_contra hxy
  algebraize [f]
  exact (Ideal.IsIntegral.comap_lt_comap (R := B) (lt_of_le_not_ge h hxy)).not_ge h'

end FurtherNotions.WebsterWilliamson

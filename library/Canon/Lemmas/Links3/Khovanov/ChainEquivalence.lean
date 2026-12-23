/-
Chain maps of Khovanov complexes that are isomorphisms on the homology are homotopy equivalences.
-/
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Links3.Khovanov.HomotopyInverse
import Canon.Published3.Khovanov.BasepointEquivalence
import Mathlib.Tactic.LinearCombination

/-!
# Chain homotopy equivalences of Khovanov complexes

The Khovanov complex of a diagram is free and bounded, so a chain map between two such complexes
that induces an isomorphism of the homologies is a chain homotopy equivalence
(`Published3.Khovanov.isChainEquivalence_of_homology`).
-/

namespace Published3.Khovanov

open Diagram KhovanovB

variable {R : Type*} [CommRing R] {D D' : PD}

/-- The Khovanov differential raises the height by one. -/
theorem height_of_differential_ne_zero (x y : EnhancedState D)
    (h : differential R D (Pi.single x 1) y ≠ 0) : y.height = x.height + 1 := by
  rw [differential_apply, Finset.sum_eq_single x
    (fun z _ hz => by rw [Pi.single_eq_of_ne hz, zero_mul])
    (fun hx => absurd (Finset.mem_univ _) hx), Pi.single_eq_same, one_mul] at h
  exact (incidence_ne_zero D.isPlanar fun h0 => h (by rw [h0, Int.cast_zero])).1

/-- A chain map that is injective and surjective on Khovanov homology is a chain homotopy
equivalence. -/
theorem isChainEquivalence_of_homology (e : (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R))
    (he : e ∘ₗ differential R D = differential R D' ∘ₗ e)
    (hinj : ∀ z ∈ LinearMap.ker (differential R D), e z ∈ LinearMap.range (differential R D') →
      z ∈ LinearMap.range (differential R D))
    (hsurj : ∀ z' ∈ LinearMap.ker (differential R D'), ∃ z ∈ LinearMap.ker (differential R D),
      z' - e z ∈ LinearMap.range (differential R D')) : IsChainEquivalence R e := by
  have he0 (c : EnhancedState D → R) := LinearMap.congr_fun he c
  have dd (D : PD) (c : EnhancedState D → R) : differential R D (differential R D c) = 0 :=
    LinearMap.congr_fun (differential_comp_differential R D.isPlanar) c
  obtain ⟨e', h', he', hh'⟩ := exists_rightHomotopyInverse (differential R D) (differential R D')
    (dd D') (fun x => x.height) height_of_differential_ne_zero e he0 hinj hsurj
  have hcyc (z : EnhancedState D' → R) (hz : differential R D' z = 0) :
      e (e' z) - z = differential R D' (h' z) := by
    rw [hh', hz, map_zero, add_zero]
  have hinj' (z : EnhancedState D' → R) (hz : differential R D' z = 0)
      (hb : ∃ b, differential R D b = e' z) : ∃ b, differential R D' b = z := by
    obtain ⟨b, hb⟩ := hb
    refine ⟨e b - h' z, ?_⟩
    rw [map_sub, ← hcyc z hz, ← hb, ← LinearMap.comp_apply e, he0, LinearMap.comp_apply,
      sub_sub_cancel]
  have hsurj' (z : EnhancedState D → R) (hz : differential R D z = 0) :
      ∃ z', differential R D' z' = 0 ∧ ∃ b, differential R D b = z - e' z' := by
    have h0 : differential R D' (e z) = 0 := by
      rw [← LinearMap.comp_apply, ← he0, LinearMap.comp_apply, hz, map_zero]
    refine ⟨e z, h0, hinj _ ?_ ⟨-h' (e z), ?_⟩⟩
    · rw [LinearMap.mem_ker, map_sub, ← he', h0, map_zero, hz, sub_zero]
    · rw [map_neg, ← hcyc _ h0, map_sub, neg_sub]
  obtain ⟨e'', h, he'', hh⟩ := exists_rightHomotopyInverse (differential R D') (differential R D)
    (dd D) (fun x => x.height) height_of_differential_ne_zero e' he' hinj' hsurj'
  refine ⟨he, e', h + e' ∘ₗ h' ∘ₗ e'' - e' ∘ₗ e ∘ₗ h, h', LinearMap.ext he',
    LinearMap.ext fun z => ?_, LinearMap.ext hh'⟩
  have h1 := congrArg (fun c => e' (e c)) (hh z)
  have h2 := congrArg e' (hh' (e'' z))
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, Module.End.one_apply,
    map_sub, map_add] at h1 h2 ⊢
  have he1 : e (differential R D (h z)) = differential R D' (e (h z)) := he0 _
  rw [he1, he'] at h1
  rw [he', ← he''] at h2
  linear_combination (norm := abel) h2 - h1 + hh z

end Published3.Khovanov

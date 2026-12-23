/-
Framed links in space as framed closures of braid words, and the cycles of their base slots.
-/
import Canon.Knot.IntFramed
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Kontsevich.ClosedBraid.Cycle
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.QuantumInvariant.ClosureSurgery

/-!
# Framed links in space and framed closures

A framed link in `ℝ³` whose image in the 3-sphere is the framed closure of a word is isotopic in
`ℝ³` to a closed braid of the word with the writhes as framings.  The base slots of a closed braid come with the lists of their cycles.

## Main results

* `Knot.IntFramedLink.exists_isClosedBraidFrom_of_isFramedClosure`: from the sphere to space.
* `Braid.exists_cycleLists`: the lists of the cycles of the base slots.
-/

open scoped Manifold

namespace Knot.IntFramedLink

open Braid ReshetikhinTuraev

variable {n m : ℕ}

/-- A framed link in `ℝ³` whose image in the 3-sphere is the framed closure of a word is isotopic
in `ℝ³` to a closed braid of the word, framed by the writhes of the components, component by
component. -/
theorem exists_isClosedBraidFrom_of_isFramedClosure {w : List (Fin (n - 1) × Bool)}
    {L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {e : Fin m → Component w}
    (h : Braid.IsFramedClosure w L.toSphere e) :
    ∃ (f : Fin m → Fin n) (C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      IsClosedBraidFrom w f C ∧ L.toLink.IsotopicB C ∧ (∀ c, e c = Component.mk w (f c)) ∧
        ∀ c, L.framing c = linkingMatrix w (Component.mk w (f c)) (Component.mk w (f c)) := by
  obtain ⟨f, C, hC, hiso, he, hfr⟩ := h
  exact ⟨f, C, hC, Knot.Link.isotopic_toSphere_iff.1 hiso, he,
    fun c => by rw [← he c]; exact hfr c⟩

end Knot.IntFramedLink

namespace Braid

/-- The base slots of a closed braid come with the map from slots to components and, for every
component, the list of the slots of its cycle in their order, beginning with the base slot. -/
theorem exists_cycleLists {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    (h : ∀ s : Fin n, ∃! c : Fin m, (strandPerm w).SameCycle (f c) s) :
    ∃ (comp : Fin n → Fin m) (o : Fin m → List (Fin n)), (∀ s i, s ∈ o i ↔ comp s = i) ∧
      (∀ i, (o i).Nodup) ∧ (∀ i, f i ∈ o i) ∧
        ∀ i, (o i).map (strandPerm w) = (o i).rotate 1 := by
  choose comp hcomp huniq using h
  set σ := strandPerm w with hσ
  refine ⟨comp, fun i => (List.range (Function.minimalPeriod σ (f i))).map fun j => σ^[j] (f i),
    fun s i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · constructor
    · rintro hs
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hs
      refine (huniq _ i ⟨(j : ℤ), ?_⟩).symm
      rw [zpow_natCast, Equiv.Perm.coe_pow]
    · rintro rfl
      obtain ⟨j, hj⟩ := (hcomp s).exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow] at hj
      refine List.mem_map.mpr ⟨j % Function.minimalPeriod σ (f (comp s)), List.mem_range.mpr
        (Nat.mod_lt _ ?_), ?_⟩
      · exact Function.minimalPeriod_pos_of_mem_periodicPts
          (σ.injective.mem_periodicPts (f (comp s)))
      · rw [Function.iterate_mod_minimalPeriod_eq, hj]
  · exact List.nodup_range.map_on fun a ha b hb e =>
      Function.iterate_injOn_Iio_minimalPeriod (List.mem_range.mp ha) (List.mem_range.mp hb) e
  · exact List.mem_map.mpr ⟨0, List.mem_range.mpr (Function.minimalPeriod_pos_of_mem_periodicPts
      (σ.injective.mem_periodicPts (f i))), rfl⟩
  · refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_rotate, List.length_map,
      List.length_range]
    rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']

end Braid

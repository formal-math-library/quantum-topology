/-
Knots of bridge number one are trivial.
-/
import Canon.Knot.BridgeNumber
import Canon.Lemmas.Knot.OneBridge

/-!
# Knots with one maximum, and bridge number one

A Morse knot of `ℝ³` whose height has a single maximum is isotopic to the unknot
(`Knot.isotopic_unknot_of_isMorse_of_encard_heightMaxima_eq_one`), and therefore so is every knot
of bridge number one (`Knot.isotopic_unknot_of_bridgeNumber_eq_one`).
-/

open Set

open scoped Manifold ContDiff

namespace Knot

/-- A Morse knot of `ℝ³` whose height has exactly one maximum is isotopic to the unknot. -/
theorem isotopic_unknot_of_isMorse_of_encard_heightMaxima_eq_one
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (hK : K.IsMorse)
    (h1 : (heightMaxima K).encard = 1) : K.IsotopicB unknot := by
  obtain ⟨p, hp⟩ := Set.encard_eq_one.1 h1
  have hz : ContDiff ℝ 2 (K.height 0) :=
    (OneBridge.contDiff_coord K 2).of_le ENat.LEInfty.out
  have hmax : ∀ s t, IsLocalMax (K.height 0) s → IsLocalMax (K.height 0) t →
      ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro s t hs ht
    have h2 : K 0 s ∈ heightMaxima K := ⟨s, rfl, hs⟩
    have h3 : K 0 t ∈ heightMaxima K := ⟨t, rfl, ht⟩
    rw [hp, mem_singleton_iff] at h2 h3
    exact (K.injective (h2.trans h3.symm)).2
  obtain ⟨a, b, hab, hba, hup, hdown, -, -⟩ :=
    OneBridge.exists_arcs hz (OneBridge.periodic_coord K 2) (hK 0) hmax
  exact OneBridge.isotopic_unknot_of_arcs K hab hba hup hdown

/-- A knot of `ℝ³` of bridge number one is isotopic to the unknot. -/
theorem isotopic_unknot_of_bridgeNumber_eq_one
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : bridgeNumber K = 1) : K.IsotopicB unknot := by
  have hne : {n : ℕ | ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ K'.IsMorse ∧ (heightMaxima K').encard = n}.Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    rw [bridgeNumber, hcon, Nat.sInf_empty] at h
    exact zero_ne_one h
  have hmem := Nat.sInf_mem hne
  obtain ⟨K', hKK', hK', hcard⟩ := hmem
  have h' : sInf {n : ℕ | ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ K'.IsMorse ∧ (heightMaxima K').encard = n} = 1 := h
  rw [h'] at hcard
  exact hKK'.trans
    (isotopic_unknot_of_isMorse_of_encard_heightMaxima_eq_one K' hK' (by exact_mod_cast hcard))

end Knot

/-
Isomorphic bundles over a four-orbifold with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.GluedConnections
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.RelativeEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Slicewise
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Totals

/-!
# Isomorphic bundles over a four-orbifold with ends

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreIsomorphic.symm`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreIsomorphic.trans`: isomorphic bundles form
  classes.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSlicewise.carryFamily`: terms which are given
  slice by slice are so on related bundles.
* `FurtherProofs.Orbifold.ModTwoSlice.IsConical.of_isRelative`: a bundle which is the same on the
  ends may be taken as the given one.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T T' T'' : MetricFrame I M 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}

namespace QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {W' : F'.Ends N ε} {W'' : F''.Ends N ε}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

/-- Each bundle is isomorphic to itself. -/
theorem areIsomorphic_refl : W.AreIsomorphic W G := by
  obtain ⟨b, hb⟩ := one_mem F.automorphisms
  exact ⟨1, b, hb, 0, fun k _ _ => ⟨fun _ => rfl, one_mem (G k)⟩⟩

theorem AreIsomorphic.symm (h : W'.AreIsomorphic W G) : W.AreIsomorphic W' G := by
  obtain ⟨U, b, hU, R, hR⟩ := h
  have h1 := hU.symm hU.isPositive
  refine ⟨_, _, by simpa using h1, R, fun k t ht => ⟨fun y => ((hR k t ht).1 y).symm, ?_⟩⟩
  have h2 := inv_mem (hR k t ht).2
  simp_rw [← (hR k t ht).1]
  exact h2

omit [I.Boundaryless] in
theorem AreIsomorphic.trans (h : W''.AreIsomorphic W' G) (h' : W'.AreIsomorphic W G) :
    W''.AreIsomorphic W G := by
  obtain ⟨U, b, hU, R, hR⟩ := h
  obtain ⟨U', b', hU', R', hR'⟩ := h'
  have h1 := hU.trans hU'
  refine ⟨_, _, by simpa using h1, max R R', fun k t ht => ?_⟩
  obtain ⟨h2, h3⟩ := hR k t ((le_max_left _ _).trans_lt ht)
  obtain ⟨h4, h5⟩ := hR' k t ((le_max_right _ _).trans_lt ht)
  refine ⟨fun y => (h2 y).trans (h4 y), ?_⟩
  have h6 := mul_mem h5 h3
  simp_rw [← h2] at h6
  exact h6

variable [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {C : Set M}

/-- **Terms which are given slice by slice** are so on related bundles. -/
theorem IsSlicewise.carryFamily {l : Λ} (h : W.IsSlicewise G (P.term l)) (hF : F'.IsRelative F C)
    (hC : IsClosed C) (hP : P.IsWithin C) (hW : ∀ x, 0 < W.time x → x ∈ C) :
    (hF.ends W hW).IsSlicewise G ((hF.carryFamily hC hP).term l) where
  eq_zero {A x} hA hx := by
    obtain ⟨B, hB, hBA⟩ := hF.exists_eqOn hC hA
    exact (congrFun (hF.term_carryFamily hC hP hB hA hBA l) x).trans (h.eq_zero hB hx)
  exists_eq k t ht := by
    obtain ⟨V, hV, h1⟩ := h.exists_eq k ht
    refine ⟨V, hV, fun A hA y => ?_⟩
    obtain ⟨B, hB, hBA⟩ := hF.exists_eqOn hC hA
    rw [hF.term_carryFamily hC hP hB hA hBA, hF.slice_eq hW hBA ht]
    exact h1 B hB y

end QuaternionBundle.Ends

namespace ModTwoSlice

variable {κ ι : Type} {N : κ → ModTwoSlice} {ε : κ → ℝ} {W : F.Ends (fun k => (N k).datum) ε}
  {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {N₀ : ModTwoSlice} {q : ι → M}
  {c : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) M} {r : ι → ℝ}
  {O : TopologicalSpace.Opens M} {C C₀ : Set M} {ν : ℕ}

omit [I.Boundaryless] in
/-- **A bundle which is the same on the ends** and has the same cones may be taken as the given one.
-/
theorem IsConical.of_isRelative (h : IsConical F W G N₀ q c r O C ν) (hF : F'.IsRelative F C₀)
    (hW : ∀ x, 0 < W.time x → x ∈ C₀) (hF' : ∀ i, F'.IsConeAt N₀.datum (q i) (c i) (r i)) :
    IsConical F' (hF.ends W hW) G N₀ q c r O C ν :=
  { h with isConeAt := hF' }

end ModTwoSlice

end FurtherProofs.Orbifold

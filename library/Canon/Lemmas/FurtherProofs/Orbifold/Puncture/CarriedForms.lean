/-
One-forms on isomorphic bundles over a four-orbifold with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.IsomorphicEnds

/-!
# One-forms on isomorphic bundles

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreCarried`: one-forms which correspond under an
  isomorphism of bundles with the same ends.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreCarried.symm`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreCarried.trans`: they form classes.
-/

open scoped Manifold Quaternion
open FurtherProofs.InstantonKnot (formMap formMap_formMap)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T T' T'' : MetricFrame I M 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ}

/-- An isomorphism of the bundles with the ends `W'` and `W` carries the one-form `A` to `A'`, and
far out on the end `k` it is an automorphism in `G k`. -/
def AreCarried (W' : F'.Ends N ε) (W : F.Ends N ε)
    (G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) (A' A : M → FormSpace) : Prop :=
  ∃ (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : M → FormSpace), F'.IsBundleMap F (.refl M) U (fun _ => 1) b ∧
    (∃ R, ∀ k t, R < ε k * t → (∀ y, (W'.endAt k).map (t, y) = (W.endAt k).map (t, y)) ∧
      (fun y => U ((W'.endAt k).map (t, y))) ∈ G k) ∧
        ∀ x, A' x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x

variable {W : F.Ends N ε} {W' : F'.Ends N ε} {W'' : F''.Ends N ε}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {A A' A'' : M → FormSpace}

/-- The bundles are isomorphic. -/
theorem AreCarried.areIsomorphic (h : W'.AreCarried W G A' A) : W'.AreIsomorphic W G := by
  obtain ⟨U, b, hU, hR, -⟩ := h
  exact ⟨U, b, hU, hR⟩

variable [I.Boundaryless]

theorem AreCarried.symm (h : W'.AreCarried W G A' A) : W.AreCarried W' G A A' := by
  obtain ⟨U, b, hU, ⟨R, hR⟩, hA⟩ := h
  have h1 := hU.symm hU.isPositive
  simp only [inv_one] at h1
  refine ⟨_, _, h1, ⟨R, fun k t ht => ⟨fun y => ((hR k t ht).1 y).symm, ?_⟩⟩, fun x => ?_⟩
  · have h2 := inv_mem (hR k t ht).2
    simp_rw [← (hR k t ht).1]
    exact h2
  · show A x = formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A' x) + -formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b x)
    rw [hA, map_add, add_neg_cancel_right, formMap_formMap, one_mul]
    simp

omit [I.Boundaryless] in
theorem AreCarried.trans (h : W''.AreCarried W' G A'' A') (h' : W'.AreCarried W G A' A) :
    W''.AreCarried W G A'' A := by
  obtain ⟨U, b, hU, ⟨R, hR⟩, hA⟩ := h
  obtain ⟨U', b', hU', ⟨R', hR'⟩, hA'⟩ := h'
  have h1 := hU.trans hU'
  simp only [mul_one, OpenPartialHomeomorph.trans_refl] at h1
  refine ⟨_, _, h1, ⟨max R R', fun k t ht => ?_⟩, fun x => ?_⟩
  · obtain ⟨h2, h3⟩ := hR k t ((le_max_left _ _).trans_lt ht)
    obtain ⟨h4, h5⟩ := hR' k t ((le_max_right _ _).trans_lt ht)
    refine ⟨fun y => (h2 y).trans (h4 y), ?_⟩
    have h6 := mul_mem h5 h3
    simp_rw [← h2] at h6
    exact h6
  · rw [hA, hA', map_add, formMap_formMap, one_mul, add_assoc, add_comm (b x)]
    rfl

end FurtherProofs.Orbifold.QuaternionBundle.Ends

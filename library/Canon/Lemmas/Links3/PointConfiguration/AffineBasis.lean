/-
Affine bases made of points of a given set.
-/
import Mathlib.LinearAlgebra.AffineSpace.Basis

/-!
# Affine bases made of points of a given set

An affinely independent subset of a set that spans the space can be completed to an affine basis by
points of the set.
-/

namespace Published3.PointConfiguration

variable {k V P : Type*} [DivisionRing k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- An affinely independent subset `s` of a set `t` that spans the space is contained in an affine
basis that consists of points of `t`. -/
theorem exists_affineBasis_of_subset {s t : Set P} (hs : AffineIndependent k ((↑) : s → P))
    (hst : s ⊆ t) (ht : affineSpan k t = ⊤) :
    ∃ u : Set P, s ⊆ u ∧ u ⊆ t ∧ ∃ b : AffineBasis u k P, ⇑b = ((↑) : u → P) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · obtain ⟨u, hu, b, hb⟩ := AffineBasis.exists_affine_subbasis ht
    exact ⟨u, Set.empty_subset u, hu, b, hb⟩
  rw [affineIndependent_set_iff_linearIndependent_vsub k hp, linearIndependent_subtype_iff] at hs
  have hsub : (fun q => q -ᵥ p) '' (s \ {p}) ⊆ (fun q => q -ᵥ p) '' (t \ {p}) :=
    Set.image_mono (Set.sdiff_subset_sdiff_left hst)
  obtain ⟨B, hBt, hsB, htB, hB⟩ := exists_linearIndepOn_extension hs hsub
  rw [Set.image_id, Set.image_id] at htB
  have h0 : ∀ v ∈ B, v ≠ 0 := fun v hv h => by
    obtain ⟨q, hq, rfl⟩ := hBt hv
    exact hq.2 (vsub_eq_zero_iff_eq.1 h)
  have hspan : Submodule.span k (Set.range ((↑) : B → V)) = ⊤ := by
    rw [Subtype.range_coe, eq_top_iff,
      ← AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top k V P ht,
      vectorSpan_eq_span_vsub_set_right_ne k (hst hp)]
    exact Submodule.span_le.2 htB
  rw [← linearIndependent_subtype_iff,
    linearIndependent_set_iff_affineIndependent_vadd_union_singleton k h0 p] at hB
  refine ⟨{p} ∪ (fun v => v +ᵥ p) '' B, fun q hq => ?_, ?_, ⟨⟨(↑), hB, ?_⟩, rfl⟩⟩
  · by_cases hqp : q = p
    · exact Or.inl hqp
    · exact Or.inr ⟨q -ᵥ p, hsB ⟨q, ⟨hq, hqp⟩, rfl⟩, vsub_vadd q p⟩
  · rintro q (rfl | ⟨v, hv, rfl⟩)
    · exact hst hp
    · obtain ⟨q, hq, rfl⟩ := hBt hv
      simpa using hq.1
  · rw [Subtype.range_coe]
    exact affineSpan_singleton_union_vadd_eq_top_of_span_eq_top p hspan

end Published3.PointConfiguration

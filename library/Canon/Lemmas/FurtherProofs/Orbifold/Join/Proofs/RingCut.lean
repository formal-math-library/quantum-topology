/-
The join of a cylinder over two parts is cut along the circle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Polar
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Cross

/-!
# The neck in the join over orbifolds

If the two copies of the two-orbifold lie in different parts of `Y`, the join of the cylinder over
`Y` is cut along the product of the two-orbifold and the unit circle.

## Main result

* `FurtherProofs.Orbifold.Join.IsJoin.isCut_ring`: the cut.
-/

open scoped Manifold ContDiff Quaternion
open Set Real

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (IsCut fold)
open SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S Y Z : Type} [TopologicalSpace S] [OrbifoldSpace J S] [TopologicalSpace Y] [TopologicalSpace Z]
  {T : MetricFrame J S 2} {G : QuaternionBundle T} {η : Type} {K : η → 𝒮}
  {k : ∀ j, (datum (K j)).Slice → S × Circle} {n : ∀ j, (datum (K j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}
  {i : OpenPartialHomeomorph (ℝ × Y) Z} {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {t : Z → ℝ}

/-- The join is cut along the unit circle into the parts that belong to two parts of `Y`. -/
theorem IsJoin.isCut_ring (h : IsJoin u i r t) (hu : IsPair u) (hk : IsRing K G k n) {D : Set Y}
    (hD : IsClopen D) (hl : ∀ p, u true p ∈ D) (hr : ∀ p, u false p ∉ D)
    {c : ∀ j, OpenPartialHomeomorph (ℝ × (datum (K j)).Slice) Z}
    (hc : ∀ j p, c j p = r (ring (k j) p)) (hs : ∀ j, (c j).source = Ioo (-1) 1 ×ˢ univ)
    {η' : Type*} [IsEmpty η'] {K' : η' → Type*} [∀ k, TopologicalSpace (K' k)]
    (c' : ∀ k, OpenPartialHomeomorph (ℝ × K' k) Z) :
    IsCut c c' (i '' {q ∈ i.source | q.2 ∉ D}) (i '' {q ∈ i.source | q.2 ∈ D}) := by
  refine ⟨i.isOpen_image_of_subset_source (i.open_source.inter
      (hD.compl.isOpen.preimage continuous_snd)) inter_subset_left,
    i.isOpen_image_of_subset_source (i.open_source.inter
      (hD.isOpen.preimage continuous_snd)) inter_subset_left, disjoint_left.2 ?_, ?_, hs,
    fun k => isEmptyElim k, fun j x y _ hx => ?_, fun j x y hx _ => ?_,
    fun k => isEmptyElim k, fun k => isEmptyElim k⟩
  · rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h'⟩
    exact hq.2 (i.injOn hq'.1 hq.1 h' ▸ hq'.2)
  · have h1 : i '' {q ∈ i.source | q.2 ∉ D} ∪ i '' {q ∈ i.source | q.2 ∈ D} = i.target := by
      rw [← image_union, ← i.image_source_eq_target]
      congr 1
      ext q
      by_cases hq : q.2 ∈ D <;> simp [hq]
    rw [h1, h.compl_target, iUnion_of_empty (ι := η'), union_empty]
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp : ‖toPlane p‖ = 1 := hp
      obtain ⟨j, ⟨s, x⟩, rfl⟩ := hk.exists_ring_eq (norm_pos_iff.1 (hp.symm ▸ one_pos))
      rw [norm_toPlane_ring, exp_eq_one_iff] at hp
      obtain rfl : s = 0 := (mul_eq_zero.1 hp).resolve_left two_pi_pos.ne'
      exact mem_iUnion.2 ⟨j, x, hc j _⟩
    · intro h2
      obtain ⟨j, x, rfl⟩ := mem_iUnion.1 h2
      exact ⟨_, norm_toPlane_ring.trans (by simp), (hc j _).symm⟩
  · have h1 : ‖toPlane (ring (k j) (x, y))‖ < 1 := by
      rw [norm_toPlane_ring, exp_lt_one_iff]
      exact mul_neg_of_pos_of_neg two_pi_pos hx
    rw [hc, h.apply_right _ toPlane_ring_ne_zero h1.ne]
    refine ⟨_, ⟨h.source_left.ge (hu.cross_notMem toPlane_ring_ne_zero h1.ne), ?_⟩, rfl⟩
    rw [cross, decide_eq_false h1.not_gt]
    exact hr _
  · have h1 : 1 < ‖toPlane (ring (k j) (x, y))‖ := by
      rw [norm_toPlane_ring, one_lt_exp_iff]
      exact mul_pos two_pi_pos hx
    rw [hc, h.apply_right _ toPlane_ring_ne_zero h1.ne']
    refine ⟨_, ⟨h.source_left.ge (hu.cross_notMem toPlane_ring_ne_zero h1.ne'), ?_⟩, rfl⟩
    rw [cross, decide_eq_true h1]
    exact hl _

end FurtherProofs.Orbifold.Join

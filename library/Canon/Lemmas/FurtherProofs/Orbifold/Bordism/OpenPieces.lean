/-
Pieces of a bordism over orbifolds which are open and closed.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Copies

/-!
# Pieces which are open and closed

## Main results

* `FurtherProofs.Orbifold.Bordism.IsPiece.isIsomorphism`: a piece which is all of the bordism is
  isomorphic to it.
* `FurtherProofs.Orbifold.Bordism.IsPiece.reindex`: the ends of the bordism may be numbered in
  another way.
* `FurtherProofs.Orbifold.Bordism.IsPiece.target_incoming_subset`: a piece which is open and
  closed contains its ends.
* `FurtherProofs.Orbifold.Bordism.IsPiece.target_outgoing_subset`: a piece which is open and
  closed contains its ends.
* `FurtherProofs.Orbifold.Bordism.IsPiece.exists_isPiece`: a piece in a part of the bordism is a
  piece of the bordism of this part.
-/

open scoped Manifold ContDiff Quaternion
open Function Set

noncomputable section

namespace FurtherProofs.Orbifold

open SliceType

/-- A half cylinder over a connected slice lies in one part. -/
private theorem target_subset {𝒮 : Type*} [SliceType 𝒮] {N : 𝒮} [ConnectedSpace (datum N).Slice]
    {M : Type*} [TopologicalSpace M] {c : OpenPartialHomeomorph (ℝ × (datum N).Slice) M} {s : Set ℝ}
    (hs : Convex ℝ s) (hc : c.source = Prod.fst ⁻¹' s) {U : Set M} (hU : IsClopen U) {t : ℝ}
    (ht : t ∈ s) (h : ∀ y, c (t, y) ∈ U) : c.target ⊆ U := by
  obtain ⟨y⟩ : Nonempty (datum N).Slice := inferInstance
  have h1 : IsPreconnected c.target := by
    rw [← c.image_source_eq_target, hc, ← prod_univ]
    refine (hs.isPreconnected.prod isPreconnected_univ).image _ (c.continuousOn.mono ?_)
    rw [prod_univ, hc]
  exact h1.subset_isClopen hU ⟨c (t, y), c.map_source (hc.ge ht), h y⟩

namespace Bordism

namespace IsPiece

variable {𝒮 : Type*} [SliceType 𝒮] {ι κ ι' κ' ι'' κ'' : Type} {P : ι → 𝒮} {P' : κ → 𝒮}
  {N : ι' → 𝒮} {N' : κ' → 𝒮} {W : ι'' → 𝒮} {W' : κ'' → 𝒮} {L : Bordism P P'} {X : Bordism N N'}
  {Q : Bordism W W'}
  {f : ∀ i, OpenPartialHomeomorph (ℝ × (datum (P i)).Slice) X.Space}
  {f' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (P' k)).Slice) X.Space}
  {a : OpenPartialHomeomorph L.Space X.Space} {S : L.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- A piece which is all of the bordism is isomorphic to it. -/
theorem isIsomorphism {X : Bordism P P'} {a : OpenPartialHomeomorph L.Space X.Space} {S}
    (h : L.IsPiece X X.incoming X.outgoing a S) (ha : a.target = univ) : L.IsIsomorphism X a S :=
  { h with target_eq := ha }

/-- The ends of the bordism may be numbered in another way. -/
theorem reindex (h : L.IsPiece X f f' a S) (e : ι'' ≃ ι') (e' : κ'' ≃ κ') :
    L.IsPiece (X.reindex e e') f f' a S :=
  ⟨h.source_eq, h.isPositive, h.map_mul, h.isCovered, h.exists_incoming, h.exists_outgoing⟩

theorem mem_target (h : L.IsPiece X f f' a S) (x : L.Space) : a x ∈ a.target :=
  a.map_source (h.source_eq.ge trivial)

/-- A piece which is open and closed contains its ends. -/
theorem target_incoming_subset (h : L.IsPiece X f f' a S) (ha : IsClopen a.target) (i : ι)
    [ConnectedSpace (datum (P i)).Slice] (hf : (f i).source = {p | p.1 < 0}) :
    (f i).target ⊆ a.target := by
  obtain ⟨r, hr⟩ := h.exists_incoming i
  refine target_subset (convex_Iio 0) hf ha (t := -(|r| + 1))
    (mem_Iio.2 (neg_lt_zero.2 (by positivity))) fun y => ?_
  rw [← (hr (_, y) (neg_lt_neg ((le_abs_self r).trans_lt (lt_add_one _)))).1]
  exact h.mem_target _

/-- A piece which is open and closed contains its ends. -/
theorem target_outgoing_subset (h : L.IsPiece X f f' a S) (ha : IsClopen a.target) (k : κ)
    [ConnectedSpace (datum (P' k)).Slice] (hf : (f' k).source = {p | 0 < p.1}) :
    (f' k).target ⊆ a.target := by
  obtain ⟨r, hr⟩ := h.exists_outgoing k
  refine target_subset (convex_Ioi 0) hf ha (t := |r| + 1) (mem_Ioi.2 (by positivity)) fun y => ?_
  rw [← (hr (_, y) ((le_abs_self r).trans_lt (lt_add_one _))).1]
  exact h.mem_target _

/-- A piece in a part of the bordism is a piece of the bordism of this part. -/
theorem exists_isPiece (h : L.IsPiece X f f' a S) {U : Set X.Space}
    {e : ∀ i, ℝ × (datum (W i)).Slice → X.Space} {e' : ∀ k, ℝ × (datum (W' k)).Slice → X.Space}
    {m m'} {b : OpenPartialHomeomorph Q.Space X.Space} {R : Q.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hQ : Q.IsPart X.bundle U e e' m m' b R) (hU : a.target ⊆ U)
    {g : ∀ i, OpenPartialHomeomorph (ℝ × (datum (P i)).Slice) Q.Space}
    {g' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (P' k)).Slice) Q.Space}
    (hg : ∀ i, (datum (P i)).bundle.cylinder.AgreesAlong Q.bundle.toMetricBundle (g i))
    (hg' : ∀ k, (datum (P' k)).bundle.cylinder.AgreesAlong Q.bundle.toMetricBundle (g' k))
    (hs : ∀ i, (g i).source = {p | p.1 < 0}) (hs' : ∀ k, (g' k).source = {p | 0 < p.1})
    (h1 : ∀ i p, p.1 < -1 → b (g i p) = f i p) (h1' : ∀ k p, 1 < p.1 → b (g' k p) = f' k p)
    (h2 : ∀ i, EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => R (g i p)) (fun _ => .refl ℝ ℍ[ℝ])
      {p | p.1 < -1})
    (h2' : ∀ k, EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => R (g' k p)) (fun _ => .refl ℝ ℍ[ℝ])
      {p | 1 < p.1}) : ∃ S', L.IsPiece Q g g' (a.trans b.symm) S' := by
  have h3 {t r : ℝ} (ht : t < -max r 1) : t < -r ∧ t < -1 :=
    ⟨ht.trans_le (neg_le_neg (le_max_left r 1)), ht.trans_le (neg_le_neg (le_max_right r 1))⟩
  have h4 {t r : ℝ} (ht : max r 1 < t) : r < t ∧ 1 < t := max_lt_iff.1 ht
  refine Bordism.exists_isPiece hQ h.source_eq hU h.isPositive h.map_mul h.isCovered hg hg' hs hs'
    (fun i => ?_) fun k => ?_
  · obtain ⟨r, hr⟩ := h.exists_incoming i
    exact ⟨max r 1, fun p hp => (hr p (h3 hp).1).1.trans (h1 i p (h3 hp).2).symm,
      fun z hz hp => (hr _ (h3 hp).1).2.trans (h2 i z hz (h3 hp).2).symm⟩
  · obtain ⟨r, hr⟩ := h.exists_outgoing k
    exact ⟨max r 1, fun p hp => (hr p (h4 hp).1).1.trans (h1' k p (h4 hp).2).symm,
      fun z hz hp => (hr _ (h4 hp).1).2.trans (h2' k z hz (h4 hp).2).symm⟩

end IsPiece

end Bordism

end FurtherProofs.Orbifold

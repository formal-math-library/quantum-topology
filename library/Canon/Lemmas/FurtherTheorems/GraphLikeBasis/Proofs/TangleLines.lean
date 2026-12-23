/-
The centre lines of a tangle without closed bands.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.DiscCurves
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.MatchedEnds
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.Turnback

/-!
# The centre lines of a tangle

If every centre line of the bands of a tangle ends in the boundary, the centre lines join the
centres of the strands of the banded points in pairs.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.strandCentres`: the centres of the strands in the boundary.

## Main results

* `FurtherTheorems.GraphLikeBasis.joinsPairs_bandLines`: the pairs of strands.
-/

open scoped Manifold ContDiff Topology
open BordismB Function Manifold Set Skein WRT WRT.CollarArch

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {S E : ExtendedSurface} {P : BandedPoints S} {H : ExtendedBordismB E S} {n m k : ℕ}
  {b : Fin n → ℝ × ℝ → H.toBordismB.carrier} {a : Fin m → ℝ × ℝ → H.toBordismB.carrier}
  {T K : Set H.toBordismB.carrier}

/-- The centre line of a rectangle is a component of the centre lines. -/
theorem connectedComponentIn_bandLines {ξ : Fin k → ℝ → H.toBordismB.carrier}
    (hp : IsRelLinkParam (𝓡∂ (2 + 1)) univ ξ b a) {j : Fin m} {x : H.toBordismB.carrier}
    (hx : x ∈ a j '' (Icc 0 1 ×ˢ {0})) :
    connectedComponentIn (bandLines b a {0}) x = a j '' (Icc 0 1 ×ˢ {0}) := by
  obtain ⟨⟨s, t⟩, ⟨hs, rfl : t = 0⟩, rfl⟩ := hx
  rw [bandLines_zero, prod_singleton, image_image]
  exact connectedComponentIn_relCoreSet hp hs

variable [IsEmpty E.surface.carrier]

/-- The centres of the strands in the boundary of `H`. -/
def strandCentres (P : BandedPoints S) (H : ExtendedBordismB E S) : Set H.toBordismB.carrier :=
  range fun j => H.toBordismB.outCollar (halfLineMk 0, P.cable j 0)

variable (hT : P.IsTangle H.toBordismB.outCollar T)
  (hp : IsRelLinkParam (𝓡∂ (2 + 1)) univ
    (fun l t => H.toBordismB.outCollar (halfLineMk 0, P.cable l t)) b a)
  (hTp : T = bandSet b ∪ arcSet a)

omit [IsEmpty E.surface.carrier] in
include hp in
/-- The two ends of a rectangle are strands. -/
theorem exists_ends (j : Fin m) : ∃ i i', i ≠ i' ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
    a j (0, t) = H.toBordismB.outCollar (halfLineMk 0, P.cable i (-t)) ∧
      a j (1, t) = H.toBordismB.outCollar (halfLineMk 0, P.cable i' t) := by
  obtain ⟨i, i', h⟩ := hp.2.2.2.2.2.2.2.1 j
  refine ⟨i, i', ?_, h⟩
  rintro rfl
  have h0 := h 0 (by norm_num)
  rw [neg_zero] at h0
  simpa using (hp.2.2.2.2.1 j j (0, 0) (by simp) (1, 0) (by simp) (h0.1.trans h0.2.symm)).2

include hT hp hTp in
/-- The centre lines meet the boundary in the centres of the strands. -/
theorem mem_boundary_iff_mem_strandCentres {x : H.toBordismB.carrier}
    (hx : x ∈ bandLines b a {0}) :
    x ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier ↔ x ∈ strandCentres P H := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  constructor
  · intro hb
    rw [H.toBordismB.boundary_eq] at hb
    obtain ⟨y, rfl⟩ : ∃ y, H.toBordismB.outCollar (halfLineMk 0, y) = x := by
      rcases hb with ⟨q, -, -⟩ | ⟨q, hq, rfl⟩
      · exact isEmptyElim q.2
      · exact ⟨q.2, congrArg H.toBordismB.outCollar (Prod.ext (halfLine_ext
          ((halfLineCoord_mk_of_nonneg le_rfl).trans hq.symm)) rfl)⟩
    have hxT : H.toBordismB.outCollar (halfLineMk 0, y) ∈ T := by
      rw [hTp, ← bandLines_Icc]
      exact hx.imp (fun h => iUnion_mono (fun i => image_mono (prod_mono Subset.rfl (by simp))) h)
        fun h => iUnion_mono (fun i => image_mono (prod_mono Subset.rfl (by simp))) h
    obtain ⟨ε, hε, hcol⟩ := hT.2
    obtain ⟨l, t, ht, rfl⟩ := (hcol _ ((halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)).1 hxT
    obtain ⟨j, hj⟩ := hp.2.2.2.2.2.2.2.2 l
    obtain ⟨i, i', -, hends⟩ := exists_ends hp j
    obtain ⟨q, hq, hqt, hqx⟩ : ∃ q ∈ domain, |q.2| = |t| ∧
        a j q = H.toBordismB.outCollar (halfLineMk 0, P.cable l t) := by
      have hinj : ∀ {l l'}, H.toBordismB.outCollar (halfLineMk 0, P.cable l 0) =
          H.toBordismB.outCollar (halfLineMk 0, P.cable l' 0) → l = l' := fun h =>
        (BandedPoints.cable_eq_cable h0 h0 (congrArg Prod.snd
          (H.toBordismB.injective_outCollar h))).1
      have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.2 ht.1⟩
      rcases hj with hj | hj
      · obtain rfl := hinj (((hends 0 h0).1.trans (by rw [neg_zero])).symm.trans hj)
        exact ⟨(0, -t), ⟨by simp, ht'⟩, abs_neg t, by rw [(hends _ ht').1, neg_neg]⟩
      · obtain rfl := hinj ((hends 0 h0).2.symm.trans hj)
        exact ⟨(1, t), ⟨by simp, ht⟩, rfl, (hends _ ht).2⟩
    rcases hx with hx | hx
    · obtain ⟨i₀, ⟨s, u⟩, ⟨-, rfl : u = 0⟩, hs⟩ := mem_iUnion.1 hx
      exact (hp.2.2.2.2.2.1 i₀ j s 0 (by simp) q hq (hs.trans hqx.symm)).elim
    · obtain ⟨j', ⟨s, u⟩, ⟨hs, rfl : u = 0⟩, h⟩ := mem_iUnion.1 hx
      obtain ⟨-, rfl⟩ := hp.2.2.2.2.1 j j' q hq (s, 0) ⟨hs, h0⟩ (hqx.trans h.symm)
      obtain rfl : t = 0 := abs_eq_zero.1 (hqt.symm.trans abs_zero)
      exact ⟨l, rfl⟩
  · rintro ⟨j, rfl⟩
    rw [H.toBordismB.boundary_eq]
    exact Or.inr ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩

omit [IsEmpty E.surface.carrier] in
include hp in
/-- The centre of every strand is on a rectangle. -/
theorem exists_mem_line {x : H.toBordismB.carrier} (hx : x ∈ strandCentres P H) :
    ∃ j, x ∈ a j '' (Icc 0 1 ×ˢ {0}) := by
  obtain ⟨l, rfl⟩ := hx
  obtain ⟨j, hj | hj⟩ := hp.2.2.2.2.2.2.2.2 l
  exacts [⟨j, (0, 0), by simp, hj⟩, ⟨j, (1, 0), by simp, hj⟩]

include hT hp hTp in
/-- **Without closed bands** the centre lines join the strands in pairs. -/
theorem joinsPairs_bandLines (hc : ∀ x ∈ bandLines b a {0},
      (connectedComponentIn (bandLines b a {0}) x ∩
        (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier).Nonempty) :
    JoinsPairs (bandLines b a {0}) (strandCentres P H) := fun x hx => by
  obtain ⟨y, hyx, hy⟩ := hc x hx
  have hyK := connectedComponentIn_subset _ _ hyx
  obtain ⟨j, hj⟩ := exists_mem_line hp ((mem_boundary_iff_mem_strandCentres hT hp hTp hyK).1 hy)
  obtain ⟨i, i', hii, hends⟩ := exists_ends hp j
  have h0 := hends 0 (by norm_num)
  rw [neg_zero] at h0
  refine ⟨_, ⟨i, rfl⟩, _, ⟨i', rfl⟩, fun h => hii (BandedPoints.cable_eq_cable (by norm_num)
    (by norm_num) (congrArg Prod.snd (H.toBordismB.injective_outCollar h))).1, ?_⟩
  rw [connectedComponentIn_eq hyx, connectedComponentIn_bandLines hp hj]
  refine Eq.trans ?_ (congrArg₂ (fun x y => ({x, y} : Set H.toBordismB.carrier)) h0.1 h0.2)
  ext z
  constructor
  · rintro ⟨⟨⟨s, t⟩, ⟨hs, rfl : t = 0⟩, rfl⟩, hz⟩
    have hz' := (mem_boundary_iff_mem_strandCentres hT hp hTp
      (Or.inr (mem_iUnion.2 ⟨j, (s, 0), ⟨hs, rfl⟩, rfl⟩))).2 hz
    rcases (hp.2.2.2.2.2.2.1 j (s, 0) ⟨hs, by norm_num⟩).2.1 (Or.inr ⟨mem_univ _, hz'⟩) with h | h
    exacts [Or.inl (by rw [← h]), Or.inr (by rw [← h]; rfl)]
  · rintro (rfl | rfl)
    exacts [⟨⟨(0, 0), by simp, rfl⟩, i, h0.1.symm⟩, ⟨⟨(1, 0), by simp, rfl⟩, i', h0.2.symm⟩]

end FurtherTheorems.GraphLikeBasis

/-
Flat tangles of a ball which join two strands of one point.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.DiscTangles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.TangleLines
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RoundedProduct

/-!
# Flat turnbacks in a disc

A planar handlebody over a closed disc has coloured points at level zero on its boundary.  A flat
tangle without closed bands which joins two strands of one point joins two neighbouring ones, so it
is isotopic to a tangle with a turnback, whose vector is zero.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.pointArc`: the interval of a coloured point in the boundary.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_flatCoordinate`: the part at level zero is
  a disc.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.mk_eq_zero_of_joined`: the vector is zero.
-/

open scoped Manifold ContDiff Topology
open BordismB Function Manifold Metric Set Skein WRT WRT.CollarArch

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} {G : StripGraph F nV nE}
  {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ} {S E : ExtendedSurface}
  [IsEmpty E.surface.carrier] {P : BandedPoints S} {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ} {p : ℕ} {A : ℂˣ} {ρ : F → ℝ}

/-- The interval of a banded point in the boundary of `H`. -/
def pointArc (P : BandedPoints S) (H : ExtendedBordismB E S) (i : Fin P.count) :
    Set H.toBordismB.carrier :=
  (fun t => H.toBordismB.outCollar (halfLineMk 0, P.interval i t)) '' Icc (-1) 1

omit [IsEmpty E.surface.carrier] in
/-- **Coordinates at level zero.**  If the surface of a planar handlebody is a disc, so is the part
at level zero of the handlebody. -/
theorem IsFlatPresentation.exists_flatCoordinate (hκ : IsFlatPresentation G o point P H κ)
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0)
    {φ : {x | 0 ≤ ρ x} ≃ₜ closedBall (0 : ℂ) 1}
    (hφ : ∀ x : {x | 0 ≤ ρ x}, ρ x = 0 → ‖(φ x : ℂ)‖ = 1) :
    ∃ f : H.toBordismB.carrier → ℂ, Continuous f ∧ InjOn f {y | (κ y).2 = 0} ∧
      (∀ y, f y ∈ closedBall 0 1) ∧
      ∀ y ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier, (κ y).2 = 0 → ‖f y‖ = 1 := by
  have hle : ∀ y, 0 ≤ ρ (κ y).1 := fun y => (sq_nonneg _).trans (hr.subset (mem_range_self y))
  have hint := isInteriorPoint_iff_sq_lt hκ.contMDiff hκ.injective hκ.bijective_mfderiv hρ hr h0
  refine ⟨fun y => φ ⟨(κ y).1, hle y⟩, ?_, fun y hy z hz h => ?_, fun y => Subtype.coe_prop _,
    fun y hy hy0 => hφ _ (eq_zero_of_mem_boundary hr hint hy hy0)⟩
  · exact continuous_subtype_val.comp (φ.continuous.comp
      ((continuous_fst.comp hκ.contMDiff.continuous).subtype_mk _))
  · exact hκ.injective (Prod.ext (congrArg Subtype.val (φ.injective (Subtype.ext h)))
      (Eq.trans hy (Eq.symm hz)))

omit [IsEmpty E.surface.carrier] in
theorem continuousOn_pointArc (i : Fin P.count) : ContinuousOn
    (fun t => H.toBordismB.outCollar (halfLineMk 0, P.interval i t)) (Icc (-1) 1) :=
  H.toBordismB.isOpenEmbedding_outCollar.continuous.comp_continuousOn
    (continuousOn_const.prodMk (P.contMDiffOn_interval i).continuousOn)

omit [IsEmpty E.surface.carrier] in
theorem pointArc_inj {i j : Fin P.count} {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) (h : H.toBordismB.outCollar (halfLineMk 0, P.interval i s) =
      H.toBordismB.outCollar (halfLineMk 0, P.interval j t)) : i = j ∧ s = t :=
  P.interval_injective i j s hs t ht (congrArg Prod.snd (H.toBordismB.injective_outCollar h))

omit [IsEmpty E.surface.carrier] in
theorem disjoint_pointArc : Pairwise fun i j => Disjoint (pointArc P H i) (pointArc P H j) := by
  intro i j hij
  rw [disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
  exact hij (pointArc_inj ht hs h).1.symm

omit [IsEmpty E.surface.carrier] [T2Space F] in
theorem IsFlatPresentation.pointArc_level (hκ : IsFlatPresentation G o point P H κ)
    {i : Fin P.count} {y : H.toBordismB.carrier} (hy : y ∈ pointArc P H i) : (κ y).2 = 0 := by
  obtain ⟨t, ht, rfl⟩ := hy
  obtain ⟨h, -, -, ε, -, he⟩ := hκ.ends i
  exact congrArg Prod.snd (he t ht)

omit [IsEmpty E.surface.carrier] in
theorem pointArc_subset_boundary (i : Fin P.count) :
    pointArc P H i ⊆ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier := by
  rintro _ ⟨t, -, rfl⟩
  rw [H.toBordismB.boundary_eq]
  exact Or.inr ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩

omit [IsEmpty E.surface.carrier] in
/-- The centres of the strands of one banded point. -/
theorem strandCentres_inter_pointArc (i : Fin P.count) :
    strandCentres P H ∩ pointArc P H i = range fun k =>
      H.toBordismB.outCollar (halfLineMk 0, P.interval i (cableCentre (P.colour i) k)) := by
  ext x
  constructor
  · rintro ⟨⟨j, rfl⟩, t, ht, h⟩
    obtain ⟨rfl, -⟩ := pointArc_inj ht (cableStrand_mem_Icc _ (by norm_num)) h
    exact ⟨(finSigmaFinEquiv.symm j).2, by simp [BandedPoints.cable, cableStrand]⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨j, hj⟩ := FurtherNotions.PointAction.exists_cable_eq P i k
    exact ⟨⟨j, by simp [hj, cableStrand]⟩, _, Ioo_subset_Icc_self (cableCentre_mem_Ioo k), rfl⟩

omit [IsEmpty E.surface.carrier] in
theorem strandCentres_subset : strandCentres P H ⊆ ⋃ i, pointArc P H i := by
  rintro _ ⟨j, rfl⟩
  exact mem_iUnion.2 ⟨_, _, cableStrand_mem_Icc _ (by norm_num), rfl⟩

/-- The components of one of two disjoint closed sets are components of both together. -/
theorem connectedComponentIn_union_of_isClosed {X : Type*} [TopologicalSpace X] {R L : Set X}
    (hR : IsClosed R) (hL : IsClosed L) (hd : Disjoint R L) {x : X} (hx : x ∈ R) :
    connectedComponentIn (R ∪ L) x = connectedComponentIn R x := by
  refine (connectedComponentIn_mono x subset_union_left).antisymm' ?_
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (Or.inl hx)) ?_
  exact subset_of_isPreconnected isPreconnected_connectedComponentIn hR hL hd
    (connectedComponentIn_subset _ _) (mem_connectedComponentIn (Or.inl hx)) hx

/-- **Flat turnbacks in a disc.**  If the surface of a planar handlebody is a disc with at least two
coloured points, a flat tangle without closed bands which joins two strands of one point has the
vector zero. -/
theorem IsFlatPresentation.mk_eq_zero_of_joined (hu : HasUniqueValues p A)
    (hκ : IsFlatPresentation G o point P H κ) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1}) (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0)
    {φ : {x | 0 ≤ ρ x} ≃ₜ closedBall (0 : ℂ) 1}
    (hφ : ∀ x : {x | 0 ≤ ρ x}, ρ x = 0 → ‖(φ x : ℂ)‖ = 1) {T K : Set H.toBordismB.carrier}
    (hT : P.IsTangle H.toBordismB.outCollar T) (hTK : Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ
      (fun j t => H.toBordismB.outCollar (halfLineMk 0, P.cable j t)) T K)
    (hflat : κ '' T ⊆ univ ×ˢ {0}) (hc : ∀ x ∈ K, (connectedComponentIn K x ∩
      (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier).Nonempty) {i i' : Fin P.count} (hii : i ≠ i')
    {k l : Fin (P.colour i)} (hkl : k ≠ l)
    (hj : H.toBordismB.outCollar (halfLineMk 0, P.interval i (cableCentre _ l)) ∈
      connectedComponentIn K
        (H.toBordismB.outCollar (halfLineMk 0, P.interval i (cableCentre _ k)))) :
    PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ = 0 := by
  obtain ⟨-, n, m, b, a, hp, hTp, hKp⟩ := id hTK
  rw [← bandLines_zero] at hKp
  subst hKp
  obtain ⟨f, hf, hfi, hf1, hfb⟩ := hκ.exists_flatCoordinate hρ hr h0 hφ
  have hsub : bandLines b a {0} ⊆ T := by
    rw [hTp, ← bandLines_Icc]
    exact union_subset_union (iUnion_mono fun i => image_mono (prod_mono Subset.rfl (by simp)))
      (iUnion_mono fun i => image_mono (prod_mono Subset.rfl (by simp)))
  obtain ⟨δ₀, hδ₀, hlevel⟩ := hκ.level
  have hline : ∀ j, a j '' (Icc 0 1 ×ˢ {0}) ⊆ bandLines b a {0} := fun j y hy =>
    Or.inr (mem_iUnion.2 ⟨j, hy⟩)
  have hKc : IsCompact (bandLines b a {0}) := by
    obtain ⟨j, -⟩ := exists_mem_line hp
      ((strandCentres_inter_pointArc i).superset ⟨k, rfl⟩).1
    rw [← union_sdiff_cancel (hline j)]
    exact (isCompact_bandLines hp j).1.union (isCompact_bandLines hp j).2
  have hj' : (pointArc P H i').Nonempty := ⟨_, 0, by norm_num, rfl⟩
  obtain ⟨k, k', hk, hkk⟩ := (joinsPairs_bandLines hT hp hTp hc).exists_neighbours
    (B := {y | (κ y).2 = 0}) hf.continuousOn hfi (fun y _ => hf1 y) (A := pointArc P H)
    (fun i => isCompact_Icc.image_of_continuousOn (continuousOn_pointArc i))
    (fun i y hy => hκ.pointArc_level hy)
    (fun i y hy => hfb y (pointArc_subset_boundary i hy) (hκ.pointArc_level hy)) disjoint_pointArc
    hKc (fun y hy => (hflat (mem_image_of_mem κ (hsub hy))).2) (fun y hy => by
      obtain ⟨j, hj⟩ := exists_mem_line hp hy
      exact hline j hj) strandCentres_subset hii hj' (continuousOn_pointArc i)
    (fun s hs t ht h => (pointArc_inj hs ht h).2) rfl (strictMono_cableCentre _)
    (fun k => Ioo_subset_Icc_self (cableCentre_mem_Ioo k)) (strandCentres_inter_pointArc i) hkl hj
  obtain ⟨j, hj⟩ := exists_mem_line hp
    ((strandCentres_inter_pointArc i).superset ⟨k, rfl⟩).1
  rw [connectedComponentIn_bandLines hp hj] at hkk
  obtain ⟨e, he⟩ := exists_joinsStrands hp (k := k) (k' := k') (fun h => by rw [h] at hk; omega)
    (j := j) fun l hl => by
      rcases hl with rfl | rfl
      exacts [hj, hkk]
  obtain ⟨δ, hδ, T', K', hT', hTK', hd, hTs, hKs, hturn⟩ := exists_turnedTangle hT hp hTp hk he hδ₀
  -- the arch is at level zero and has the same ends as the rectangle
  have hL0 : ∀ q ∈ domain, (κ (lowArch H.toBordismB P i k δ q)).2 = 0 := fun q hq =>
    hlevel i _ ⟨mul_nonneg hδ.1.le (height_mem hq).1,
      (mul_le_of_le_one_right hδ.1.le (height_mem hq).2).trans_lt hδ.2⟩ _
      (Icc_subset_Icc (cableStrand_mem_Icc k (by norm_num)).1
        (cableStrand_mem_Icc k' (by norm_num)).2 (pairPlace_mem hk hq))
  have hbd : ∀ y ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier, y ∈ a j '' (Icc 0 1 ×ˢ {0}) ↔
      y ∈ lowArch H.toBordismB P i k δ '' (Icc 0 1 ×ˢ {0}) := by
    have h1 := lowArch_ends H.toBordismB hk (δ := δ) 0
    have h2 := he 0 (by norm_num)
    rw [neg_zero] at h1 h2
    have h3 : ({a j (0, 0), a j (1, 0)} : Set H.toBordismB.carrier) =
        {lowArch H.toBordismB P i k δ (0, 0), lowArch H.toBordismB P i k δ (1, 0)} := by
      rw [h1.1, h1.2, ← h2.1, ← h2.2]
      cases e
      · simp [endGerm_false]
      · simp [endGerm_true, pair_comm]
    have h4 : ∀ {f : ℝ × ℝ → H.toBordismB.carrier}, (∀ q ∈ domain,
        f q ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier ↔ q.1 = 0 ∨ q.1 = 1) →
        ∀ y ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier, y ∈ f '' (Icc 0 1 ×ˢ {0}) ↔
          y ∈ ({f (0, 0), f (1, 0)} : Set H.toBordismB.carrier) := fun {f} hf y hy => by
      constructor
      · rintro ⟨⟨s, t⟩, ⟨hs, rfl : t = 0⟩, rfl⟩
        rcases (hf _ ⟨hs, by norm_num⟩).1 hy with h | h
        exacts [Or.inl (by rw [← h]), Or.inr (by rw [← h]; rfl)]
      · rintro (rfl | rfl)
        exacts [⟨(0, 0), by simp, rfl⟩, ⟨(1, 0), by simp, rfl⟩]
    intro y hy
    rw [h4 (fun q hq => ?_) y hy,
      h4 (fun q hq => lowArch_mem_boundary_iff H.toBordismB hδ.1 hq) y hy, h3]
    rw [← regionBoundary_univ_eq_boundary]
    exact (hp.2.2.2.2.2.2.1 j q hq).2
  have hR := (isCompact_bandLines hp j).2.isClosed
  have hL := (isCompact_bandLines hp j).1.isClosed
  have hL'c : ContinuousOn (lowArch H.toBordismB P i k δ) (Icc 0 1 ×ˢ {0}) :=
    (contMDiffOn_lowArch H.toBordismB hk hδ.1).1.continuousOn.mono centreLine_subset
  have hL' := ((isCompact_Icc.prod isCompact_singleton).image_of_continuousOn hL'c).isClosed
  have hRL' : Disjoint (bandLines b a {0} \ a j '' (Icc 0 1 ×ˢ {0}))
      (lowArch H.toBordismB P i k δ '' (Icc 0 1 ×ˢ {0})) := by
    refine (hd.mono (image_mono centreLine_subset) fun y hy => ?_).symm
    rw [hTp]
    exact bandLines_sdiff_subset hp j hy
  have hcomp : ∀ y ∈ bandLines b a {0} \ a j '' (Icc 0 1 ×ˢ {0}),
      connectedComponentIn (bandLines b a {0}) y = connectedComponentIn K' y := fun y hy => by
    rw [hKs, connectedComponentIn_union_of_isClosed hR hL' hRL' hy]
    conv_lhs => rw [← sdiff_union_of_subset (hline j)]
    exact connectedComponentIn_union_of_isClosed hR hL disjoint_sdiff_left hy
  have hcomp' : ∀ y ∈ lowArch H.toBordismB P i k δ '' (Icc 0 1 ×ˢ {0}), connectedComponentIn K' y =
      lowArch H.toBordismB P i k δ '' (Icc 0 1 ×ˢ {0}) := fun y hy => by
    rw [hKs, union_comm, connectedComponentIn_union_of_isClosed hL' hR hRL'.symm hy]
    exact ((isPreconnected_Icc.prod isPreconnected_singleton).image _ hL'c).connectedComponentIn hy
  refine (hκ.mk_eq_mk_of_disc hu hr ⟨φ⟩ hT hT' hTK hTK' hflat ?_ hc ?_ ?_).trans
    (PointStateSpace.mk_eq_zero_of_hasTurnback hturn)
  · rintro _ ⟨y, hy, rfl⟩
    rcases hTs hy with hy | ⟨q, hq, rfl⟩
    exacts [hflat ⟨y, hy, rfl⟩, ⟨mem_univ _, hL0 q hq⟩]
  · intro y hy
    rw [hKs] at hy
    rcases hy with hy | hy
    · rw [← hcomp y hy]
      exact hc y hy.1
    · rw [hcomp' y hy]
      have h1 := ((strandCentres_inter_pointArc (P := P) (H := H) i).superset ⟨k, rfl⟩).2
      exact ⟨_, (hbd _ (pointArc_subset_boundary i h1)).1 hj, pointArc_subset_boundary i h1⟩
  · intro y hy
    by_cases hyL : y ∈ a j '' (Icc 0 1 ×ˢ {0})
    · rw [connectedComponentIn_bandLines hp hyL, hcomp' y ((hbd y hy).1 hyL)]
      ext z
      exact and_congr_left fun hz => hbd z hz
    by_cases hyK : y ∈ bandLines b a {0}
    · rw [hcomp y ⟨hyK, hyL⟩]
    · rw [connectedComponentIn_eq_empty hyK, connectedComponentIn_eq_empty]
      rw [hKs]
      exact fun h => h.elim (fun h => hyK h.1) fun h => hyL ((hbd y hy).2 h)

end FurtherTheorems.GraphLikeBasis

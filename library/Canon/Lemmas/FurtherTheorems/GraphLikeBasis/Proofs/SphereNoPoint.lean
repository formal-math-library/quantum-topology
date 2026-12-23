/-
The graph-like basis of a sphere without coloured points.
-/
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.SplittingOddOrder
import Canon.Bridge.Proofs.GilmerMasbaum.HandlebodyModel.Transfer
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.RegionMap
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.Plane
import Canon.Bridge.Proofs.Skein.SpaceBracket
import Canon.Lemmas.Checks.Proofs.LollipopComplement
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatLinks
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.NoPoint
import Canon.Lemmas.WRT.PointStateSpace.ConnectedLattice

/-!
# The graph-like basis of a sphere without points

The lattice of a sphere is spanned by the vector of the ball, since the other vectors are its
multiples by brackets of links.  A lollipop tree without univalent vertices in a disc is a single
vertex, and its one graph-like vector is that of the ball.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_eq_smul_emptyVector`: the lattice of the sphere.
* `FurtherTheorems.GraphLikeBasis.exists_basis_sphere_of_count_eq_zero`: the basis.
-/

open scoped Manifold ContDiff
open BordismB WRT WRT.PointStateSpace Set Function Skein Canon.BHMVPlanar

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

open FlatLinks

variable {p nV : ℕ} {A : ℂˣ} {F : Type} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  {o : Manifold.Orientation (𝓡 2) F} {S E : ExtendedSurface} [IsEmpty E.surface.carrier]
  {H : ExtendedBordismB E S}

/-- Over a nonempty surface connected manifolds have no closed component. -/
theorem connectedLattice_le_lattice (hS : Nonempty S.surface.carrier) (P : BandedPoints S) :
    connectedLattice p A P ≤ lattice p A P := by
  obtain ⟨y⟩ := hS
  refine Submodule.span_mono ?_
  rintro v ⟨W, hW, rfl⟩
  exact ⟨W, fun x => ⟨W.2.1.toBordismB.outCollar (Manifold.halfLineMk 0, y), by simp, by
    rw [W.boundary_eq_image]
    exact ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩⟩, rfl⟩

/-- The state space of the standard ball has dimension at most one. -/
theorem finrank_bhmvStateSpace_ball {m : ℕ} (hm : 1 ≤ m)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) :
    Module.Finite ℂ (Canon.bhmvStateSpace ℂ A [0]) ∧
      Module.finrank ℂ (Canon.bhmvStateSpace ℂ A [0]) ≤ 1 := by
  obtain ⟨h, h'⟩ := finrank_bhmvStateSpace_le_card_colouredPath (g := 0) hm hA
  refine ⟨h, h'.trans (Fintype.card_le_one_iff.2 fun x y => Subtype.ext (Prod.ext
    (Subsingleton.elim _ _) (funext fun t => Fin.ext ?_)))⟩
  obtain rfl : t = 0 := Fin.ext (by omega)
  exact (Finset.mem_filter.1 x.2).2.1.trans (Finset.mem_filter.1 y.2).2.1.symm

/-- The bracket of links without components inside and outside the standard ball. -/
theorem spaceBracket_outerPairing_eq_one
    {L : Canon.FramedLink (𝓡 3) (Canon.standardHandlebodyUnion [0])} (hL : L.numComponents = 0)
    {K : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (hK) (hK0 : K.numComponents = 0) :
    Canon.Skein.SpaceBracket.spaceBracket A
      (outerPairing ℂ A K hK (Canon.bhmvStateSpace.vector ℂ A L)) = 1 := by
  obtain ⟨M, hM, h⟩ : ∃ M : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      M.numComponents = 0 ∧ outerPairing ℂ A K hK (Canon.bhmvStateSpace.vector ℂ A L) =
        Canon.SkeinModule.mk (Canon.standardOrientation 3) ℂ A M :=
    ⟨_, congrArg₂ (· + ·) hL hK0, (Finsupp.linearCombination_single ..).trans (one_smul ..)⟩
  rw [h]
  refine ((Finsupp.linearCombination_single ..).trans (one_smul ..)).trans ?_
  exact (OtherBridge.bracket_eq_linkValue A (OtherBridge.linkClass_eq_empty M hM)).symm.trans
    (FramedLink.bracket_empty A)

/-- **The lattice of the sphere** is spanned by the vector of the ball. -/
theorem exists_eq_smul_emptyVector (hp : p.Prime) (hp₅ : 5 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles 0)))
    (hH : Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody 0))
    {ι : F × ℝ → H.toBordismB.carrier}
    (hι : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι) (hι' : Injective ι)
    (hιo : (Skein.thickenedOrientation o).Preserves H.toBordismB.orientation ι)
    (hιr : range ι = ((𝓡∂ (2 + 1)).boundary H.toBordismB.carrier)ᶜ) :
    emptyVector p A H ≠ 0 ∧ ∀ v ∈ lattice p A (BandedPoints.empty S), ∃ c ∈ integralRing p A,
      v = c • emptyVector p A H := by
  obtain ⟨m, rfl⟩ := hp.odd_of_ne_two (by omega)
  have : Fact (2 * m + 1).Prime := ⟨hp⟩
  obtain ⟨P, e, hP, hei, her, he, heo⟩ :=
    Standardisation.Extraction.exists_planar_embedding hF o
  obtain ⟨ψ, hψ, -⟩ := exists_diffeomorph_planarRegion (g := 0) he hei
    (her.trans (by simp)) heo isCompact_empty (by simp)
  obtain ⟨Φ, Θ, hΦ, hΘ, -, hint⟩ := exists_handlebodyTransfer hp₅ hA H hH hι hι' hιo hιr ψ hψ
  set w := emptyVector (2 * m + 1) A H
  -- the vector of the ball is that of the empty link
  let b : Fin 0 → ℝ × ℝ → F × ℝ := Fin.elim0
  have hb : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) b :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have h0 : ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) = bandSet b := by
    ext x
    exact ⟨fun h => h.elim, fun ⟨i, _⟩ => i.elim0⟩
  have hw : Θ.symm w = Canon.bhmvStateSpace.vector ℂ A
      (OtherBridge.bandLink (OtherBridge.isBandGerm_comp_diffeomorph hb.isBandGerm
        (transferMap ψ))) := by
    have hι0 : ι '' (∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)) = ∅ := image_empty ι
    rw [← transferVector_mk ψ o hψ A 0 _ hb ∅ h0, LinearEquiv.symm_apply_eq, ← hΘ,
      hΦ.apply_map_mk hι.contMDiff hι' hιo ∅
        ((isTangle_empty_outCollar_iff H _).2 ⟨∅, FramedLink.coe_empty.trans hι0.symm⟩),
      mk_eq_emptyVector _ (by simp)]
  have hd : Disjoint (Canon.FramedLink.emptyLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))).image
      (Canon.standardHandlebodyUnion [0] : Set (EuclideanSpace ℝ (Fin 3))) := by
    simp [Canon.FramedLink.image, Canon.FramedLink.support, Canon.FramedLink.emptyLink]
  have hone : Canon.Skein.SpaceBracket.spaceBracket A (outerPairing ℂ A _ hd (Θ.symm w)) = 1 :=
    hw ▸ spaceBracket_outerPairing_eq_one rfl hd rfl
  have hw0 : Θ.symm w ≠ 0 := fun h => by simp [h] at hone
  refine ⟨fun h => hw0 (by rw [h, map_zero]), fun v hv => ?_⟩
  -- the space is a line, and coefficients are brackets
  obtain ⟨hfin, hle⟩ := finrank_bhmvStateSpace_ball (A := A) (m := m) (by omega) hA
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hw0).1 (le_antisymm hle
    (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hw0⟩)) (Θ.symm v)
  refine ⟨c, ?_, Θ.symm.injective (by rw [← hc, map_smul])⟩
  have h := hint _ hd v hv
  rw [← hc, map_smul, map_smul] at h
  exact (mul_one c) ▸ hone ▸ h

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A surface without points, with a single vertex as its graph, has one flat vector: that of the
handlebody. -/
theorem isFlatVector_iff_eq_emptyVector {G : StripGraph F nV 0} {loop : Fin 0 → Fin 0}
    {κ : H.toBordismB.carrier → F × ℝ} {colour : Fin 0 → ℕ}
    {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {n : Fin 0 → ℕ}
    {s : Finset (Σ i, Fin (n i))} {w : PointStateSpace p A (BandedPoints.empty S)} :
    IsFlatVector G loop H κ colour D s w ↔ w = emptyVector p A H := by
  have h0 : ∀ e, colour e = 0 := fun e => e.elim0
  constructor
  · rintro ⟨C, Z, l, T, K, hT, hC, hZ, -, hTK, hK, -, rfl⟩
    exact mk_eq_emptyVector hT fun h =>
      have ⟨q, _⟩ := (nonempty_iff_of_image_eq h0 hC hZ hTK hK).1 h
      q.1.elim0
  · rintro rfl
    have hT : (BandedPoints.empty S).IsTangle H.toBordismB.outCollar ∅ :=
      (isTangle_empty_outCollar_iff H _).2 ⟨∅, FramedLink.coe_empty⟩
    exact ⟨∅, fun _ => ∅, fun _ => 0, ∅, ∅, hT, isTangleState_empty h0, fun q => q.1.elim0,
      fun q => q.1.elim0, isRelFramingOf_empty, by simp, by simp,
      mk_eq_emptyVector hT not_nonempty_empty⟩

/-- **The graph-like basis of a sphere without points.** -/
theorem exists_basis_sphere_of_count_eq_zero {nE : ℕ} {G : StripGraph F nV nE}
    {loop : Fin 0 → Fin nE} {P : BandedPoints S} {κ : H.toBordismB.carrier → F × ℝ}
    {point : Fin nV → ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hG : IsGraphLikeTree G loop)
    (hH : Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody 0))
    (hκ : IsFlatPresentation G o point P H κ) (h0 : P.count = 0) :
    ∃ b : Module.Basis (lollipopColourings G loop p point) (integralRing p A)
        (connectedLattice p A P),
      ∀ (σ : lollipopColourings G loop p point) (v : PointStateSpace p A P),
        IsFlatGraphVector G loop H κ σ v ↔ v = b σ := by
  obtain rfl := eq_empty_of_count_eq_zero h0
  have hv : ∀ v, (G.halfEdges v).card ≠ 1 := fun v hv => by
    obtain ⟨h, hh⟩ := Finset.card_pos.1 (hv ▸ one_pos)
    obtain rfl : G.ends h.1 h.2 = v := (Finset.mem_filter.1 hh).2
    obtain ⟨i, -⟩ := hκ.points h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
    exact i.elim0
  -- the graph is a single vertex
  obtain ⟨-, -, hsh⟩ | ⟨-, hF, hr, hG⟩ := hG
  · exact absurd hsh.2.2.1 (by simp [hv])
  obtain ⟨rfl, rfl⟩ : nV = 1 ∧ nE = 0 := hG.resolve_right fun h => by
    have h1 := Checks.BandedGraph.sum_card_halfEdges G
    have h2 := Checks.BandedGraph.card_edges_add_one hF hr
    rw [Finset.sum_congr rfl fun v _ => (h v).resolve_right (hv v)] at h1
    simp at h1
    omega
  obtain ⟨ρ, hρ, hr, hc, hd⟩ := hκ.range_eq
  obtain ⟨ι, -, ⟨hι, hι', hιo, hιr⟩, -⟩ :=
    exists_innerMap hκ.contMDiff hκ.injective hκ.preserves hρ hr hc hd
  obtain ⟨hw, hlat⟩ := exists_eq_smul_emptyVector hp hp₅ hA hF hH hι hι' hιo hιr
  let _ : Unique (lollipopColourings G loop p point) :=
    { default := ⟨Fin.elim0, fun i => i.elim0, fun v h => (hv v h).elim, fun _ _ h => h.1.elim0⟩
      uniq := fun σ => Subtype.ext (Subsingleton.elim _ _) }
  -- the ball has boundary, since its interior is not compact
  have hS : Nonempty S.surface.carrier := by
    by_contra hS
    rw [not_nonempty_iff] at hS
    obtain ⟨f⟩ := G.disc_homeomorph 0
    have hr : range ι = univ := by
      rw [hιr, H.toBordismB.boundary_eq]
      refine eq_univ_of_forall fun x => ?_
      rintro (⟨⟨-, y⟩, -⟩ | ⟨⟨-, y⟩, -⟩) <;> exact isEmptyElim y
    have h1 : IsCompact (univ : Set (F × ℝ)) := by
      rw [(hι.isLocalHomeomorph.isOpenEmbedding_of_injective hι').isEmbedding.isCompact_iff,
        image_univ, hr]
      exact isCompact_univ
    have : Nonempty F := ⟨f.symm ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
    have h2 := h1.image continuous_snd
    rw [image_univ, Prod.snd_surjective.range_eq] at h2
    exact noncompact_univ ℝ h2
  have hli : LinearIndependent (integralRing p A)
      fun _ : lollipopColourings G loop p point => emptyVector p A H :=
    (linearIndependent_unique_iff.2 hw : LinearIndependent ℂ _).restrict_scalars fun r s h =>
      Subtype.ext (by simpa [Subring.smul_def] using h)
  have hspan : Submodule.span (integralRing p A)
      (range fun _ : lollipopColourings G loop p point => emptyVector p A H) =
        connectedLattice p A (BandedPoints.empty S) := by
    rw [range_const]
    refine le_antisymm (Submodule.span_le.2 (singleton_subset_iff.2 ?_)) fun v hv => ?_
    · obtain ⟨f⟩ := hH
      have : PathConnectedSpace (Manifold3.handlebody 0) :=
        isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_handlebody 0)
      exact Submodule.subset_span ⟨_, f.symm.surjective.connectedSpace f.symm.continuous, rfl⟩
    · obtain ⟨c, hc, rfl⟩ := hlat v (connectedLattice_le_lattice hS _ hv)
      exact Submodule.smul_mem _ (⟨c, hc⟩ : integralRing p A) (Submodule.mem_span_singleton_self _)
  refine ⟨(Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan), fun σ v => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]
  have hsum : ∀ w : (∀ e, TemperleyLiebB.Diagram (halfStickColouring G loop σ.1 e)
      (halfStickColouring G loop σ.1 e)) → Finset (Σ i, Fin (loopExponent G loop σ.1 i)) →
        PointStateSpace p A (BandedPoints.empty S), (∀ D s, w D s = emptyVector p A H) →
      relLollipopFactor G loop A σ.1 • ∑ D, ∑ s,
        ((1 - (A : ℂ) ^ 2)⁻¹ ^ (∑ i, loopExponent G loop σ.1 i) * 2 ^ sᶜ.card *
          ∏ e, (TemperleyLiebB.TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)
            (halfStickColouring G loop σ.1 e)).repr (TemperleyLiebB.jonesWenzl ℂ _
              (halfStickColouring G loop σ.1 e)) (D e)) • w D s = emptyVector p A H :=
    fun w hw => by
      rw [sum_eq (fun e => e.elim0) (fun s => (1 - (A : ℂ) ^ 2)⁻¹ ^
        (∑ i, loopExponent G loop σ.1 i) * 2 ^ sᶜ.card) (v := emptyVector p A H)
        (fun D => hw D ∅) fun D s ⟨q, _⟩ => q.1.elim0]
      simp [relLollipopFactor]
  simp only [IsFlatGraphVector, isFlatVector_iff_eq_emptyVector]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hsum w hw
  · rintro rfl
    exact ⟨fun _ _ => emptyVector p A H, fun _ _ => rfl, (hsum _ fun _ _ => rfl).symm⟩

end FurtherTheorems.GraphLikeBasis

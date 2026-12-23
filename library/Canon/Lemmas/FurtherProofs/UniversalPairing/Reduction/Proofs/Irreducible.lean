/-
Irreducible cappings of a manifold bounded by a surface.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Equivalent
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.FromSum
import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleExterior
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.SphereCap
import Canon.TopManifold.PrimeDecomposition.Proofs.Existence
import Canon.TopManifold.PrimeDecomposition.Proofs.Irreducible

/-!
# Irreducible cappings

A connected compact three-manifold bounded by a surface has finitely many disjoint smooth spheres
such that the manifold, cut along the spheres and with the ends capped, is irreducible and without
components which are spheres.  The spheres are those of a least prime decomposition, with smooth
collars.

## Main results

* `UniversalPairing.exists_isDecomposition`: decompositions by spheres exist.
* `UniversalPairing.isIrreducible_of_isPuncturing`: the capping of a decomposition is irreducible.
* `UniversalPairing.exists_subset_isDecomposition`: least families have no trivial pieces.
* `UniversalPairing.exists_isCapping_isIrreducible`: irreducible cappings exist.
-/

open Set Metric Filter Function Topology BordismB KneserMilnor TopManifold
open scoped Manifold ContDiff

noncomputable section

universe u

namespace UniversalPairing

/-- The unit sphere of space. -/
private abbrev S2 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- Every compact connected oriented three-manifold has a decomposition by spheres. -/
theorem exists_isDecomposition (M : TopManifold.OrientedManifold.{u} 3) [CompactSpace M.carrier]
    [ConnectedSpace M.carrier] : ∃ F : Set (Set M.carrier), IsDecomposition F := by
  by_cases hM : Nonempty (M.carrier ≃ₜ S3)
  · obtain ⟨e⟩ := hM
    refine ⟨∅, ⟨finite_empty, pairwiseDisjoint_empty, fun S hS => hS.elim⟩, fun P hP => .inl ?_⟩
    obtain ⟨x, hx, rfl⟩ := hP
    have h : connectedComponentIn (cut (∅ : Set (Set M.carrier))) x = univ := by
      rw [cut, sUnion_empty, compl_empty, connectedComponentIn_univ,
        PreconnectedSpace.connectedComponent_eq_univ]
    rw [h]
    exact ⟨e, e.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal, by simp⟩
  · obtain ⟨L, hL, hP, hit⟩ := exists_isIteratedConnectedSum_isPrime_proved M hM
    obtain ⟨F, hF, -⟩ := exists_decomposition_of_isIterated L M hL (fun P hPm => by
      obtain ⟨_, _, -, hprime⟩ := hP P hPm
      exact isIrreducible_or_homeomorph_circle_prod_sphere_of_isPrime_proved P hprime) hit
    exact ⟨F, hF⟩

/-- A component of the capping of a family of spheres is the capping of one piece. -/
theorem component_isPuncturing {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyConnectedSpace X] [TopologicalSpace Y] (hY : IsTopologicalManifold 3 Y)
    {F : Set (Set X)} (hF : IsSphereFamily F) {f : X → Y} (hf : IsPuncturing (cut F) f) (z : Y) :
    cut F ∩ f ⁻¹' connectedComponent z ∈ cutComponents F ∧
      IsOpenEmbedding (fun p : ↥(cut F ∩ f ⁻¹' connectedComponent z) =>
        (⟨f p, p.2.2⟩ : connectedComponent z)) ∧
      (range fun p : ↥(cut F ∩ f ⁻¹' connectedComponent z) =>
        (⟨f p, p.2.2⟩ : connectedComponent z))ᶜ.Finite := by
  have := hY.t2Space
  have := hY.locallyPathConnectedSpace
  set Z := connectedComponent z with hZ
  have hZo : IsOpen Z := isOpen_connectedComponent
  have hcut : IsOpen (cut F) := hF.isOpen_cut
  obtain ⟨_, ⟨x, hx, rfl⟩, hxZ⟩ : (f '' cut F ∩ Z).Nonempty := by
    have h := (dense_compl_finite hY hf.2).inter_open_nonempty Z hZo ⟨_, mem_connectedComponent⟩
    rwa [compl_compl, inter_comm] at h
  set P := cut F ∩ f ⁻¹' Z
  have hPo : IsOpen P := hf.continuousOn.isOpen_inter_preimage hcut hZo
  have hPc : IsPreconnected P := by
    refine hf.isPreconnected_of_image inter_subset_left ?_
    rw [show f '' P = Z \ (f '' cut F)ᶜ by rw [image_inter_preimage, sdiff_compl, inter_comm]]
    exact isPreconnected_diff_finite hY hZo isPreconnected_connectedComponent hf.2
  refine ⟨⟨x, hx, subset_antisymm (hPc.subset_connectedComponentIn ⟨hx, hxZ⟩ inter_subset_left)
    fun y hy => ⟨connectedComponentIn_subset _ _ hy, ?_⟩⟩, ?_, ?_⟩
  · have h := (isPreconnected_connectedComponentIn.image f (hf.continuousOn.mono
      (connectedComponentIn_subset (cut F) x))).subset_connectedComponent
      (mem_image_of_mem f (mem_connectedComponentIn hx)) (mem_image_of_mem f hy)
    rwa [← connectedComponent_eq hxZ] at h
  · refine IsOpenEmbedding.of_comp _ hZo.isOpenEmbedding_subtypeVal ?_
    exact hf.1.comp (IsOpenEmbedding.inclusion (inter_subset_left : P ⊆ cut F)
      (hPo.preimage continuous_subtype_val))
  · refine (hf.2.preimage Subtype.val_injective.injOn).subset fun z hz => ?_
    rintro ⟨y, hy, hyz⟩
    exact hz ⟨⟨y, hy, by rw [mem_preimage, hyz]; exact z.2⟩, Subtype.ext hyz⟩

section Capping

variable {M : TopManifold.OrientedManifold.{u} 3} {F : Set (Set M.carrier)} {X : Type*}
  [TopologicalSpace X] {f : M.carrier → X}

/-- The capping of all pieces of a decomposition is irreducible. -/
theorem isIrreducible_of_isPuncturing (hF : IsDecomposition F) [CompactSpace X]
    (hX : IsTopologicalManifold 3 X) (hf : IsPuncturing (cut F) f) :
    Manifold3.IsIrreducible X := by
  have := hX.t2Space
  have := hX.locallyPathConnectedSpace
  have := M.isTopologicalManifold.t2Space
  have := M.isTopologicalManifold.locallyPathConnectedSpace
  intro c hc
  obtain ⟨v⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨hPm, hPf, hfin⟩ := component_isPuncturing hX hF.isSphereFamily hf (c (v, 0))
  -- the component of the sphere
  set Z := connectedComponent (c (v, 0)) with hZ
  have hZo : IsOpen Z := isOpen_connectedComponent
  have : PreconnectedSpace S2 := Subtype.preconnectedSpace
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1)
  have hcZ : ∀ q, c q ∈ Z := fun q =>
    (isPreconnected_range hc.continuous).subset_connectedComponent ⟨_, rfl⟩ ⟨q, rfl⟩
  have : CompactSpace Z := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have hZm : IsTopologicalManifold 3 Z := hX.of_isOpenEmbedding hZo.isOpenEmbedding_subtypeVal
  -- it is irreducible
  have hZi : Manifold3.IsIrreducible Z := by
    rcases hF.isGoodPiece _ hPm with ⟨e, he⟩ | ⟨Y, ⟨hYc, e, he, -⟩, hY⟩
    · obtain ⟨Φ, -⟩ := exists_homeomorph_extending_punctures hZm (X' := S3)
        .of_chartedSpace_euclideanSpace hPf hfin he.1 he.finite_compl_range
      exact Manifold3.forall_bicollar_exists_ball_of_homeomorph Φ.symm
        fun d hd => Manifold3.exists_ball_of_bicollar_sphere hd
    · obtain ⟨Φ, -⟩ := exists_homeomorph_extending_punctures hZm Y.isTopologicalManifold hPf hfin
        he.1 he.finite_compl_range
      exact Manifold3.forall_bicollar_exists_ball_of_homeomorph Φ.symm hY
  obtain ⟨b, hb, hbo, hbs⟩ := hZi (fun q => ⟨c q, hcZ q⟩)
    (IsOpenEmbedding.of_comp _ hZo.isOpenEmbedding_subtypeVal hc)
  refine ⟨fun x => b x, IsEmbedding.subtypeVal.comp hb, ?_, ?_⟩
  · have := hZo.isOpenEmbedding_subtypeVal.isOpenMap _ hbo
    rwa [image_image] at this
  · have := congrArg (Subtype.val '' ·) hbs
    simp only [image_image, ← range_comp] at this
    exact this

/-- If no piece is trivial then no component of the capping is a sphere. -/
theorem isEmpty_homeomorph_of_isPuncturing (hF : IsSphereFamily F)
    (ht : ∀ P ∈ cutComponents F, ¬ IsTrivialPiece P) (hX : IsTopologicalManifold 3 X)
    (hf : IsPuncturing (cut F) f) (z : X) : IsEmpty (connectedComponent z ≃ₜ S3) := by
  classical
  have := M.isTopologicalManifold.t2Space
  have := M.isTopologicalManifold.locallyPathConnectedSpace
  obtain ⟨hPm, hPf, hfin⟩ := component_isPuncturing hX hF hf z
  refine ⟨fun e => ht _ hPm
    ⟨fun x => if h : f x ∈ connectedComponent z then e ⟨f x, h⟩ else e ⟨z, mem_connectedComponent⟩,
      ?_⟩⟩
  have heq : (cut F ∩ f ⁻¹' connectedComponent z).domRestrict (fun x =>
      if h : f x ∈ connectedComponent z then e ⟨f x, h⟩ else e ⟨z, mem_connectedComponent⟩) =
      e ∘ fun p : ↥(cut F ∩ f ⁻¹' connectedComponent z) =>
        (⟨f p, p.2.2⟩ : connectedComponent z) := funext fun p => dif_pos p.2.2
  refine ⟨heq ▸ e.isOpenEmbedding.comp hPf, ?_⟩
  rw [← range_domRestrict, heq, range_comp, ← e.image_compl]
  exact hfin.image e

end Capping

/-- **Least families.**  A decomposition of a connected manifold with boundary contains one without
trivial pieces. -/
theorem exists_subset_isDecomposition {M : TopManifold.OrientedManifold.{u} 3}
    [ConnectedSpace M.carrier] (hb : (boundary 3 M.carrier).Nonempty) {F : Set (Set M.carrier)}
    (hF : IsDecomposition F) :
    ∃ G ⊆ F, IsDecomposition G ∧ ∀ P ∈ cutComponents G, ¬ IsTrivialPiece P := by
  induction hn : F.ncard using Nat.strong_induction_on generalizing F with | _ n ih =>
  by_cases hQ : ∀ P ∈ cutComponents F, ¬ IsTrivialPiece P
  · exact ⟨F, Subset.rfl, hF, hQ⟩
  push Not at hQ
  obtain ⟨Q, hQ, hQt⟩ := hQ
  have := M.isTopologicalManifold.t2Space
  have := M.isTopologicalManifold.locallyPathConnectedSpace
  obtain ⟨v⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hS2 : IsPreconnected (univ : Set S2) := by
    have : PreconnectedSpace S2 := Subtype.preconnectedSpace
      (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1)
    exact isPreconnected_univ
  have hQo := hF.isSphereFamily.isOpen_of_mem hQ
  obtain ⟨-, hQn, hQcut⟩ := cutComponents_spec hQ
  -- the sides of a collar
  have hside : ∀ {S : Set M.carrier} {c : S2 × ℝ → M.carrier}, IsOpenEmbedding c →
      (range fun x => c (x, 0)) = S → range c ⊆ cut (F \ {S}) → ∀ {T : Set ℝ}, IsPreconnected T →
      (0 : ℝ) ∉ T → ∀ {P}, P ∈ cutComponents F → ∀ {x t}, t ∈ T → c (x, t) ∈ P →
      ∀ y, ∀ s ∈ T, c (y, s) ∈ P := by
    intro S c hc hcS hcF T hT h0 P hP x t ht hxt y s hs
    refine subset_of_mem_cutComponents hP ((hS2.prod hT).image _ hc.continuous.continuousOn) ?_
      ⟨_, ⟨(x, t), ⟨trivial, ht⟩, rfl⟩, hxt⟩ ⟨(y, s), ⟨trivial, hs⟩, rfl⟩
    rintro _ ⟨⟨u, r⟩, ⟨-, hr⟩, rfl⟩
    exact collar_mem_cut hc hcS hcF u fun h => h0 (h ▸ hr)
  -- a sphere with the trivial piece on one side only
  obtain ⟨S, hS, c, hc, hcS, hcF, h1, h2⟩ : ∃ S ∈ F, ∃ c : S2 × ℝ → M.carrier,
      IsOpenEmbedding c ∧ (range fun x => c (x, 0)) = S ∧ range c ⊆ cut (F \ {S}) ∧
      c (v, 1) ∉ Q ∧ c (v, -1) ∈ Q := by
    by_contra hno
    push Not at hno
    choose c hc hcS hcF using fun S : F => hF.isSphereFamily.exists_collar S.2
    have hiff : ∀ S, c S (v, 1) ∈ Q ↔ c S (v, -1) ∈ Q := fun S => by
      refine ⟨fun h => ?_, fun h => by_contra fun h' => hno S S.2 (c S) (hc S) (hcS S) (hcF S) h' h⟩
      by_contra h'
      refine hno S S.2 (fun q => c S (q.1, -q.2)) ?_ ?_ ?_ h' (by simpa using h)
      · exact (hc S).comp (IsOpenEmbedding.id.prodMap (Homeomorph.neg ℝ).isOpenEmbedding)
      · simpa using hcS S
      · rintro _ ⟨q, rfl⟩
        exact hcF S ⟨_, rfl⟩
    have hin : ∀ S x t, t ≠ 0 → (c S (x, t) ∈ Q ↔ c S (v, 1) ∈ Q) := fun S x t ht => by
      rcases ht.lt_or_gt with ht | ht
      · rw [hiff]
        exact ⟨fun h => hside (hc S) (hcS S) (hcF S) isPreconnected_Iio self_notMem_Iio hQ ht h v
          (-1) (by simp), fun h => hside (hc S) (hcS S) (hcF S) isPreconnected_Iio self_notMem_Iio
          hQ (t := -1) (by simp) h x t ht⟩
      · exact ⟨fun h => hside (hc S) (hcS S) (hcF S) isPreconnected_Ioi self_notMem_Ioi hQ ht h v
          1 (by simp), fun h => hside (hc S) (hcS S) (hcF S) isPreconnected_Ioi self_notMem_Ioi
          hQ (t := 1) (by simp) h x t ht⟩
    set W : Set M.carrier := Q ∪ ⋃ S ∈ {S : F | c S (v, 1) ∈ Q}, range (c S)
    have hmid : ∀ S x, c S (x, 0) ∉ Q := fun S x h => hQcut h ⟨S, S.2, (hcS S).subset ⟨x, rfl⟩⟩
    -- collars away from the trivial piece do not meet the set
    have hoff : ∀ S, c S (v, 1) ∉ Q → ∀ q, c S q ∉ W := by
      rintro S hS ⟨x, t⟩ (h | h)
      · rcases eq_or_ne t 0 with rfl | ht
        · exact hmid S x h
        · exact hS ((hin S x t ht).1 h)
      · obtain ⟨T, hT, ⟨y, s⟩, hys⟩ := mem_iUnion₂.1 h
        rcases eq_or_ne s 0 with rfl | hs
        · refine hcF S ⟨(x, t), rfl⟩ ⟨T, ⟨T.2, fun e => ?_⟩, hys ▸ (hcS T).subset ⟨y, rfl⟩⟩
          obtain rfl : T = S := Subtype.ext e
          exact hS hT
        · have h' : c S (x, t) ∈ Q := hys ▸ (hin T y s hs).2 hT
          rcases eq_or_ne t 0 with rfl | ht
          · exact hmid S x h'
          · exact hS ((hin S x t ht).1 h')
    have hW : IsClopen W := by
      refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_),
        hQo.union (isOpen_biUnion fun S _ => (hc S).isOpen_range)⟩
      by_cases hxF : x ∈ cut F
      · have hR : connectedComponentIn (cut F) x ∈ cutComponents F := ⟨x, hxF, rfl⟩
        have hne : connectedComponentIn (cut F) x ≠ Q := fun h =>
          hx (.inl (h ▸ mem_connectedComponentIn hxF))
        have hd := disjoint_left.1 (pairwiseDisjoint_cutComponents hR hQ hne)
        refine mem_of_superset ((hF.isSphereFamily.isOpen_of_mem hR).mem_nhds
          (mem_connectedComponentIn hxF)) fun y hy hyW => ?_
        rcases hyW with h | h
        · exact hd hy h
        · obtain ⟨T, hT, ⟨z, s⟩, rfl⟩ := mem_iUnion₂.1 h
          rcases eq_or_ne s 0 with rfl | hs
          · exact (cutComponents_spec hR).2.2 hy ⟨T, T.2, (hcS T).subset ⟨z, rfl⟩⟩
          · exact hd hy ((hin T z s hs).2 hT)
      · obtain ⟨T, hT, hxT⟩ := not_notMem.1 hxF
        obtain ⟨z, rfl⟩ := (hcS ⟨T, hT⟩).superset hxT
        have hT' : c ⟨T, hT⟩ (v, 1) ∉ Q := fun h =>
          hx (.inr (mem_iUnion₂.2 ⟨⟨T, hT⟩, h, _, rfl⟩))
        exact mem_of_superset ((hc ⟨T, hT⟩).isOpen_range.mem_nhds ⟨_, rfl⟩)
          (by rintro _ ⟨q, rfl⟩; exact hoff _ hT' q)
    obtain ⟨b, hb⟩ := hb
    have hbW : b ∈ W := by
      rw [(isClopen_iff.1 hW).resolve_left (hQn.mono subset_union_left).ne_empty]
      trivial
    rcases hbW with h | h
    · obtain ⟨e, he⟩ := hQt
      have h3 := (mem_boundary_iff_of_isOpenEmbedding (n := 3) he.1 ⟨b, h⟩).2
        (by rwa [boundary_subtype_of_isOpen hQo])
      rw [boundary_eq_empty_of_forall_exists_chart fun x =>
        ⟨chartAt (EuclideanSpace ℝ (Fin 3)) x, mem_chart_source _ x⟩] at h3
      exact h3
    · obtain ⟨T, -, q, rfl⟩ := mem_iUnion₂.1 h
      obtain ⟨r, hr, -, -⟩ := Manifold3.RoundSphere.exists_isOpenEmbedding_radial
        (EuclideanSpace ℝ (Fin 3))
      rw [mem_boundary_iff_of_isOpenEmbedding (hc T), ← mem_boundary_iff_of_isOpenEmbedding hr,
        boundary_euclideanSpace] at hb
      exact hb
  -- it is removed
  have hv : c (v, 1) ∈ cut F := collar_mem_cut hc hcS hcF v one_ne_zero
  have hP : connectedComponentIn (cut F) (c (v, 1)) ∈ cutComponents F := ⟨_, hv, rfl⟩
  have hF' := (hF.remove hS hc hcS hcF hP hQ (fun h => h1 (h ▸ mem_connectedComponentIn hv))
    (fun u t ht => hside hc hcS hcF isPreconnected_Ioi self_notMem_Ioi hP (t := 1) (by simp)
      (mem_connectedComponentIn hv) u t ht)
    (fun u t ht => hside hc hcS hcF isPreconnected_Iio self_notMem_Iio hQ (t := -1) (by simp) h2
      u t ht) hQt).1
  obtain ⟨G, hG, h⟩ :=
    ih _ (hn ▸ ncard_sdiff_singleton_lt_of_mem hS hF.isSphereFamily.finite) hF' rfl
  exact ⟨G, hG.trans sdiff_subset, h⟩

variable {S : ClosedOrientedManifold 2}

/-- A manifold bounded by a surface is a topological manifold. -/
theorem isTopologicalManifold_carrier (A : SigmaManifold S) : IsTopologicalManifold 3 A.carrier :=
  isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩

/-- A manifold bounded by a surface is orientable as a topological manifold. -/
theorem nonempty_orientation_carrier (A : SigmaManifold S) :
    Nonempty (TopManifold.Orientation 3 A.carrier) := by
  obtain ⟨a, ha⟩ := A.exists_isCollar
  obtain ⟨X, i, j, h⟩ := SigmaManifold.exists_isUnionAlong ha ha
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) X.carrier
  have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  obtain ⟨o⟩ : Nonempty (TopManifold.Orientation 3 X.carrier) := by
    rw [← h3]
    exact (Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡 3) (M := X.carrier)).1
      ⟨X.orientation⟩
  exact FiniteTypeFoundations.nonempty_orientation_of_injective (isTopologicalManifold_carrier A)
    .of_chartedSpace_euclideanSpace o h.2.2.1.continuous h.2.2.2.2.1

/-- The line is carried into an interval by a diffeomorphism. -/
private theorem isLocalDiffeomorph_arctan :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      fun q : S2 × ℝ => (q.1, Real.arctan q.2) := fun _ =>
  ⟨{ toFun := fun q => (q.1, Real.arctan q.2)
     invFun := fun q => (q.1, Real.tan q.2)
     source := univ
     target := univ ×ˢ Ioo (-(Real.pi / 2)) (Real.pi / 2)
     map_source' := fun q _ => ⟨trivial, Real.arctan_mem_Ioo q.2⟩
     map_target' := fun _ _ => trivial
     left_inv' := fun _ _ => Prod.ext rfl (Real.tan_arctan _)
     right_inv' := fun _ hq => Prod.ext rfl (Real.arctan_tan hq.2.1 hq.2.2)
     open_source := isOpen_univ
     open_target := isOpen_univ.prod isOpen_Ioo
     contMDiffOn_toFun := (contMDiff_fst.prodMk
       (Real.contDiff_arctan.contMDiff.comp contMDiff_snd)).contMDiffOn
     contMDiffOn_invFun := fun q hq => (contMDiffAt_fst.prodMk
       ((Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo hq.2).ne').contMDiffAt.comp q
         contMDiffAt_snd)).contMDiffWithinAt }, trivial, fun _ _ => rfl⟩

/-- **Irreducible cappings.**  A connected manifold bounded by a surface, cut along suitable
disjoint spheres and capped, is irreducible and has no component which is a sphere. -/
theorem exists_isCapping_isIrreducible [Nonempty S.carrier] (A : SigmaManifold S)
    [ConnectedSpace A.carrier] :
    ∃ (A' : SigmaManifold S) (F : Set (Set A.carrier)) (f : A.carrier → A'.carrier),
      IsSphereFamily F ∧ IsCapping ∅ id (⋃₀ F) f ∧ Manifold3.IsIrreducible A'.carrier ∧
        ∀ z : A'.carrier, IsEmpty (connectedComponent z ≃ₜ S3) := by
  classical
  obtain ⟨o⟩ := nonempty_orientation_carrier A
  let M : TopManifold.OrientedManifold 3 := ⟨A.carrier, isTopologicalManifold_carrier A, o⟩
  have : CompactSpace M.carrier := inferInstanceAs (CompactSpace A.carrier)
  have : ConnectedSpace M.carrier := inferInstanceAs (ConnectedSpace A.carrier)
  obtain ⟨F₀, hF₀⟩ := exists_isDecomposition M
  obtain ⟨N, _, _, _, _, ι, hι, hιe, hιr⟩ := Canon.exists_interiorManifold_of_equiv (𝓡∂ 3) A.carrier
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
  have hb : boundary 3 M.carrier = (𝓡∂ 3).boundary A.carrier := boundary_eq_modelBoundary
  obtain ⟨m, c, hc, hcd, hcs, hF, -⟩ := hF₀.exists_smooth (M := M) (ι := ι) hιe (by
    rw [hιr, ← ModelWithCorners.compl_boundary, ← hb]
    exact Set.ext fun _ => ⟨fun h _ => h, fun h => h⟩)
  obtain ⟨p⟩ := ‹Nonempty S.carrier›
  obtain ⟨G, hGF, hG, hGt⟩ := exists_subset_isDecomposition
    ⟨A.boundaryMap p, hb ▸ A.isBoundary_boundaryMap.2.2.1 ▸ mem_range_self p⟩ hF
  -- collars which are smooth everywhere
  let ε := (Fintype.equivFin {k : Fin m // (ι '' range fun v => c k (v, 0)) ∈ G}).symm
  let d : _ → S2 × ℝ → A.carrier := fun k q => ι (c (ε k) (q.1, Real.arctan q.2))
  have hd : ∀ k, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (d k) := fun k q => by
    have h2 : |Real.arctan q.2| ≤ 2 := abs_le.2
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan q.2, Real.pi_le_four],
        by linarith [Real.arctan_lt_pi_div_two q.2, Real.pi_le_four]⟩
    exact ((isLocalDiffeomorph_arctan q).comp (K := 𝓡 3) (P := N)
      (hcs (ε k) (q.1, Real.arctan q.2) h2)).comp (K := 𝓡∂ 3) (P := A.carrier) (hι _)
  have hdi : ∀ k, Injective (d k) := fun k p q h => by
    have h1 := Prod.ext_iff.1 ((hc (ε k)).injective (hιe.injective h))
    exact Prod.ext h1.1 (Real.arctan_injective h1.2)
  have hdd : Pairwise fun k l => Disjoint (range (d k)) (range (d l)) := fun k l hkl => by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact disjoint_left.1 (hcd fun h => hkl (ε.injective (Subtype.ext h))) ⟨_, rfl⟩
      ⟨_, hιe.injective hq⟩
  obtain ⟨A', f, hf⟩ := exists_isCapping_spheres _ A d hd hdi hdd
  have hK : ⋃₀ G = ⋃ k, range fun u => d k (u, 0) := by
    have hdk : ∀ k, (range fun u => d k (u, 0)) = ι '' range fun v => c (ε k) (v, 0) := fun k => by
      rw [← range_comp]
      exact congrArg range (funext fun v => by simp [d])
    refine subset_antisymm (sUnion_subset fun T hT => ?_)
      (iUnion_subset fun k => (hdk k) ▸ subset_sUnion_of_mem (ε k).2)
    obtain ⟨k, rfl⟩ := hGF hT
    refine subset_iUnion_of_subset (ε.symm ⟨k, hT⟩) ?_
    rw [hdk, Equiv.apply_symm_apply]
    exact Subset.rfl
  rw [← hK] at hf
  exact ⟨A', G, f, hG.isSphereFamily, hf,
    isIrreducible_of_isPuncturing hG (isTopologicalManifold_carrier A') hf.isPuncturing,
    isEmpty_homeomorph_of_isPuncturing hG.isSphereFamily hGt (isTopologicalManifold_carrier A')
      hf.isPuncturing⟩

end UniversalPairing

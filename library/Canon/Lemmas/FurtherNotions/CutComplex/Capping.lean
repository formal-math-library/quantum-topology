/-
Curves that cut a surface with boundary into planar pieces.
-/
import Canon.Lemmas.FurtherTheory.CutSystem.PlanarComplement
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.PlaneDisc
import Canon.Lemmas.FurtherNotions.CutComplex.Planar
import Canon.Lemmas.Surface.TorusDisjointCurves

/-!
# Curves that cut a surface with boundary into planar pieces

A disc sewn into each boundary circle makes a compact surface closed.  Curves in the interior cut
both surfaces into planar pieces or neither, and their complements are connected at the same time.
So what is known for closed surfaces holds for compact surfaces.

## Main results

* `FurtherNotions.CutComplex.exists_isEmbedding_standard`: the closed surface.
* `FurtherNotions.CutComplex.exists_isEmbedding_compl_iUnion`: as many curves as the genus that together
  do not separate leave a planar surface.
* `FurtherNotions.CutComplex.exists_isConnected_compl_of_planar`: curves with planar pieces contain as
  many curves as the genus that together do not separate.
-/

open Set Metric Topology Function Surface FurtherTheory

noncomputable section

namespace FurtherNotions.CutComplex

/-- A disc inside an open set continues to a plane inside it. -/
theorem exists_plane_eqOn_closedBall {T : Type*} [TopologicalSpace T]
    {D : EuclideanSpace ℝ (Fin 2) → T} (hD : IsOpenEmbedding D) {U : Set T} (hU : IsOpen U)
    (h : D '' closedBall 0 1 ⊆ U) :
    ∃ D' : EuclideanSpace ℝ (Fin 2) → T, IsOpenEmbedding D' ∧ range D' ⊆ U ∧
      EqOn D' D (closedBall 0 1) := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    1).exists_thickening_subset_open (hU.preimage hD.continuous) (image_subset_iff.1 h)
  rw [thickening_closedBall hδ zero_le_one] at hsub
  obtain ⟨σ, hσ, hσe, hσr⟩ :=
    FurtherTheorems.MaximalMarkings.exists_isOpenEmbedding_ball (lt_add_of_pos_left 1 hδ)
  let b := Complex.orthonormalBasisOneI.repr
  refine ⟨fun v => D (b (σ (b.symm v))), hD.comp (b.toHomeomorph.isOpenEmbedding.comp
    (hσ.comp b.symm.toHomeomorph.isOpenEmbedding)), ?_, fun v hv => ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact hsub (by simpa using hσr (mem_range_self (b.symm v)))
  · show D (b (σ (b.symm v))) = D v
    rw [hσe (by simpa using hv), id, b.apply_symm_apply]

/-- Pieces that are planar off a disc are planar. -/
theorem exists_isEmbedding_of_disc {T : Type*} [TopologicalSpace T] [T2Space T]
    (hT : ∀ t : T, IsPlanarAt t) {K : Set T} (hK : IsClosed K) {D : EuclideanSpace ℝ (Fin 2) → T}
    (hD : IsOpenEmbedding D) (hDK : Disjoint (D '' closedBall 0 1) K)
    (h : ∀ x ∈ (K ∪ D '' closedBall 0 1)ᶜ, ∃ f : connectedComponentIn (K ∪ D '' closedBall 0 1)ᶜ x →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f) {x : T} (hx : x ∈ Kᶜ) :
    ∃ f : connectedComponentIn Kᶜ x → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f := by
  obtain ⟨D', hD', hr, he⟩ := exists_plane_eqOn_closedBall hD hK.isOpen_compl
    (subset_compl_iff_disjoint_right.2 hDK)
  rw [← he.image_eq] at h
  obtain ⟨_⟩ := CurveSurgery.exists_chartedSpace hT
  have := ChartedSpace.locallyConnectedSpace ℂ T
  have hQo : IsOpen (connectedComponentIn Kᶜ x) := hK.isOpen_compl.connectedComponentIn
  by_cases hm : ∃ v, D' v ∈ connectedComponentIn Kᶜ x
  · obtain ⟨v, hv⟩ := hm
    have hDQ : range D' ⊆ connectedComponentIn Kᶜ x := connectedComponentIn_eq hv ▸
      (isPreconnected_range hD'.continuous).subset_connectedComponentIn (mem_range_self v) hr
    have : ConnectedSpace (connectedComponentIn Kᶜ x) :=
      isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx)
    let ι : EuclideanSpace ℝ (Fin 2) → connectedComponentIn Kᶜ x :=
      fun v => ⟨D' v, hDQ (mem_range_self v)⟩
    have hι : IsOpenEmbedding ι := .of_comp _ hQo.isOpenEmbedding_subtypeVal hD'
    have hιD : Subtype.val '' (ι '' closedBall 0 1)ᶜ ⊆ (K ∪ D' '' closedBall 0 1)ᶜ := by
      rintro _ ⟨y, hy, rfl⟩ (hyK | ⟨v, hv, hvy⟩)
      · exact connectedComponentIn_subset _ _ y.2 hyK
      · exact hy ⟨v, hv, Subtype.ext hvy⟩
    have h2 : ι (EuclideanSpace.single 0 2) ∈ (ι '' closedBall 0 1)ᶜ := by
      rintro ⟨v, hv, hv2⟩
      rw [hι.injective hv2] at hv
      norm_num at hv
    obtain ⟨f, hf⟩ := h _ (hιD (mem_image_of_mem _ h2))
    have hm : ∀ z : ↥(ι '' closedBall 0 1)ᶜ, ((z : connectedComponentIn Kᶜ x) : T) ∈
        connectedComponentIn (K ∪ D' '' closedBall 0 1)ᶜ (ι (EuclideanSpace.single 0 2)) := fun z =>
      ((CurveSurgery.isPreconnected_compl_closedDisc hι).image _
        continuous_subtype_val.continuousOn).subset_connectedComponentIn
          (mem_image_of_mem _ h2) hιD (mem_image_of_mem _ z.2)
    exact CurveSurgery.exists_isEmbedding_sphere_of_compl_closedDisc
      (fun y => (isPlanarAt_subtype_iff hQo).1 (hT y)) hι
      ⟨_, hf.comp ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict _ hm)⟩
  · have hsub : connectedComponentIn Kᶜ x ⊆ (K ∪ D' '' closedBall 0 1)ᶜ := by
      rintro y hy (hyK | ⟨v, -, rfl⟩)
      exacts [connectedComponentIn_subset _ _ hy hyK, hm ⟨v, hy⟩]
    have hxQ := mem_connectedComponentIn hx
    exact exists_isEmbedding_sphere_mono
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn hxQ hsub) (h x (hsub hxQ))

/-- Pieces that are planar off disjoint discs are planar. -/
theorem exists_isEmbedding_of_discs {T : Type*} [TopologicalSpace T] [T2Space T]
    (hT : ∀ t : T, IsPlanarAt t) {K : Set T} (hK : IsClosed K) {n : ℕ}
    {D : Fin n → EuclideanSpace ℝ (Fin 2) → T} (hD : ∀ i, IsOpenEmbedding (D i))
    (hd : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    (hDK : ∀ i, Disjoint (D i '' closedBall 0 1) K)
    (h : ∀ x ∈ (K ∪ ⋃ i, D i '' closedBall 0 1)ᶜ,
      ∃ f : connectedComponentIn (K ∪ ⋃ i, D i '' closedBall 0 1)ᶜ x →
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f) {x : T} (hx : x ∈ Kᶜ) :
    ∃ f : connectedComponentIn Kᶜ x → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f := by
  classical
  suffices key : ∀ A : Finset (Fin n), (∀ x ∈ (K ∪ ⋃ i ∈ A, D i '' closedBall 0 1)ᶜ,
      ∃ f : connectedComponentIn (K ∪ ⋃ i ∈ A, D i '' closedBall 0 1)ᶜ x →
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f) →
      ∃ f : connectedComponentIn Kᶜ x → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f from
    key Finset.univ (by rwa [show ⋃ i ∈ Finset.univ, D i '' closedBall 0 1 =
      ⋃ i, D i '' closedBall 0 1 by simp])
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro h
    rw [show (K ∪ ⋃ i ∈ (∅ : Finset (Fin n)), D i '' closedBall 0 1) = K by simp] at h
    exact h x hx
  | @insert a A ha ih =>
    intro h
    refine ih fun y hy => exists_isEmbedding_of_disc hT (hK.union (A.finite_toSet.isClosed_biUnion
      fun i _ => ((isCompact_closedBall 0 1).image (hD i).continuous).isClosed)) (hD a) ?_ ?_ hy
    · exact disjoint_union_right.2 ⟨hDK a, disjoint_iUnion₂_right.2 fun i hi =>
        hd fun e => ha (e ▸ hi)⟩
    · rwa [Finset.set_biUnion_insert, union_left_comm, union_comm] at h

variable {S : Type*} [TopologicalSpace S] {g n : ℕ}

/-- The complement of interior points is connected when it is connected in the closed surface. -/
theorem isConnected_compl_image_iff {j : S → standard g}
    {D : Fin n → EuclideanSpace ℝ (Fin 2) → standard g} (hj : IsEmbedding j)
    (hr : range j = (⋃ i, D i '' ball 0 1)ᶜ) (hD : ∀ i, IsOpenEmbedding (D i))
    (hd : Pairwise fun i k => Disjoint (D i '' closedBall 0 1) (D k '' closedBall 0 1)) {K : Set S}
    (hK : IsClosed (j '' K)) (hKD : ∀ i, Disjoint (D i '' closedBall 0 1) (j '' K)) :
    IsConnected (j '' K)ᶜ ↔ IsConnected Kᶜ := by
  have himg : j '' Kᶜ = (j '' K)ᶜ ∩ (⋃ i, D i '' ball 0 1)ᶜ := by
    rw [image_compl_eq_range_sdiff_image hj.injective, hr, sdiff_eq, inter_comm]
  constructor
  · intro h
    choose D' hD' hr' he using fun i => exists_plane_eqOn_closedBall (hD i) hK.isOpen_compl
      (subset_compl_iff_disjoint_right.2 (hKD i))
    have : ConnectedSpace ↥(j '' K)ᶜ := isConnected_iff_connectedSpace.1 h
    let δ : Fin n → EuclideanSpace ℝ (Fin 2) → ↥(j '' K)ᶜ := fun i v =>
      ⟨D' i v, hr' i (mem_range_self v)⟩
    have hδ := isConnected_compl_discs δ
      (fun i => .of_comp _ hK.isOpen_compl.isOpenEmbedding_subtypeVal (hD' i)) fun i k hik => by
        refine disjoint_left.2 ?_
        rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hvw⟩
        exact disjoint_left.1 (hd hik) ⟨v, hv, (he i hv).symm⟩
          ⟨w, hw, (he k hw).symm.trans (congrArg Subtype.val hvw)⟩
    have hval : Subtype.val '' (⋃ i, δ i '' ball 0 1)ᶜ = j '' Kᶜ := by
      rw [himg]
      ext y
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y.2, fun hy' => hy ?_⟩
        obtain ⟨i, v, hv, hvy⟩ := mem_iUnion.1 hy'
        exact mem_iUnion.2 ⟨i, v, hv, Subtype.ext ((he i (ball_subset_closedBall hv)).trans hvy)⟩
      · rintro ⟨hy, hy'⟩
        refine ⟨⟨y, hy⟩, fun h => hy' ?_, rfl⟩
        obtain ⟨i, v, hv, hvy⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨i, v, hv,
          (he i (ball_subset_closedBall hv)).symm.trans (congrArg Subtype.val hvy)⟩
    have h1 := hval ▸ hδ.image _ continuous_subtype_val.continuousOn
    exact ⟨image_nonempty.1 h1.nonempty, hj.isInducing.isPreconnected_image.1 h1.isPreconnected⟩
  · intro h
    have hc := (h.image j hj.continuous.continuousOn)
    obtain ⟨x, hx⟩ := hc.nonempty
    have hsub : j '' Kᶜ ⊆ (j '' K)ᶜ := himg ▸ inter_subset_left
    refine ⟨⟨x, hsub hx⟩, isPreconnected_of_forall x fun y hy => ?_⟩
    by_cases hyD : y ∈ ⋃ i, D i '' ball 0 1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hyD
      have hp : D i (EuclideanSpace.single 0 1) ∈ D i '' closedBall 0 1 := ⟨_, by simp, rfl⟩
      refine ⟨j '' Kᶜ ∪ D i '' closedBall 0 1, union_subset hsub
        (subset_compl_iff_disjoint_right.2 (hKD i)), .inl hx,
        .inr (image_mono ball_subset_closedBall hi), hc.isPreconnected.union _ ?_ hp
          ((convex_closedBall _ _).isPreconnected.image _ (hD i).continuous.continuousOn)⟩
      rw [himg]
      refine ⟨disjoint_left.1 (hKD i) hp, fun h => ?_⟩
      obtain ⟨k, v, hv, hvp⟩ := mem_iUnion.1 h
      obtain rfl : k = i := by_contra fun hk =>
        disjoint_left.1 (hd hk) ⟨v, ball_subset_closedBall hv, hvp⟩ hp
      rw [(hD k).injective hvp] at hv
      simp at hv
    · exact ⟨j '' Kᶜ, hsub, hx, himg ▸ ⟨hy, hyD⟩, hc.isPreconnected⟩

/-- **Closing a surface.**  A compact surface lies in a closed surface of the same genus.  A compact
set of interior points has connected complements in both surfaces or in neither, and if its
complement has planar pieces in the first surface, it has planar pieces in the second. -/
theorem exists_isEmbedding_standard (hS : IsOfType S g n 0) :
    ∃ j : S → standard g, IsEmbedding j ∧ ∀ K : Set S, IsCompact K → (∀ x ∈ K, IsPlanarAt x) →
      (IsConnected (j '' K)ᶜ ↔ IsConnected Kᶜ) ∧
      ((∀ x ∈ Kᶜ, ∃ f : connectedComponentIn Kᶜ x → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        IsEmbedding f) → ∀ y ∈ (j '' K)ᶜ, ∃ f : connectedComponentIn (j '' K)ᶜ y →
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f) := by
  obtain ⟨D, P, hD, hd, -, hP, ⟨e⟩⟩ := hS
  obtain rfl := Finset.card_eq_zero.1 hP
  have hM : ∀ y : standard g, IsPlanarAt y := StandardModel.exists_chart g
  have hj : IsEmbedding fun x => (e x : standard g) := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hr : (range fun x => (e x : standard g)) = (⋃ i, D i '' ball 0 1)ᶜ := by
    rw [← Function.comp_def, e.surjective.range_comp, Subtype.range_coe, Finset.coe_empty,
      union_empty]
  refine ⟨_, hj, fun K hK hKp => ?_⟩
  have hKc : IsClosed ((fun x => (e x : standard g)) '' K) := (hK.image hj.continuous).isClosed
  have hKD : ∀ i, Disjoint (D i '' closedBall 0 1) ((fun x => (e x : standard g)) '' K) :=
    fun i => disjoint_right.2 (by
      rintro _ ⟨x, hx, rfl⟩
      exact fun h => (isPlanarAt_compl_discs_iff D _ hM (fun i => (hD i).continuous)
        (Finset.finite_toSet _) (e x)).1 ((isPlanarAt_homeomorph_iff e).2 (hKp x hx))
          (.inl (mem_iUnion.2 ⟨i, h⟩)))
  refine ⟨isConnected_compl_image_iff hj hr hD hd hKc hKD, fun h y hy =>
    exists_isEmbedding_of_discs hM hKc hD hd hKD (fun y hy => ?_) hy⟩
  -- a piece off the discs is a piece of the first surface
  have hsub := connectedComponentIn_subset
    (((fun x => (e x : standard g)) '' K) ∪ ⋃ i, D i '' closedBall 0 1)ᶜ y
  have himg := image_preimage_eq_of_subset (hsub.trans (hr ▸ compl_subset_compl.2
    (subset_union_of_subset_right (iUnion_mono fun i => image_mono ball_subset_closedBall) _)))
  obtain ⟨x, hx, rfl⟩ := himg.symm ▸ mem_connectedComponentIn hy
  have hP := (hj.isInducing.isPreconnected_image.1 (himg.symm ▸
    isPreconnected_connectedComponentIn)).subset_connectedComponentIn hx fun z hz hzK =>
      hsub hz (.inl (mem_image_of_mem _ hzK))
  obtain ⟨f, hf⟩ := exists_isEmbedding_sphere_mono hP
    (h x (connectedComponentIn_subset _ _ (hP hx)))
  exact ⟨_, hf.comp ((Homeomorph.setCongr himg.symm).trans (hj.homeomorphImage _).symm).isEmbedding⟩

section Curves

variable (hS : IsOfType S g n 0) {ι : Type} [Fintype ι] {c : ι → Set S}
  (hc : ∀ i, IsSimpleClosedCurve (c i)) (hci : ∀ i, ∀ x ∈ c i, IsPlanarAt x)

include hS hc hci

/-- In a family of simple closed curves in the interior whose complement is connected no curve
bounds a disc. -/
theorem not_boundsDisk_of_isConnected_compl (hconn : IsConnected (⋃ i, c i)ᶜ) (i : ι) :
    ¬ BoundsDisk (c i) := by
  obtain ⟨j, hj, h⟩ := exists_isEmbedding_standard hS
  refine fun hi => not_boundsDisk_of_isConnected_compl_iUnion
    (isOfType_of_homeomorph_standard (.refl (standard g))).isPlanarAt_of_closed
    (fun i => (hc i).image hj) ?_ i (hi.image hj)
  rw [← image_iUnion]
  exact (h _ (isCompact_iUnion fun i => (hc i).isCompact) fun x hx =>
    (mem_iUnion.1 hx).elim fun i => hci i x).1.2 hconn

variable (hd : Pairwise (Disjoint on c))

include hd

/-- **Planar complements.**  If disjoint simple closed curves in the interior, as many as the genus,
have connected complement, it is planar. -/
theorem exists_isEmbedding_compl_iUnion (hg : Fintype.card ι = g)
    (hconn : IsConnected (⋃ i, c i)ᶜ) :
    ∃ f : ↥(⋃ i, c i)ᶜ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f := by
  obtain ⟨j, hj, h⟩ := exists_isEmbedding_standard hS
  let t := (Fintype.equivFinOfCardEq hg).symm
  have ht : ⋃ k, j '' c (t k) = j '' ⋃ i, c i := by
    rw [t.surjective.iUnion_comp fun i => j '' c i, image_iUnion]
  obtain ⟨f, hf⟩ := CurveSurgery.exists_isEmbedding_compl_iUnion
    (isOfType_of_homeomorph_standard (.refl _)) (fun k => (hc (t k)).image hj)
    (fun k l hkl => (disjoint_image_iff hj.injective).2 (hd (t.injective.ne hkl)))
    (ht ▸ (h _ (isCompact_iUnion fun i => (hc i).isCompact) fun x hx =>
      (mem_iUnion.1 hx).elim fun i => hci i x).1.2 hconn)
  exact ⟨_, hf.comp ((hj.comp IsEmbedding.subtypeVal).codRestrict _ fun x => by
    rw [ht]
    exact fun ⟨y, hy, hyx⟩ => x.2 (hj.injective hyx ▸ hy))⟩

/-- **Curves with planar pieces contain curves with connected complement.**  If disjoint simple
closed curves in the interior cut a compact surface into planar pieces, then some of them, as many
as the genus, have a connected complement. -/
theorem exists_isConnected_compl_of_planar (hpl : ∀ x ∈ (⋃ i, c i)ᶜ,
      ∃ f : connectedComponentIn (⋃ i, c i)ᶜ x → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        IsEmbedding f) :
    ∃ T : Finset ι, T.card = g ∧ IsConnected (⋃ i ∈ T, c i)ᶜ := by
  obtain ⟨j, hj, h⟩ := exists_isEmbedding_standard hS
  obtain ⟨T, hT, hconn⟩ := CurveSurgery.exists_isConnected_compl_of_planar
    (isOfType_of_homeomorph_standard (.refl _)) (fun i => (hc i).image hj)
    (fun i k hik => (disjoint_image_iff hj.injective).2 (hd hik))
    (image_iUnion (f := j) (s := c) ▸ (h _ (isCompact_iUnion fun i => (hc i).isCompact) fun x hx =>
      (mem_iUnion.1 hx).elim fun i => hci i x).2 hpl)
  rw [← image_iUnion₂] at hconn
  exact ⟨T, hT, (h _ (T.isCompact_biUnion fun i _ => (hc i).isCompact) fun x hx =>
    (mem_iUnion₂.1 hx).elim fun i h => hci i x h.2).1.1 hconn⟩

end Curves

end FurtherNotions.CutComplex

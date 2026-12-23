/-
The place of a flat cover in the universal cover of a larger surface.
-/
import Canon.Lemmas.Covering.PieceCover
import Canon.Lemmas.FurtherTheorems.FibredClass.Piece
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer

/-!
# The place of a pseudo-Anosov piece

Let the flat cover `X` be an open subset of a simply connected space `Y`.  If `X` is connected near
each point of its frontier and the translates of a compact set do not accumulate there, the points
near a frontier point lie in the star of one cusp.  So each point outside `X` lies beyond one cusp.

## Main results

* `FurtherTheorems.FibredClass.exists_isPiece`: the position of the flat cover.
* `FurtherTheorems.FibredClass.isQuotientCoveringMap_component`: the components over an open piece.
-/

open Complex Filter Topology Set Surface Surface.FlatCover FurtherTheorems.PseudoAnosov

namespace FurtherTheorems.FibredClass

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {Y : Type*} [TopologicalSpace Y] {Γ : Type*} [Group Γ] [MulAction Γ Y] {D : FlatCover G X}
  {i : X → Y} {j : G → Γ}

/-- Stars of different special points are disjoint. -/
theorem eq_of_mem_openStar {q q' : D.Special} {s s' : ℝ} (hs : s ≤ D.radius) (hs' : s' ≤ D.radius)
    {x : X} (h : x ∈ openStar D q s) (h' : x ∈ openStar D q' s') : q = q' := by
  obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 h
  obtain ⟨k', z', hz', e⟩ := mem_iUnion.1 h'
  exact (quarter_eq_quarter (quarterDisc_mono hs' hz') (quarterDisc_mono hs hz) e).1.symm

/-- A connected set in the union of the stars of the cusps lies in one of them. -/
theorem exists_subset_openStar [T2Space X] {C : Set X} (hC : IsPreconnected C) (hne : C.Nonempty)
    {s : ℝ} (hs : s ≤ D.radius) (h : ∀ x ∈ C, ∃ q, D.point q = none ∧ x ∈ openStar D q s) :
    ∃ q, D.point q = none ∧ C ⊆ openStar D q s := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨q, hq, hxq⟩ := h x₀ hx₀
  refine ⟨q, hq, hC.subset_left_of_subset_union (isOpen_puncturedStar D q hs)
    (v := ⋃ q' ∈ ({q}ᶜ : Set D.Special), openStar D q' s)
    (isOpen_biUnion fun q' _ => isOpen_puncturedStar D q' hs) (disjoint_left.2 fun x hx hx' => ?_)
    (fun x hx => ?_) ⟨x₀, hx₀, hxq⟩⟩
  · obtain ⟨q', hne, hx'⟩ := mem_iUnion₂.1 hx'
    exact hne (eq_of_mem_openStar hs hs hx' hx)
  · obtain ⟨q', -, hx'⟩ := h x hx
    by_cases hqq : q' = q
    · exact .inl (hqq ▸ hx')
    · exact .inr (mem_biUnion hqq hx')

/-- Near a point of the frontier the flat cover lies in the star of one cusp. -/
theorem exists_cusp_of_frontier [T2Space X] {y : Y}
    (hy : y ∈ frontier (range i))
    (hconn : ∀ N ∈ 𝓝 y, ∃ N' ∈ 𝓝 y, N' ⊆ N ∧ IsPreconnected (i ⁻¹' N'))
    (haway : ∀ K : Set X, IsCompact K → ∀ᶠ y' in 𝓝 y, ∀ g : G, ∀ x ∈ K, i (g • x) ≠ y') :
    ∃ q, D.point q = none ∧ ∀ s ∈ Ioo 0 D.radius, i '' openStar D q s ∪ (range i)ᶜ ∈ 𝓝 y := by
  have hcl : ∀ N ∈ 𝓝 y, (i ⁻¹' N).Nonempty := fun N hN => by
    obtain ⟨_, h, x, rfl⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hy) N hN
    exact ⟨x, h⟩
  have key : ∀ s ∈ Ioc 0 D.radius, ∃ q, D.point q = none ∧ ∃ N ∈ 𝓝 y, i ⁻¹' N ⊆ openStar D q s :=
    fun s hs => by
      obtain ⟨K, hK, h⟩ := D.exists_compact s hs.1
      obtain ⟨N, hN, hNK, hNc⟩ := hconn _ (haway K hK)
      obtain ⟨q, hq, hsub⟩ := exists_subset_openStar (D := D) hNc (hcl N hN) hs.2 fun x hx => by
        rcases h x with ⟨g, hg⟩ | ⟨q, k, z, hq, hz, rfl⟩
        · exact absurd (by rw [inv_smul_smul]) (hNK hx g⁻¹ _ hg)
        · exact ⟨q, hq, mem_iUnion.2 ⟨k, mem_image_of_mem _ hz⟩⟩
      exact ⟨q, hq, N, hN, hsub⟩
  obtain ⟨q, hq, N, hN, hsub⟩ := key D.radius ⟨D.radius_pos, le_rfl⟩
  refine ⟨q, hq, fun s hs => ?_⟩
  obtain ⟨q', -, N', hN', hsub'⟩ := key s ⟨hs.1, hs.2.le⟩
  obtain ⟨x, hx, hx'⟩ := hcl _ (inter_mem hN hN')
  obtain rfl := eq_of_mem_openStar le_rfl hs.2.le (hsub hx) (hsub' hx')
  refine mem_of_superset hN' fun y' hy' => ?_
  by_cases hyi : y' ∈ range i
  · obtain ⟨x', rfl⟩ := hyi
    exact .inl (mem_image_of_mem i (hsub' hy'))
  · exact .inr hyi

/-- **The place of a pseudo-Anosov piece.**  A flat cover in a simply connected space is a piece of
it when near each frontier point it is connected and free of translates of compact sets, the rays at
the cusps do not spiral, and only finitely many translates meet a compact set. -/
theorem exists_isPiece [T2Space X] [ConnectedSpace X] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] [NormalSpace Y] [Nonempty D.Special] (hi : IsOpenEmbedding i)
    (hj : ∀ g x, i (g • x) = j g • i x)
    (hconn : ∀ y ∈ frontier (range i), ∀ N ∈ 𝓝 y, ∃ N' ∈ 𝓝 y, N' ⊆ N ∧ IsPreconnected (i ⁻¹' N'))
    (haway : ∀ y ∈ frontier (range i), ∀ K : Set X, IsCompact K →
      ∀ᶠ y' in 𝓝 y, ∀ g : G, ∀ x ∈ K, i (g • x) ≠ y')
    (hray : ∀ q, D.point q = none → ∀ k, ∃ K, IsCompact K ∧
      i '' (D.quarter q k '' quarterDisc (D.radius / 2)) ⊆ K)
    (hfin : ∀ K : Set Y, IsCompact K → ∃ T : Set Γ, T.Finite ∧
      ∀ γ : Γ, (∃ y ∈ K, γ • y ∈ range i) → ∃ g : G, ∃ t ∈ T, γ = j g * t) :
    ∃ b, IsPiece D i j b := by
  classical
  have hopen := hi.isOpen_range
  choose! q hq hqs using fun y (hy : y ∈ frontier (range i)) =>
    exists_cusp_of_frontier (D := D) hy (hconn y hy) (haway y hy)
  have hhalf : D.radius / 2 ∈ Ioo 0 D.radius := ⟨half_pos D.radius_pos, half_lt_self D.radius_pos⟩
  have hmem : ∀ {x q s}, i x ∈ i '' openStar D q s ∪ (range i)ᶜ → x ∈ openStar D q s :=
    fun {x q s} h => by
      obtain ⟨x', hx', e⟩ := h.resolve_right fun h => h (mem_range_self x)
      exact hi.injective e ▸ hx'
  -- the cusp is locally constant on the frontier
  have hloc : ∀ y ∈ frontier (range i), ∀ᶠ y' in 𝓝 y, y' ∈ frontier (range i) → q y' = q y :=
    fun y hy => by
      filter_upwards [eventually_mem_nhds_iff.2 (hqs y hy _ hhalf)] with y' h hy'
      obtain ⟨_, ⟨h1, h2⟩, x, rfl⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hy') _
        (inter_mem h (hqs y' hy' _ hhalf))
      exact eq_of_mem_openStar hhalf.2.le hhalf.2.le (hmem h2) (hmem h1)
  obtain ⟨b, hbq, hbf, hb⟩ :=
    exists_locallyConstant_beyond hopen (isConnected_range hi.continuous) hloc
  refine ⟨b, hi, hj, fun y hy => ?_, fun y hy s hs => ?_, hray, hfin⟩
  · obtain ⟨y', hy', e⟩ := hbf y hy
    exact e ▸ hq y' hy'
  · have h : i '' openStar D (b y) s ∪ (range i)ᶜ ∈ 𝓝 y := by
      by_cases hcl : y ∈ closure (range i)
      · have hfr : y ∈ frontier (range i) := hopen.frontier_eq ▸ ⟨hcl, hy⟩
        exact hbq hfr ▸ hqs y hfr s hs
      · exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hcl)
          ((compl_subset_compl.2 subset_closure).trans subset_union_right)
    filter_upwards [h, hb y hy] with y' h1 h2
    exact h1.imp_right fun h => ⟨h, h2 h⟩

section Component

variable {S : Type*} [TopologicalSpace S] {p : Y → S} {O : Set S}

/-- An open set which is connected near each point has a preimage with the same property. -/
theorem exists_nhds_isPreconnected_preimage (hp : IsCoveringMap p)
    (hloc : ∀ s, ∀ N ∈ 𝓝 s, ∃ N' ∈ 𝓝 s, N' ⊆ N ∧ IsPreconnected (N' ∩ O)) {y : Y} {N : Set Y}
    (hN : N ∈ 𝓝 y) : ∃ N' ∈ 𝓝 y, N' ⊆ N ∧ IsPreconnected (N' ∩ p ⁻¹' O) := by
  obtain ⟨φ, hyφ, rfl⟩ := hp.isLocalHomeomorph y
  have hy := φ.map_source hyφ
  have h1 : φ.symm ⁻¹' N ∈ 𝓝 (φ y) := (φ.continuousAt_symm hy).preimage_mem_nhds
    (by rwa [φ.left_inv hyφ])
  obtain ⟨V, hV, hVN, hVO⟩ := hloc _ _ (inter_mem (φ.open_target.mem_nhds hy) h1)
  refine ⟨φ.source ∩ φ ⁻¹' V, inter_mem (φ.open_source.mem_nhds hyφ)
    ((φ.continuousAt hyφ).preimage_mem_nhds hV), fun z hz => ?_, ?_⟩
  · have := (hVN hz.2).2
    rwa [mem_preimage, φ.left_inv hz.1] at this
  · have : φ.source ∩ φ ⁻¹' V ∩ φ ⁻¹' O = φ.symm '' (V ∩ O) := by
      ext z
      refine ⟨fun hz => ⟨φ z, ⟨hz.1.2, hz.2⟩, φ.left_inv hz.1.1⟩, ?_⟩
      rintro ⟨s, hs, rfl⟩
      have hst := (hVN hs.1).1
      refine ⟨⟨φ.map_target hst, ?_⟩, ?_⟩ <;> rw [mem_preimage, φ.right_inv hst]
      exacts [hs.1, hs.2]
    rw [this]
    exact hVO.image _ (φ.continuousOn_symm.mono fun s hs => (hVN hs.1).1)

open scoped Pointwise in
/-- A deck transformation which carries one point of a component of a preimage into the component
keeps it. -/
theorem mem_stabilizer_of_smul_mem (hp : IsQuotientCoveringMap p Γ) {y₀ y : Y} {γ : Γ}
    (hy : y ∈ connectedComponentIn (p ⁻¹' O) y₀) (h : γ • y ∈ connectedComponentIn (p ⁻¹' O) y₀) :
    γ ∈ MulAction.stabilizer Γ (connectedComponentIn (p ⁻¹' O) y₀) := by
  have := hp.toContinuousConstSMul
  have hO : γ • (p ⁻¹' O) = p ⁻¹' O := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem, mem_preimage, hp.map_smul, mem_preimage]
  have h1 := (Homeomorph.smul γ : Y ≃ₜ Y).image_connectedComponentIn
    (connectedComponentIn_subset _ _ hy)
  rw [MulAction.mem_stabilizer_iff, connectedComponentIn_eq hy]
  refine h1.trans ?_
  change connectedComponentIn (γ • (p ⁻¹' O)) (γ • y) = _
  rw [hO, ← connectedComponentIn_eq h, connectedComponentIn_eq hy]

open scoped Pointwise in
/-- **The components of the preimage of a connected open piece** cover the piece.  The deck
transformations which keep the component are the deck group. -/
theorem isQuotientCoveringMap_component {S' : Type*} [TopologicalSpace S'] {k : S' → S} {y₀ : Y}
    [LocallyConnectedSpace Y] [PreconnectedSpace S'] (hp : IsQuotientCoveringMap p Γ)
    (hk : IsOpenEmbedding k) (hy₀ : p y₀ ∈ range k)
    {π : connectedComponentIn (p ⁻¹' range k) y₀ → S'} (hπ : ∀ w, k (π w) = p w) :
    IsQuotientCoveringMap π
      (MulAction.stabilizer Γ (connectedComponentIn (p ⁻¹' range k) y₀)) := by
  have := hp.toContinuousConstSMul
  have hpO : IsOpen (p ⁻¹' range k) := hk.isOpen_range.preimage hp.continuous
  have hopen : ∀ U : Set Y, IsOpen U → IsOpen (k ⁻¹' (p '' U)) := fun U hU =>
    (hp.isCoveringMap.isOpenMap _ hU).preimage hk.continuous
  have hc : Continuous π := hk.isInducing.continuous_iff.2
    ((hp.continuous.comp continuous_subtype_val).congr fun w => (hπ w).symm)
  have ho : IsOpenMap π := fun U hU => by
    convert hopen _ (hpO.connectedComponentIn.isOpenMap_subtype_val _ hU) using 1
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, mem_image_of_mem _ hw, (hπ w).symm⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
      exact ⟨w, hw, hk.injective ((hπ w).trans h)⟩
  have hsurj : Function.Surjective π := by
    refine range_eq_univ.1 (IsClopen.eq_univ ⟨⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩,
      ho.isOpen_range⟩ ⟨_, mem_range_self ⟨y₀, mem_connectedComponentIn hy₀⟩⟩)
    obtain ⟨y, hy⟩ := hp.surjective (k x)
    have hyO : y ∈ p ⁻¹' range k := ⟨x, hy.symm⟩
    refine mem_of_superset ((hopen _ (hpO.connectedComponentIn (x := y))).mem_nhds
      ⟨y, mem_connectedComponentIn hyO, hy⟩) ?_
    rintro _ ⟨z, hz, hzx⟩ ⟨w, rfl⟩
    obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.1 ((hπ w).symm.trans hzx.symm)
    have h1 := (isPreconnected_connectedComponentIn (x := y) (F := p ⁻¹' range k)).image (γ • ·)
      (continuous_const_smul γ).continuousOn
    have h2 : γ • y ∈ connectedComponentIn (p ⁻¹' range k) y₀ := by
      rw [connectedComponentIn_eq w.2]
      refine h1.subset_connectedComponentIn ⟨z, hz, hγ⟩ ?_ ⟨y, mem_connectedComponentIn hyO, rfl⟩
      rintro _ ⟨v, hv, rfl⟩
      rw [mem_preimage, hp.map_smul]
      exact connectedComponentIn_subset (p ⁻¹' range k) _ hv
    exact hx ⟨⟨γ • y, h2⟩, hk.injective ((hπ _).trans ((hp.map_smul γ).trans hy))⟩
  refine ⟨ho.isQuotientMap hc hsurj, ⟨fun g => ?_⟩, fun {w w'} => ?_, fun w => ?_⟩
  · exact ((continuous_const_smul (g : Γ)).comp continuous_subtype_val).subtype_mk _
  · rw [← hk.injective.eq_iff, hπ, hπ, hp.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨γ, hγ⟩
      have h : γ • (w' : Y) = w := hγ
      exact ⟨⟨γ, mem_stabilizer_of_smul_mem hp w'.2 (h ▸ w.2)⟩, Subtype.ext hγ⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, congrArg Subtype.val hg⟩
  · obtain ⟨U, hU, h⟩ := hp.disjoint w
    refine ⟨Subtype.val ⁻¹' U, continuousAt_subtype_val.preimage_mem_nhds hU, fun g => ?_⟩
    rintro ⟨_, ⟨v, hv, rfl⟩, hv'⟩
    exact Subtype.ext (h g ⟨_, ⟨v, hv, rfl⟩, hv'⟩)

open scoped Pointwise in
/-- **The place of a component of the preimage of an open piece.**  Let `p : Y → S` be the universal
covering and `O` an open set of `S` which is connected near each point of `S`.  A flat cover on a
component of the preimage of `O`, whose rays at the cusps do not spiral, is a piece of `Y`. -/
theorem exists_isPiece_component [T2Space S] [T2Space Y] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] [NormalSpace Y] (hp : IsQuotientCoveringMap p Γ) (hO : IsOpen O)
    (hloc : ∀ s, ∀ N ∈ 𝓝 s, ∃ N' ∈ 𝓝 s, N' ⊆ N ∧ IsPreconnected (N' ∩ O)) {y₀ : Y}
    (hy₀ : p y₀ ∈ O) {D : FlatCover (MulAction.stabilizer Γ (connectedComponentIn (p ⁻¹' O) y₀))
      (connectedComponentIn (p ⁻¹' O) y₀)} [Nonempty D.Special]
    (hray : ∀ q, D.point q = none → ∀ k, ∃ K : Set Y, IsCompact K ∧
      Subtype.val '' (D.quarter q k '' quarterDisc (D.radius / 2)) ⊆ K) :
    ∃ b, IsPiece D (Subtype.val : _ → Y) (Subtype.val : _ → Γ) b := by
  classical
  have := hp.toContinuousConstSMul
  have hpO : IsOpen (p ⁻¹' O) := hO.preimage hp.continuous
  have hconn : ConnectedSpace (connectedComponentIn (p ⁻¹' O) y₀) :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hy₀)
  have hWo := hpO.connectedComponentIn (x := y₀)
  have hWO := connectedComponentIn_subset (p ⁻¹' O) y₀
  have hloc' := fun y N =>
    exists_nhds_isPreconnected_preimage (y := y) (N := N) hp.isCoveringMap hloc
  -- connected sets over `O` which meet the component lie in it
  have hsub : ∀ {C : Set Y} {y}, IsPreconnected C → C ⊆ p ⁻¹' O → y ∈ C →
      y ∈ connectedComponentIn (p ⁻¹' O) y₀ → C ⊆ connectedComponentIn (p ⁻¹' O) y₀ :=
    fun {C y} hC hCO hy hyW => by
      rw [connectedComponentIn_eq hyW]
      exact hC.subset_connectedComponentIn hy hCO
  refine exists_isPiece (i := Subtype.val) (j := Subtype.val) hWo.isOpenEmbedding_subtypeVal
    (fun _ _ => rfl) (fun y hy N hN => ?_) (fun y hy K hK => ?_) hray fun K hK => ?_
  all_goals try rw [Subtype.range_coe, hWo.frontier_eq] at hy
  · obtain ⟨N', hN', hsubN, hN'c⟩ := hloc' y N hN
    refine ⟨N', hN', hsubN, ?_⟩
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
    obtain ⟨z, hzN, hz⟩ := mem_closure_iff_nhds.1 hy.1 N' hN'
    have h := hsub hN'c inter_subset_right ⟨hzN, hWO hz⟩ hz
    exact (Subset.antisymm (fun w hw => ⟨hw.2, hWO hw.1⟩) fun w hw => ⟨h hw, hw.1⟩ :
      connectedComponentIn (p ⁻¹' O) y₀ ∩ N' = N' ∩ p ⁻¹' O) ▸ hN'c
  · have hcl : IsClosed (p ⁻¹' (p '' (Subtype.val '' K))) :=
      ((hK.image continuous_subtype_val).image hp.continuous).isClosed.preimage hp.continuous
    refine mem_of_superset (hcl.isOpen_compl.mem_nhds ?_) fun y' hy' g x hx e => hy' ?_
    · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
      exact hy.2 (closure_connectedComponentIn_inter_subset
        ⟨hy.1, (e ▸ hWO x.2 : p y ∈ O)⟩)
    · exact ⟨x, mem_image_of_mem _ hx, by rw [← e]; exact (hp.map_smul (g : Γ)).symm⟩
  · choose N hN _ hNc using fun y => hloc' y univ univ_mem
    obtain ⟨F, -, hF⟩ := hK.elim_nhds_subcover N fun y _ => hN y
    have hsmul : ∀ (γ : Γ) y z, z ∈ N y ∩ p ⁻¹' O → γ • z ∈ connectedComponentIn (p ⁻¹' O) y₀ →
        ∀ w ∈ N y ∩ p ⁻¹' O, γ • w ∈ connectedComponentIn (p ⁻¹' O) y₀ := fun γ y z hz h w hw =>
      hsub ((hNc y).image (γ • ·) (continuous_const_smul γ).continuousOn)
        (by rintro _ ⟨v, hv, rfl⟩; rw [mem_preimage, hp.map_smul]; exact hv.2)
        (mem_image_of_mem _ hz) h (mem_image_of_mem _ hw)
    let t : Y → Γ := fun y => if h : ∃ γ : Γ, ∃ z ∈ N y ∩ p ⁻¹' O,
      γ • z ∈ connectedComponentIn (p ⁻¹' O) y₀ then h.choose else 1
    refine ⟨t '' F, F.finite_toSet.image t, fun γ ⟨y, hy, hγ⟩ => ?_⟩
    rw [Subtype.range_coe] at hγ
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hF hy)
    have hyO : y ∈ N x ∩ p ⁻¹' O := ⟨hyx, by
      rw [mem_preimage, ← hp.map_smul γ]
      exact hWO hγ⟩
    have h : ∃ γ : Γ, ∃ z ∈ N x ∩ p ⁻¹' O, γ • z ∈ connectedComponentIn (p ⁻¹' O) y₀ :=
      ⟨γ, y, hyO, hγ⟩
    have ht : t x • y ∈ connectedComponentIn (p ⁻¹' O) y₀ := by
      obtain ⟨z, hz, hzW⟩ := h.choose_spec
      simp only [t, dif_pos h]
      exact hsmul _ x z hz hzW y hyO
    exact ⟨⟨γ * (t x)⁻¹, mem_stabilizer_of_smul_mem hp ht (by
      rwa [mul_smul, inv_smul_smul])⟩, t x, mem_image_of_mem t hx, by simp⟩

end Component

end FurtherTheorems.FibredClass

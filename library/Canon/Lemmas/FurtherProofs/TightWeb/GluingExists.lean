/-
The spheres round two vertices of a web can be glued.
-/
import Canon.Lemmas.Manifold.ClosedRelationQuotient
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.FurtherNotions.KirbyFullness.BallComplement
import Canon.Lemmas.FurtherProofs.TightWeb.Arcs
import Canon.Lemmas.FurtherProofs.TightWeb.Turn

/-!
# Existence of the gluing

The outside of two balls round the vertices is glued to itself along the shells round them.

## Main results

* `FurtherProofs.TightWeb.exists_isGluing`
-/

noncomputable section

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff

universe u

namespace FurtherProofs.TightWeb

variable {N : Type u} {b : Bool → Space → N} {A : Space ≃ₗᵢ[ℝ] Space}

/-- Two points of the shells that the gluing identifies. -/
def Matched (b : Bool → Space → N) (A : Space ≃ₗᵢ[ℝ] Space) (x y : N) : Prop :=
  ∃ z, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 ∧
    (x = b false z ∧ y = b true (turn A z) ∨ y = b false z ∧ x = b true (turn A z))

theorem norm_turn_mem {z : Space} (hz : ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2) :
    ‖turn A z‖ ∈ Ioo (1 / 2 : ℝ) 2 := by
  have h0 : 0 < ‖z‖ := one_half_pos.trans hz.1
  rw [norm_turn, mem_Ioo, one_div, inv_lt_inv₀ two_pos h0, inv_lt_comm₀ h0 two_pos]
  exact ⟨hz.2, by simpa using hz.1⟩

theorem ne_zero_of_norm_mem {z : Space} (hz : ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2) : z ≠ 0 :=
  norm_pos_iff.1 (one_half_pos.trans hz.1)

theorem lt_norm_of_mem_outside {s : Bool} {z : Space} (h : b s z ∈ outside b) : 1 / 2 < ‖z‖ :=
  not_le.1 fun hz ↦ h (mem_iUnion.2 ⟨s, z, mem_closedBall_zero_iff.2 hz, rfl⟩)

theorem Matched.symm {x y : N} (h : Matched b A x y) : Matched b A y x :=
  h.imp fun _ hz ↦ ⟨hz.1, hz.2.symm⟩

theorem matched_iff {x y : N} : Matched b A x y ↔
    ∃ s z, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 ∧ x = b s z ∧ y = b (!s) (turn (cond s A.symm A) z) := by
  constructor
  · rintro ⟨z, hz, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨false, z, hz, rfl, rfl⟩
    · exact ⟨true, turn A z, norm_turn_mem hz, rfl,
        congrArg (b false) (turn_symm_turn A (ne_zero_of_norm_mem hz)).symm⟩
  · rintro ⟨_ | _, z, hz, rfl, rfl⟩
    · exact ⟨z, hz, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨turn A.symm z, norm_turn_mem hz, .inr ⟨rfl,
        congrArg (b true) (turn_turn_symm A (ne_zero_of_norm_mem hz)).symm⟩⟩

theorem Matched.ne (hd : Disjoint (range (b false)) (range (b true))) {x y : N}
    (h : Matched b A x y) : x ≠ y := by
  obtain ⟨z, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact hd.ne_of_mem (mem_range_self _) (mem_range_self _)
  · exact (hd.ne_of_mem (mem_range_self _) (mem_range_self _)).symm

/-- A point is matched with one point only. -/
theorem Matched.eq_of_matched (hinj : ∀ s, Function.Injective (b s))
    (hd : Disjoint (range (b false)) (range (b true))) {x y z : N} (h : Matched b A x y)
    (h' : Matched b A y z) : x = z := by
  obtain ⟨s, u, -, rfl, rfl⟩ := matched_iff.1 h.symm
  obtain ⟨s', u', -, e, rfl⟩ := matched_iff.1 h'
  obtain rfl := eq_of_chart_eq hd e
  rw [hinj s e]

variable [TopologicalSpace N] [ChartedSpace Space N] {K V : Set N}

theorem isClosed_matched [T2Space N] (hb : ∀ s, IsConeChart K V (b s)) :
    IsClosed {p : outside b × outside b | Matched b A p.1 p.2} := by
  let S : Set Space := closedBall 0 2 \ ball 0 (1 / 2)
  have hS0 : S ⊆ {0}ᶜ := fun z hz h ↦ hz.2 (h ▸ mem_ball_self one_half_pos)
  have hc : ∀ s, ContinuousOn (fun z ↦ (b s z, b (!s) (turn (cond s A.symm A) z))) S := fun s ↦
    (hb s).isOpenEmbedding.continuous.continuousOn.prodMk
      ((hb _).isOpenEmbedding.continuous.comp_continuousOn ((continuousOn_turn _).mono hS0))
  have hcl := (isCompact_iUnion fun s ↦ ((isCompact_closedBall (0 : Space) 2).diff
    isOpen_ball).image_of_continuousOn (hc s)).isClosed
  convert hcl.preimage (continuous_subtype_val.prodMap continuous_subtype_val) using 1
  ext ⟨x, y⟩
  simp only [mem_ofPred_eq, mem_preimage, mem_iUnion, Prod.map_apply]
  rw [matched_iff]
  constructor
  · rintro ⟨s, z, hz, hx, hy⟩
    exact ⟨s, z, ⟨mem_closedBall_zero_iff.2 hz.2.le, fun h ↦ hz.1.not_gt (mem_ball_zero_iff.1 h)⟩,
      Prod.ext hx.symm hy.symm⟩
  · rintro ⟨s, z, hz, h⟩
    obtain ⟨hx, hy⟩ := Prod.mk.inj h
    have h2 := lt_norm_of_mem_outside (hy ▸ y.2)
    have h0 : 0 < ‖z‖ := norm_pos_iff.2 (hS0 hz)
    rw [norm_turn, one_div, inv_lt_inv₀ two_pos h0] at h2
    exact ⟨s, z, ⟨lt_norm_of_mem_outside (hx ▸ x.2), h2⟩, hx.symm, hy.symm⟩

/-- Matched points are identified by local diffeomorphisms. -/
theorem Matched.exists_map [IsManifold (𝓡 3) ∞ N] (hb : ∀ s, IsConeChart K V (b s))
    (o : Manifold.Orientation (𝓡 3) N)
    (ho : ∀ s, ∀ x ≠ 0, (Manifold.Orientation.euclidean 3).PreservesAt o (b s) x)
    (hA : LinearMap.det (A.toLinearEquiv : Space →ₗ[ℝ] Space) < 0) {x y : N} (h : Matched b A x y) :
    ∃ f : N → N, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x ∧ f x = y ∧ (∀ᶠ w in 𝓝 x, Matched b A w (f w)) ∧
      o.PreservesAt o f x := by
  obtain ⟨s, z, hz, rfl, rfl⟩ := matched_iff.1 h
  have h0 := ne_zero_of_norm_mem hz
  set B := cond s A.symm A
  have hB : LinearMap.det (B.toLinearEquiv : Space →ₗ[ℝ] Space) < 0 := by
    cases s
    · exact hA
    · exact (LinearEquiv.det_coe_symm A.toLinearEquiv).trans_lt (inv_lt_zero.2 hA)
  have h1 := (hb s).isLocalDiffeomorphOn ⟨z, h0⟩
  have h2 := (hb !s).isLocalDiffeomorphOn ⟨turn B z, ne_zero_of_norm_mem (norm_turn_mem hz)⟩
  have e : Function.extend (b s) (b (!s) ∘ turn B) id ∘ b s = b (!s) ∘ turn B :=
    Function.extend_comp (hb s).isOpenEmbedding.injective _ _
  have hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (Function.extend (b s) (b (!s) ∘ turn B) id) (b s z) := by
    rw [← h1.contMDiffAt_comp_iff, e]
    exact h2.contMDiffAt.comp z (contDiffAt_turn B h0).contMDiffAt
  refine ⟨_, hf, congrFun e z, ?_, ?_⟩
  · rw [← (hb s).isOpenEmbedding.map_nhds_eq, Filter.eventually_map]
    filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hz)]
      with w hw
    exact matched_iff.2 ⟨s, w, hw, rfl, congrFun e w⟩
  · refine (ho s z h0).of_comp_right ?_ (hf.mdifferentiableAt (by simp))
      (h1.mdifferentiableAt (by simp))
    rw [e]
    exact (ho _ _ (ne_zero_of_norm_mem (norm_turn_mem hz))).comp (preservesAt_turn hB h0)
      (h2.mdifferentiableAt (by simp)) ((contDiffAt_turn B h0).contMDiffAt.mdifferentiableAt
      (by simp))

omit [ChartedSpace Space N] in
theorem isConnected_outside [T2Space N] [ConnectedSpace N] (hb : ∀ s, IsOpenEmbedding (b s))
    (hd : Disjoint (range (b false)) (range (b true))) : IsConnected (outside b) := by
  have hE : 1 < Module.rank ℝ Space := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hB : IsConnected (closedBall (0 : Space) (1 / 2))ᶜ := by
    convert (FurtherNotions.isConnected_compl_closedBall hE).image (fun x ↦ (1 / 2 : ℝ) • x)
      (continuous_const_smul _).continuousOn using 1
    ext x
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_image]
    refine ⟨fun h ↦ ⟨(2 : ℝ) • x, ?_, by simp [smul_smul]⟩, ?_⟩
    · rw [norm_smul, Real.norm_two]
      linarith
    · rintro ⟨y, hy, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
  have hs : ∀ s, range (b s) \ b s '' closedBall 0 (1 / 2) = b s '' (closedBall 0 (1 / 2))ᶜ :=
    fun s ↦ by rw [← image_univ, ← image_sdiff (hb s).injective, ← compl_eq_univ_sdiff]
  have hc : ∀ s, IsConnected (range (b s) \ b s '' closedBall 0 (1 / 2)) := fun s ↦ by
    rw [hs]
    exact hB.image _ (hb s).continuous.continuousOn
  have hdp : Pairwise (Function.onFun Disjoint fun s ↦ range (b s)) := by
    rintro (_ | _) (_ | _) h
    · exact absurd rfl h
    · exact hd
    · exact hd.symm
    · exact absurd rfl h
  have hcl : IsClosed (⋃ s, b s '' closedBall (0 : Space) (1 / 2)) := isClosed_iUnion_of_finite
    fun s ↦ ((isCompact_closedBall _ _).image (hb s).continuous).isClosed
  rw [outside, compl_eq_univ_sdiff]
  refine ⟨?_, FurtherNotions.isPreconnected_sdiff_iUnion isPreconnected_univ
    (fun s ↦ (hb s).isOpen_range) (fun _ ↦ subset_univ _) hdp (fun _ ↦ image_subset_range _ _)
    (isOpen_univ.sdiff hcl) hc⟩
  obtain ⟨x, hx, hx'⟩ := (hc false).nonempty
  refine ⟨x, trivial, fun h ↦ ?_⟩
  obtain ⟨s, y, hy, rfl⟩ := mem_iUnion.1 h
  cases s
  · exact hx' ⟨y, hy, rfl⟩
  · exact disjoint_left.1 hd hx ⟨y, rfl⟩

/-- The spheres round two vertices of a web in a closed oriented 3-manifold can be glued by any
isometry of the tripod that reverses the orientation of space. -/
theorem exists_isGluing {N : Type u} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N] {K V : Set N}
    {b : Bool → Space → N} (hb : ∀ s, IsConeChart K V (b s))
    (hd : Disjoint (range (b false)) (range (b true))) (o : Manifold.Orientation (𝓡 3) N)
    (ho : ∀ s, ∀ x ≠ 0, (Manifold.Orientation.euclidean 3).PreservesAt o (b s) x)
    {A : Space ≃ₗᵢ[ℝ] Space} (hA : A '' tripod = tripod)
    (hdet : LinearMap.det (A.toLinearEquiv : Space →ₗ[ℝ] Space) = -1) :
    ∃ (N' : Type u) (_ : TopologicalSpace N') (_ : ChartedSpace Space N')
      (_ : IsManifold (𝓡 3) ∞ N') (K' V' : Set N') (q : N → N')
      (o' : Manifold.Orientation (𝓡 3) N'),
      T2Space N' ∧ CompactSpace N' ∧ ConnectedSpace N' ∧ IsGluing K V K' V' b A q ∧
        ∀ x ∈ outside b, o.PreservesAt o' q x := by
  classical
  have hinj : ∀ s, Function.Injective (b s) := fun s ↦ (hb s).isOpenEmbedding.injective
  have hcon := isConnected_outside (fun s ↦ (hb s).isOpenEmbedding) hd
  let O : Opens N := ⟨outside b, (isClosed_iUnion_of_finite fun s ↦
    ((isCompact_closedBall _ _).image (hb s).isOpenEmbedding.continuous).isClosed).isOpen_compl⟩
  let r : Setoid O := ⟨fun x y ↦ x = y ∨ Matched b A x y, fun _ ↦ .inl rfl,
    fun h ↦ h.imp Eq.symm Matched.symm, by
      rintro x y z (rfl | h) h'
      · exact h'
      · rcases h' with rfl | h'
        · exact .inr h
        · exact .inl (Subtype.ext (h.eq_of_matched hinj hd h'))⟩
  have hval : ∀ x : O, MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : O → N) x := fun x ↦
    contMDiff_subtype_val.mdifferentiableAt one_ne_zero
  -- related points are identified by local diffeomorphisms
  have hr : ∀ x y : O, r x y → ∃ φ : O → O, ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ x ∧ φ x = y ∧
      (∀ᶠ w in 𝓝 x, r (φ w) w) ∧ (o.restrictOpens O).PreservesAt (o.restrictOpens O) φ x := by
    intro x y h
    obtain ⟨f, hf, hfx, hfr, hfo⟩ : ∃ f : N → N, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x ∧ f x = y ∧
        (∀ᶠ w in 𝓝 (x : N), w = f w ∨ Matched b A w (f w)) ∧ o.PreservesAt o f x := by
      rcases h with rfl | h
      · exact ⟨id, contMDiffAt_id, rfl, .of_forall fun _ ↦ .inl rfl, o.preservesAt_id _⟩
      · obtain ⟨f, h1, h2, h3, h4⟩ := h.exists_map hb o ho (hdet.trans_lt (by norm_num))
        exact ⟨f, h1, h2, h3.mono fun _ ↦ .inr, h4⟩
    have hfO : ∀ᶠ w : O in 𝓝 x, f w ∈ O := (hf.continuousAt.comp
      continuous_subtype_val.continuousAt).preimage_mem_nhds
      (O.isOpen.mem_nhds (show f x ∈ O from hfx ▸ y.2))
    let φ : O → O := fun w ↦ if h : f w ∈ O then ⟨f w, h⟩ else x
    have hφ : ∀ᶠ w in 𝓝 x, (φ w : N) = f w := hfO.mono fun w hw ↦ by simp only [φ, dif_pos hw]
    have hφs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ x := Manifold.contMDiffWithinAt_opens_iff.2
      ((hf.comp x contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq hφ)
    refine ⟨φ, hφs, Subtype.ext (hφ.self_of_nhds.trans hfx), ?_, ?_⟩
    · filter_upwards [hφ, continuous_subtype_val.continuousAt.eventually hfr] with w h1 h2
      rw [← h1] at h2
      exact h2.imp (fun h ↦ Subtype.ext h.symm) Matched.symm
    · refine .of_comp_left (g := Subtype.val) (o.restrictOpens_preserves O (φ x)) ?_
        (hval _) (hφs.mdifferentiableAt (by simp))
      exact (hfo.comp (o.restrictOpens_preserves O x) (hf.mdifferentiableAt (by simp))
        (hval _)).congr_of_eventuallyEq (hφ.mono fun _ h ↦ h.symm)
  have hcl : IsClosed {p : O × O | Matched b A p.1 p.2} := isClosed_matched hb
  have hW : ∀ x : O, ∃ W ∈ 𝓝 x, ∀ y ∈ W, ∀ z ∈ W, r y z → y = z := fun x ↦ by
    have h := hcl.isOpen_compl.mem_nhds (show (x, x) ∈ _ from fun h ↦ h.ne hd rfl)
    rw [nhds_prod_eq, Filter.mem_prod_self_iff] at h
    obtain ⟨W, hW, h⟩ := h
    exact ⟨W, hW, fun y hy z hz hyz ↦ hyz.resolve_right (h (mk_mem_prod hy hz))⟩
  obtain ⟨_, _, hT2, hq0⟩ := Manifold.exists_isManifold_quotient (isClosed_diagonal.union hcl) hW
    fun x y h ↦ (hr x y h).imp fun φ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩
  obtain ⟨o', ho', -⟩ := Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph
    (by simp) (o.restrictOpens O) hq0 Quotient.mk_surjective fun x y h ↦
    (hr x y (Quotient.exact h)).imp fun φ h ↦ ⟨h.2.1, h.2.2.1.mono fun _ ↦ Quotient.sound,
      h.1.mdifferentiableAt (by simp), h.2.2.2⟩
  have hO : ConnectedSpace O := isConnected_iff_connectedSpace.1 hcon
  obtain ⟨x₀⟩ := hO.toNonempty
  let q : N → Quotient r := fun x ↦ if h : x ∈ O then ⟦⟨x, h⟩⟧ else ⟦x₀⟧
  have hq : ∀ x : O, q x = ⟦x⟧ := fun x ↦ dif_pos x.2
  have hqv : q ∘ Subtype.val = Quotient.mk r := funext hq
  have hmem : ∀ S : Set N, (∀ {x y}, Matched b A x y → y ∈ S → x ∈ S) → ∀ x ∈ outside b,
      q x ∈ q '' (S ∩ outside b) ↔ x ∈ S := fun S hS x hx ↦ by
    refine ⟨?_, fun h ↦ ⟨x, ⟨h, hx⟩, rfl⟩⟩
    rintro ⟨y, ⟨hyS, hy⟩, hyx⟩
    rcases Quotient.exact ((hq ⟨x, hx⟩).symm.trans (hyx.symm.trans (hq ⟨y, hy⟩))) with h | h
    · obtain rfl : x = y := congrArg Subtype.val h
      exact hyS
    · exact hS h hyS
  have hqd : ∀ x : O, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ q x := fun x ↦
    Manifold.isLocalDiffeomorphAt_of_comp_right (Manifold.isLocalDiffeomorph_subtype_val O x)
      (hqv ▸ hq0 x)
  refine ⟨Quotient r, _, _, ‹_›, q '' (K ∩ outside b), q '' (V ∩ outside b), q, o', hT2, ⟨?_⟩,
    Quotient.mk_surjective.connectedSpace continuous_quotient_mk', ⟨hb, hd, hA, hqd, ?_,
    fun x hx y hy ↦ ?_, hmem K fun h hy ↦ ?_, hmem V fun h hy ↦ ?_⟩, fun x hx ↦ ?_⟩
  · -- the outside of the unit balls is mapped onto the quotient
    have hC : IsCompact (⋃ s, b s '' ball 0 1)ᶜ := (isOpen_iUnion fun s ↦
      (hb s).isOpenEmbedding.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
    have hCO : (⋃ s, b s '' ball 0 1)ᶜ ⊆ outside b := compl_subset_compl.2 (iUnion_mono fun s ↦
      image_mono (closedBall_subset_ball one_half_lt_one))
    have hCO' := (IsInducing.subtypeVal (t := (O : Set N))).isCompact_preimage_iff
      (hCO.trans_eq Subtype.range_val.symm) |>.2 hC
    convert hCO'.image continuous_quotient_mk'
    refine (eq_univ_of_forall fun c ↦ ?_).symm
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective c
    by_cases hx : (x : N) ∈ (⋃ s, b s '' ball 0 1)ᶜ
    · exact ⟨x, hx, rfl⟩
    obtain ⟨s, z, hz, hzx⟩ := mem_iUnion.1 (not_not.1 hx)
    rw [mem_ball_zero_iff] at hz
    have h2 := lt_norm_of_mem_outside (hzx ▸ x.2)
    have hy : b (!s) (turn (cond s A.symm A) z) ∈ (⋃ s, b s '' ball 0 1)ᶜ := fun h ↦ by
      obtain ⟨s', w, hw, e⟩ := mem_iUnion.1 h
      obtain rfl := eq_of_chart_eq hd e
      rw [hinj _ e, mem_ball_zero_iff, norm_turn] at hw
      exact hw.not_ge ((one_le_inv₀ (one_half_pos.trans h2)).2 hz.le)
    exact ⟨⟨_, hCO hy⟩, hy, Quotient.sound (.inr (Matched.symm (matched_iff.2
      ⟨s, z, ⟨h2, hz.trans one_lt_two⟩, hzx.symm, rfl⟩)))⟩
  · refine eq_univ_of_forall fun c ↦ ?_
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective c
    exact ⟨x, x.2, hq x⟩
  · rw [hq ⟨x, hx⟩, hq ⟨y, hy⟩, Quotient.eq]
    exact or_congr_left Subtype.mk_eq_mk
  · obtain ⟨s, z, hz, rfl, rfl⟩ := matched_iff.1 h.symm
    have hB : (cond s A.symm A : Space ≃ₗᵢ[ℝ] Space) '' tripod = tripod := by
      cases s
      · exact hA
      · exact (congrArg _ hA).symm.trans (A.toEquiv.symm_image_image tripod)
    have hz' : z ∈ b s ⁻¹' K := hy
    rw [(hb s).preimage_web] at hz'
    have := turn_mem_tripod hB hz'
    rwa [← (hb !s).preimage_web] at this
  · obtain ⟨s, z, hz, rfl, rfl⟩ := matched_iff.1 h.symm
    have : z ∈ b s ⁻¹' V := hy
    rw [(hb s).preimage_vertices] at this
    exact absurd this (ne_zero_of_norm_mem hz)
  · refine (o.restrictOpens_preserves O ⟨x, hx⟩).of_comp_right ?_
      ((hqd ⟨x, hx⟩).mdifferentiableAt (by simp)) (hval _)
    rw [hqv]
    exact ho' _

end FurtherProofs.TightWeb

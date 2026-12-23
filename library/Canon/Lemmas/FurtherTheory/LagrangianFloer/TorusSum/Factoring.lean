/-
Representations of the connected sum that extend over a compression body.
-/
import Canon.TopologicalTheories.SkeinFloer.SplittingMarking
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.Halves

/-!
# Representations that extend over a compression body

A homomorphism from the group of `Σ# ∖ {w}` extends over a compression body without the line over `w`
exactly when its restriction to `Σ ∖ {z}` extends over the handlebody.
-/

open Set Topology FundamentalGroup
open FarTopology.SkeinFloer (inclusionMap)

noncomputable section

namespace FurtherTheory.LagrangianFloer.TorusSum

/-- A path-connected set stays path connected without a point if a neighbourhood of the point does. -/
theorem isPathConnected_diff_singleton {X : Type*} [TopologicalSpace X] [T1Space X] {U W : Set X} {z : X}
    (hU : IsPathConnected U) (hz : z ∈ U) (hWU : W ⊆ U) (hW : W ∈ 𝓝[U] z)
    (hW' : IsPathConnected (W \ {z})) : IsPathConnected (U \ {z}) := by
  obtain ⟨w, hw, hjoin⟩ := hW'
  refine ⟨w, ⟨hWU hw.1, hw.2⟩, fun {p} hp => ?_⟩
  obtain ⟨γ, hγ⟩ := hU.joinedIn p hp.1 z hz
  have hS : IsClosed {t | γ t = z} := isClosed_singleton.preimage γ.continuous
  have hne : {t | γ t = z}.Nonempty := ⟨1, γ.target⟩
  have ht₀ : sInf {t | γ t = z} ∈ {t | γ t = z} := hS.sInf_mem hne
  set t₀ := sInf {t | γ t = z}
  have hpos : 0 < t₀ := by
    refine (unitInterval.nonneg' (t := t₀)).lt_of_ne' fun h => hp.2 ?_
    have := ht₀
    rw [h] at this
    exact γ.source.symm.trans this
  have hbefore : ∀ t < t₀, γ t ∈ U \ {z} := fun t ht =>
    ⟨hγ t, fun h => notMem_of_lt_csInf' ht h⟩
  have hnhds : ∀ᶠ t in 𝓝 t₀, γ t ∈ W := by
    have h1 : Filter.Tendsto γ (𝓝 t₀) (𝓝[U] z) :=
      tendsto_nhdsWithin_iff.2 ⟨(congrArg 𝓝 ht₀) ▸ γ.continuous.tendsto t₀, .of_forall hγ⟩
    exact h1 hW
  obtain ⟨s, hs, hsW⟩ : ∃ s, s < t₀ ∧ γ s ∈ W := by
    have : (𝓝[<] t₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
    obtain ⟨s, h1, h2⟩ := ((hnhds.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[<] t₀, t < t₀)).exists
    exact ⟨s, h2, h1⟩
  refine ((hjoin ⟨hsW, (hbefore s hs).2⟩).mono (sdiff_subset_sdiff_left hWU)).trans ?_
  exact .symm ⟨(γ.subpath 0 s).cast γ.source.symm rfl, fun t =>
    VanKampen.subpath_mem_of_le γ unitInterval.nonneg' (fun t ht => hbefore t (ht.2.trans_lt hs)) t⟩

variable {Y : Type*} [TopologicalSpace Y] [T1Space Y] {b : ℂ × ℝ → Y} {U V : Set Y} {J : Set ℝ} {ε : ℝ}

/-- A path-connected set stays path connected without the centre of the ball if its part in the ball
does. -/
theorem isPathConnected_diff_centre (hb : IsOpenEmbedding b) (hU : IsPathConnected U) (h0 : b 0 ∈ U)
    (h : IsPathConnected {x | x ≠ 0 ∧ b x ∈ U}) : IsPathConnected (U \ {b 0}) := by
  refine isPathConnected_diff_singleton (W := range b ∩ U) hU h0 inter_subset_right
    (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hb.isOpen_range.mem_nhds ⟨0, rfl⟩))
      self_mem_nhdsWithin) ?_
  have : (range b ∩ U) \ {b 0} = b '' {x | x ≠ 0 ∧ b x ∈ U} := by
    ext y
    constructor
    · rintro ⟨⟨⟨x, rfl⟩, hx⟩, hx0⟩
      exact ⟨x, ⟨fun h => hx0 (congrArg b h), hx⟩, rfl⟩
    · rintro ⟨x, ⟨hx0, hx⟩, rfl⟩
      exact ⟨⟨⟨x, rfl⟩, hx⟩, hb.injective.ne hx0⟩
  rw [this]
  exact h.image hb.continuous

omit [TopologicalSpace Y] [T1Space Y] in
/-- The two parts of the ball fit the two halves of the interval. -/
theorem IsHalf.fits (hJ : IsHalf ε J) (hU : ∀ x, b x ∈ U ↔ 0 ≤ ε * x.2) : Fits b U J := fun x hx => by
  rw [hJ.torusBall_mem_iff, hU]
  have : (evert x).2 = (Complex.normSq x.1 + x.2 ^ 2)⁻¹ * x.2 := rfl
  rw [this, mul_left_comm, mul_nonneg_iff_of_pos_left (inv_pos.2 (normSq_add_sq_pos hx))]

/-- A homomorphism from the fundamental group of the handlebody without `z` extends over `z`. -/
theorem exists_monoidHom_handlebody (hb : IsOpenEmbedding b) (hJ : IsHalf ε J)
    (hU : ∀ x, b x ∈ U ↔ 0 ≤ ε * x.2) [PathConnectedSpace ↥(U \ {b 0})] {H : Type*} [Group H]
    (f : FundamentalGroup _ (nearBall hb (hJ.fits hU) hJ.half_mem) →* H) :
    ∃ k : FundamentalGroup U _ →* H, k.comp (inclusionMap sdiff_subset _) = f := by
  let i : C(↥(U \ {b 0}), U) := ⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩
  let j : C({x | b x ∈ U}, U) := ⟨fun x => ⟨b x, x.2⟩, (hb.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hi0 : range i = Subtype.val ⁻¹' {b 0}ᶜ := by
    ext y
    exact ⟨fun ⟨y', hy⟩ => hy ▸ y'.2.2, fun hy => ⟨⟨y, y.2, hy⟩, rfl⟩⟩
  have hi : IsOpenEmbedding i :=
    ⟨.inclusion sdiff_subset, hi0 ▸ isClosed_singleton.isOpen_compl.preimage continuous_subtype_val⟩
  have hj : IsOpenEmbedding j := by
    refine ⟨.of_comp (map_continuous _) continuous_subtype_val (hb.isEmbedding.comp .subtypeVal), ?_⟩
    have : range j = Subtype.val ⁻¹' range b := by
      ext y
      exact ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩,
        fun ⟨x, hx⟩ => ⟨⟨x, show b x ∈ U from hx ▸ y.2⟩, Subtype.ext hx⟩⟩
    rw [this]
    exact hb.isOpen_range.preimage continuous_subtype_val
  have h0 : b 0 ∈ U := (hU 0).2 (by simp)
  have hij : range i ∪ range j = univ := eq_univ_of_forall fun y => by
    by_cases hy : (y : Y) = b 0
    · exact .inr ⟨⟨0, h0⟩, Subtype.ext hy.symm⟩
    · exact .inl (hi0 ▸ hy)
  have hK : {x | b x ∈ U} = {x | 0 ≤ ε * x.2} := Set.ext hU
  have hs : IsSimplyConnected (range i ∩ range j) := by
    have : range i ∩ range j = j '' (Subtype.val ⁻¹' {x | x ≠ 0 ∧ 0 ≤ ε * x.2}) := by
      rw [hi0]
      ext y
      constructor
      · rintro ⟨hy, x, rfl⟩
        exact ⟨x, ⟨fun h => hy (congrArg b h), (hU _).1 x.2⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hb.injective.ne hx.1, x, rfl⟩
    rw [this, hj.isEmbedding.isSimplyConnected_image]
    exact isSimplyConnected_preimage_val (fun x hx => (hU x).2 hx.2) (isSimplyConnected_halfSpace hJ.1)
  have : PathConnectedSpace {x | b x ∈ U} := by
    rw [hK]
    refine isPathConnected_iff_pathConnectedSpace.1 (Convex.isPathConnected ?_ ⟨0, by simp⟩)
    exact convex_halfSpace_ge (f := fun x : ℂ × ℝ => ε * x.2)
      ⟨fun x y => mul_add _ _ _, fun c x => mul_left_comm _ _ _⟩ 0
  obtain ⟨k, ⟨hk, -⟩, -⟩ := existsUnique_monoidHom_of_isOpenEmbedding hi hj hij hs
    (a := nearBall hb (hJ.fits hU) hJ.half_mem) (b := ⟨ballPoint, ballPoint_mem (hJ.fits hU) hJ.half_mem⟩)
    rfl rfl f 1
  refine ⟨k, ?_⟩
  rw [← hk]
  exact MonoidHom.ext fun p => congrArg k (mapOfEq_rfl_apply i p).symm

/-- The representations that extend over a compression body, with the base point near the ball. -/
theorem exists_eq_comp_iff_nearBall (hb : IsOpenEmbedding b) (hV : Fits b V {1 / 2}) (hJ : IsHalf ε J)
    (hU : ∀ x, b x ∈ U ↔ 0 ≤ ε * x.2) (hVU : V ⊆ U) [PathConnectedSpace ↥(V \ {b 0})]
    [PathConnectedSpace ↥(U \ {b 0})] {H : Type*} [Group H]
    (ρ : FundamentalGroup _ (inclusion b V {1 / 2} (nearBall hb hV rfl)) →* H) :
    (∃ σ : FundamentalGroup (part b U J) _ →* H, ρ = σ.comp
      (inclusionMap (part_mono b hVU (singleton_subset_iff.2 hJ.half_mem)) _)) ↔
    ∃ σ : FundamentalGroup U _ →* H,
      ρ.comp (FundamentalGroup.map (inclusion b V {1 / 2}) _) =
        σ.comp (inclusionMap (sdiff_subset.trans hVU) _) := by
  have hfit := hJ.fits hU
  let ι := inclusionMap (part_mono b hVU (singleton_subset_iff.2 hJ.half_mem))
    (inclusion b V {1 / 2} (nearBall hb hV rfl))
  let κ : FundamentalGroup _ (nearBall hb hV rfl) →* FundamentalGroup _ (nearBall hb hfit hJ.half_mem) :=
    inclusionMap (sdiff_subset_sdiff_left hVU) (nearBall hb hV rfl)
  have h1 : ∀ p, ι (FundamentalGroup.map (inclusion b V {1 / 2}) (nearBall hb hV rfl) p) =
      FundamentalGroup.map (inclusion b U J) (nearBall hb hfit hJ.half_mem) (κ p) := fun p => by
    obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    rfl
  have h2 : ∀ p, inclusionMap (sdiff_subset.trans hVU) (nearBall hb hV rfl) p =
      inclusionMap sdiff_subset (nearBall hb hfit hJ.half_mem) (κ p) := fun p => by
    obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    rfl
  have h3 : ∀ l, ι (gridClass hb hV rfl (fromPath (.mk l))) =
      gridClass hb hfit hJ.half_mem (fromPath (.mk l)) := fun l =>
    (congrArg ι (mapOfEq_fromPath _ (gridInclusion_gridBase hb hV rfl) l)).trans
      (mapOfEq_fromPath _ (gridInclusion_gridBase hb hfit hJ.half_mem) l).symm
  constructor
  · rintro ⟨σ, rfl⟩
    obtain ⟨k, hk⟩ := exists_monoidHom_handlebody hb hJ hU
      (σ.comp (FundamentalGroup.map (inclusion b U J) (nearBall hb hfit hJ.half_mem)))
    exact ⟨k, MonoidHom.ext fun p => (congrArg σ (h1 p)).trans
      ((DFunLike.congr_fun hk (κ p)).symm.trans (congrArg k (h2 p)).symm)⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨k, hk, hx, hy⟩ := exists_monoidHom_half hb hfit hJ
      (σ.comp (inclusionMap sdiff_subset (nearBall hb hfit hJ.half_mem)))
      (ρ (gridClass hb hV rfl (fromPath (.mk rowLoop))))
      (ρ (gridClass hb hV rfl (fromPath (.mk columnLoop))))
    exact ⟨k, (existsUnique_monoidHom_surface hb hV _ _ _).unique ⟨rfl, rfl, rfl⟩
      ⟨MonoidHom.ext fun p => (congrArg k (h1 p)).trans ((DFunLike.congr_fun hk (κ p)).trans
        ((congrArg σ (h2 p)).symm.trans (DFunLike.congr_fun hσ p).symm)),
        (congrArg k (h3 _)).trans hx, (congrArg k (h3 _)).trans hy⟩⟩

/-- Whether a homomorphism factors through an induced map does not depend on the base point. -/
theorem exists_eq_comp_map_iff {A B H : Type*} [TopologicalSpace A] [TopologicalSpace B] [Group H]
    (f : C(A, B)) {a a' : A} (q : Path a a') (φ : FundamentalGroup A a' →* H) :
    (∃ σ : FundamentalGroup B (f a') →* H, φ = σ.comp (FundamentalGroup.map f a')) ↔
      ∃ σ : FundamentalGroup B (f a) →* H,
        φ.comp (fundamentalGroupMulEquivOfPath q).toMonoidHom = σ.comp (FundamentalGroup.map f a) := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ.comp (fundamentalGroupMulEquivOfPath (q.map f.continuous)).toMonoidHom,
      MonoidHom.ext fun p => congrArg σ (map_fundamentalGroupMulEquivOfPath f q p)⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨σ.comp (fundamentalGroupMulEquivOfPath (q.map f.continuous)).symm.toMonoidHom,
      MonoidHom.ext fun p => ?_⟩
    obtain ⟨p, rfl⟩ := (fundamentalGroupMulEquivOfPath q).surjective p
    refine (DFunLike.congr_fun hσ p).trans (congrArg σ ?_)
    rw [map_fundamentalGroupMulEquivOfPath]
    exact (MulEquiv.symm_apply_apply _ _).symm

/-- **The representations that extend over a compression body.**  A homomorphism from the group of
`Σ# ∖ {w}` extends over a compression body without the line over `w` exactly when its restriction to
`Σ ∖ {z}` extends over the handlebody. -/
theorem exists_eq_comp_iff (hb : IsOpenEmbedding b) (hV : ∀ x, b x ∈ V ↔ x.2 = 0) (hJ : IsHalf ε J)
    (hU : ∀ x, b x ∈ U ↔ 0 ≤ ε * x.2) (hVU : V ⊆ U) [PathConnectedSpace ↥(V \ {b 0})]
    [PathConnectedSpace ↥(U \ {b 0})] (y : ↥(V \ {b 0})) {H : Type*} [Group H]
    (ρ : FundamentalGroup _ (inclusion b V {1 / 2} y) →* H) :
    (∃ σ : FundamentalGroup (part b U J) _ →* H, ρ = σ.comp
      (inclusionMap (part_mono b hVU (singleton_subset_iff.2 hJ.half_mem)) _)) ↔
    ∃ σ : FundamentalGroup U _ →* H,
      ρ.comp (FundamentalGroup.map (inclusion b V {1 / 2}) _) =
        σ.comp (inclusionMap (sdiff_subset.trans hVU) _) := by
  let q := PathConnectedSpace.somePath (nearBall hb (fits_surface hV) rfl) y
  have h1 := exists_eq_comp_map_iff (⟨Set.inclusion (part_mono b hVU (singleton_subset_iff.2
    hJ.half_mem)), continuous_inclusion _⟩ : C(part b V {1 / 2}, part b U J))
    (q.map (inclusion b V {1 / 2}).continuous) ρ
  have h2 := exists_eq_comp_map_iff (⟨Set.inclusion (sdiff_subset.trans hVU), continuous_inclusion _⟩ :
    C(↥(V \ {b 0}), U)) q (ρ.comp (FundamentalGroup.map (inclusion b V {1 / 2}) y))
  refine h1.trans ((exists_eq_comp_iff_nearBall hb (fits_surface hV) hJ hU hVU _).trans
    (.trans ?_ h2.symm))
  have : (ρ.comp (FundamentalGroup.map (inclusion b V {1 / 2}) y)).comp
      (fundamentalGroupMulEquivOfPath q).toMonoidHom =
      (ρ.comp (fundamentalGroupMulEquivOfPath (q.map (inclusion b V {1 / 2}).continuous)).toMonoidHom).comp
        (FundamentalGroup.map (inclusion b V {1 / 2}) _) :=
    MonoidHom.ext fun p => congrArg ρ (map_fundamentalGroupMulEquivOfPath _ q p)
  rw [this]
  exact Iff.rfl

end FurtherTheory.LagrangianFloer.TorusSum

end

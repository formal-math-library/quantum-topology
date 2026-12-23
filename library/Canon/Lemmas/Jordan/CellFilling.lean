/-
Maps of Jordan cells whose innermost level curves fill in.
-/
import Canon.Lemmas.Jordan.CirclePartition
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Topology.DiffOfCollar

/-!
# Fillings of Jordan curves

A map of the plane fills a Jordan curve in a set when it extends from the curve over the cell into
that set. Let finitely many disjoint Jordan curves carry the level `t` of a function on the cell
of one of them, `J`, and let the map send the level into `S` and the two sides into `lo` and `hi`.
If `J` does not fill in `S`, a curve of minimal cell among those that do not fill in `S` has
only curves that fill inside it; their outermost cells leave a connected rest, which lies on one
side, so the curve fills in `lo` or in `hi`.

## Main definitions

* `Jordan.HasFilling`: the extension over the cell.

## Main results

* `Jordan.IsJordanCurve.isPreconnected_diff_cell`: cells do not separate.
* `Jordan.exists_hasFilling_side`: the curve that fills on one side.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Function Topology

noncomputable section

namespace Jordan

variable {M : Type*} [TopologicalSpace M]

/-- The map `a` extends from the curve `J` over its cell into `S`. -/
def HasFilling (a : ℂ → M) (J : Set ℂ) (S : Set M) : Prop :=
  ∃ F : ℂ → M, ContinuousOn F (cell J) ∧ MapsTo F (cell J) S ∧ EqOn F a J

/-- A filling is one in every larger set. -/
theorem HasFilling.mono {a : ℂ → M} {J : Set ℂ} {S T : Set M} (h : HasFilling a J S)
    (hST : S ⊆ T) : HasFilling a J T :=
  let ⟨F, hF, hFS, hFa⟩ := h
  ⟨F, hF, fun _ hx => hST (hFS hx), hFa⟩

/-- A homeomorphism of the plane carries the cell of a Jordan curve onto a round disc. -/
theorem IsJordanCurve.exists_homeomorph_cell_closedBall {J : Set ℂ} (hJ : IsJordanCurve J) :
    ∃ Ψ : ℂ ≃ₜ ℂ, Ψ '' cell J = closedBall 0 1 := by
  classical
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  obtain ⟨f, hf, -, hfr⟩ := exists_isEmbedding_closedBall hγ hinj
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℂ, ∀ z : closedBall (0 : ℂ) 1, H z = f z :=
    ⟨fun z => if h : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, h⟩ else 0, fun z => dif_pos z.2⟩
  have hc : ContinuousOn H (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.continuous.congr fun z => (hH z).symm
  have hi : InjOn H (closedBall 0 1) := fun x hx y hy h => by
    rw [hH ⟨x, hx⟩, hH ⟨y, hy⟩] at h
    exact congrArg Subtype.val (hf.injective h)
  have himg : H '' closedBall 0 1 = cell (range γ) := by
    rw [← hfr, image_eq_range]
    exact congrArg range (funext hH)
  obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hc).isBounded
    |>.subset_ball_lt 1 0
  obtain ⟨Ψ, -, hΨ⟩ := exists_homeomorph_image_ball one_pos hR.1 hc hi
    (fun z hz => hR.2 (mem_image_of_mem H hz))
  refine ⟨Ψ, ?_⟩
  have hcl : closure (H '' ball 0 1) = H '' closedBall 0 1 := by
    refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hc).isClosed) ?_
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact (hc.mono (closure_ball (0 : ℂ) one_ne_zero).le).image_closure
  rw [← himg, ← hcl, Ψ.image_closure, hΨ, closure_ball (0 : ℂ) one_ne_zero]

/-- A cell in a connected open set leaves it connected. -/
theorem IsJordanCurve.isPreconnected_diff_cell {U J : Set ℂ} (hJ : IsJordanCurve J)
    (hU : IsOpen U) (hUc : IsPreconnected U) (hsub : cell J ⊆ U) :
    IsPreconnected (U \ cell J) := by
  obtain ⟨Ψ, hΨ⟩ := hJ.exists_homeomorph_cell_closedBall
  have hopen : IsOpen (Ψ '' U) := Ψ.isOpenMap _ hU
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hopen
    (hΨ ▸ image_mono hsub)
  rw [thickening_closedBall hδ zero_le_one] at hthick
  have hann : IsPreconnected (ball (0 : ℂ) (δ + 1) \ closedBall 0 1) := by
    have : ball (0 : ℂ) (δ + 1) \ closedBall 0 1 =
        (fun p : ℝ × Circle => (p.1 : ℂ) * p.2) '' (Ioo 1 (δ + 1) ×ˢ univ) := by
      ext z
      simp only [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, mem_image,
        mem_prod, mem_univ, and_true, mem_Ioo, Prod.exists]
      refine ⟨fun h => ?_, ?_⟩
      · have hz : z ≠ 0 := fun e => by
          have := h.2
          rw [e, norm_zero] at this
          exact zero_le_one.not_gt this
        refine ⟨‖z‖, ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hz])⟩, ⟨h.2, h.1⟩, ?_⟩
        show (‖z‖ : ℂ) * (z / ‖z‖) = z
        field_simp [norm_ne_zero_iff.2 hz]
      · rintro ⟨r, w, ⟨h1, h2⟩, rfl⟩
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (zero_le_one.trans h1.le)]
        exact ⟨h2, h1⟩
    rw [this]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
      (Continuous.continuousOn (by fun_prop))
  have hmain : IsPreconnected (Ψ '' U \ Ψ '' cell J) := by
    rw [hΨ]
    refine (hUc.image Ψ Ψ.continuous.continuousOn).diff_of_collar (O := ball 0 (δ + 1))
      isOpen_ball ?_ hann (sdiff_subset_sdiff_left hthick) fun z hz => ?_
    · rw [isClosed_closedBall.closure_eq]
      exact closedBall_subset_ball (lt_add_of_pos_left _ hδ)
    · by_cases h : z ∈ closedBall (0 : ℂ) 1
      exacts [Or.inl h, Or.inr ⟨hz.1, h⟩]
  rw [← image_sdiff Ψ.injective] at hmain
  have := hmain.image Ψ.symm Ψ.symm.continuous.continuousOn
  simpa [image_image] using this

/-- Finitely many disjoint cells in a connected open set leave it connected. -/
theorem isPreconnected_diff_cells {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {𝒞 : Set (Set ℂ)} (hfin : 𝒞.Finite) (hC : ∀ C ∈ 𝒞, IsJordanCurve C)
    (hsub : ∀ C ∈ 𝒞, cell C ⊆ U) (hd : 𝒞.PairwiseDisjoint cell) :
    IsPreconnected (U \ ⋃ C ∈ 𝒞, cell C) := by
  induction 𝒞, hfin using Set.Finite.induction_on with
  | empty => simpa using hUc
  | @insert C 𝒞 hCn hfin ih =>
    have ih' := ih (fun D hD => hC D (mem_insert_of_mem C hD))
      (fun D hD => hsub D (mem_insert_of_mem C hD)) (hd.subset (subset_insert C 𝒞))
    have hcl : IsClosed (⋃ D ∈ 𝒞, cell D) :=
      hfin.isClosed_biUnion fun D hD => (hC D (mem_insert_of_mem C hD)).isCompact_cell.isClosed
    have hdisj : cell C ⊆ U \ ⋃ D ∈ 𝒞, cell D := fun z hz => ⟨hsub C (mem_insert C 𝒞) hz, by
      simp only [mem_iUnion, not_exists]
      intro D hD hzD
      exact (hd (mem_insert C 𝒞) (mem_insert_of_mem C hD) fun h => hCn (h ▸ hD)).le_bot ⟨hz, hzD⟩⟩
    have := (hC C (mem_insert C 𝒞)).isPreconnected_diff_cell (hU.sdiff hcl) ih' hdisj
    rwa [sdiff_sdiff, union_comm, ← biUnion_insert] at this

/-- Of two disjoint Jordan curves neither of which meets the cell of the other, the cells are
disjoint. -/
theorem IsJordanCurve.disjoint_cell {J K : Set ℂ} (hJ : IsJordanCurve J) (hK : IsJordanCurve K)
    (hJK : Disjoint J (cell K)) (hKJ : Disjoint K (cell J)) : Disjoint (cell J) (cell K) := by
  refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩, hJK⟩
  · refine disjoint_left.2 fun z hzJ hzK => ?_
    have hsub : inside J ⊆ inside K := subset_inside_of_isPreconnected
      hJ.isConnected_inside.isPreconnected
      (disjoint_left.2 fun w hw hwK => hKJ.le_bot ⟨hwK, inside_subset_cell J hw⟩) hzJ hzK
    obtain ⟨x, hx⟩ := hJ.nonempty
    refine hJK.le_bot ⟨hx, ?_⟩
    rw [hK.cell_eq_closure]
    have : x ∈ closure (inside J) := hJ.cell_eq_closure ▸ subset_cell J hx
    exact closure_mono hsub this
  · exact disjoint_left.2 fun z hzJ hzK => hKJ.le_bot ⟨hzK, inside_subset_cell J hzJ⟩

/-- Disjoint curves have outermost ones, whose cells are disjoint and cover all the cells. -/
theorem exists_outermost {𝒲 : Set (Set ℂ)} (hfin : 𝒲.Finite)
    (hC : ∀ C ∈ 𝒲, IsJordanCurve C) (hd : 𝒲.PairwiseDisjoint id) :
    ∃ ℐ ⊆ 𝒲, ℐ.PairwiseDisjoint cell ∧ ∀ C ∈ 𝒲, ∃ D ∈ ℐ, cell C ⊆ cell D := by
  refine ⟨{C ∈ 𝒲 | ∀ D ∈ 𝒲, D ≠ C → Disjoint C (cell D)}, sep_subset _ _,
    fun C hC' D hD' hne => (hC C hC'.1).disjoint_cell (hC D hD'.1) (hC'.2 D hD'.1 hne.symm)
      (hD'.2 C hC'.1 hne), fun C hCW => ?_⟩
  obtain ⟨D, ⟨hDW, hCD⟩, hmax⟩ := (hfin.subset (sep_subset 𝒲 fun D => cell C ⊆ cell D))
    |>.exists_maximalFor cell _ ⟨C, hCW, Subset.rfl⟩
  refine ⟨D, ⟨hDW, fun E hE hne => disjoint_left.2 fun z hzD hzE => ?_⟩, hCD⟩
  have hin : cell D ⊆ inside E := (hC E hE).cell_subset_inside_of_mem (hC D hDW)
    (hd hDW hE hne.symm) hzD hzE
  have hle : cell D ⊆ cell E := hin.trans (inside_subset_cell E)
  have := hmax ⟨hE, hCD.trans hle⟩ hle
  obtain ⟨y, hy⟩ := (hC E hE).nonempty
  exact (disjoint_inside E).le_bot ⟨hin (this (subset_cell E hy)), hy⟩

/-- Fillings of disjoint cells replace a map on them. -/
theorem exists_continuousOn_fillings {a : ℂ → M} {K : Set ℂ} (hK : IsClosed K)
    (ha : ContinuousOn a K) {ℐ : Set (Set ℂ)} (hfin : ℐ.Finite)
    (hC : ∀ C ∈ ℐ, IsJordanCurve C) (hd : ℐ.PairwiseDisjoint cell) {S T : Set M}
    (hfill : ∀ C ∈ ℐ, HasFilling a C S) (hST : S ⊆ T)
    (hT : ∀ z ∈ K, z ∉ ⋃ C ∈ ℐ, cell C → a z ∈ T) :
    ∃ F : ℂ → M, ContinuousOn F K ∧ MapsTo F K T ∧
      EqOn F a (K \ ⋃ C ∈ ℐ, inside C) := by
  classical
  choose Φ hΦc hΦS hΦa using hfill
  set F : ℂ → M := fun z => if h : ∃ C ∈ ℐ, z ∈ cell C then Φ h.choose h.choose_spec.1 z else a z
  have hFC : ∀ C (hC' : C ∈ ℐ), ∀ z ∈ cell C, F z = Φ C hC' z := by
    intro C hC' z hz
    have h : ∃ C ∈ ℐ, z ∈ cell C := ⟨C, hC', hz⟩
    have he : h.choose = C := by
      by_contra hne
      exact (hd h.choose_spec.1 hC' hne).le_bot ⟨h.choose_spec.2, hz⟩
    simp only [F, dif_pos h]
    congr 1
  have hFA : EqOn F a (K \ ⋃ C ∈ ℐ, inside C) := by
    rintro z ⟨hz, hzU⟩
    by_cases h : ∃ C ∈ ℐ, z ∈ cell C
    · obtain ⟨C, hC', hzC⟩ := h
      rw [hFC C hC' z hzC]
      exact hΦa C hC' (hzC.resolve_left fun hzi => hzU (mem_biUnion hC' hzi))
    · simp only [F, dif_neg h]
  refine ⟨F, ?_, fun z hz => ?_, hFA⟩
  · have : K ⊆ (K \ ⋃ C ∈ ℐ, inside C) ∪ ⋃ C ∈ ℐ, cell C := fun z hz => by
      by_cases h : z ∈ ⋃ C ∈ ℐ, inside C
      · exact Or.inr (iUnion₂_mono (fun C _ => inside_subset_cell C) h)
      · exact Or.inl ⟨hz, h⟩
    refine ContinuousOn.mono ?_ this
    refine ((ha.mono sdiff_subset).congr hFA).union_of_isClosed ?_
      (hK.sdiff (isOpen_biUnion fun C hC' => (hC C hC').isOpen_inside))
      (hfin.isClosed_biUnion fun C hC' => (hC C hC').isCompact_cell.isClosed)
    rw [biUnion_eq_iUnion]
    have : Finite ℐ := hfin.to_subtype
    exact (locallyFinite_of_finite _).continuousOn_iUnion
      (fun C => (hC C C.2).isCompact_cell.isClosed)
      fun C => (hΦc C C.2).congr (hFC C C.2)
  · by_cases h : ∃ C ∈ ℐ, z ∈ cell C
    · obtain ⟨C, hC', hzC⟩ := h
      rw [hFC C hC' z hzC]
      exact hST (hΦS C hC' hzC)
    · simp only [F, dif_neg h]
      exact hT z hz (by simpa using h)

/-- **The curve that fills on one side.** -/
theorem exists_hasFilling_side {a : ℂ → M} {g : ℂ → ℝ} {t : ℝ} {J : Set ℂ}
    (ha : ContinuousOn a (cell J)) (hg : ContinuousOn g (cell J)) {𝒞 : Set (Set ℂ)}
    (hfin : 𝒞.Finite) (hC : ∀ C ∈ 𝒞, IsJordanCurve C) (hd : 𝒞.PairwiseDisjoint id)
    (hJ : J ∈ 𝒞) (hlev : ∀ z ∈ cell J, g z = t → z ∈ ⋃₀ 𝒞)
    (hgC : ∀ C ∈ 𝒞, ∀ z ∈ C, g z = t) {S lo hi : Set M}
    (hlo : ∀ z ∈ cell J, g z ≤ t → a z ∈ lo) (hhi : ∀ z ∈ cell J, t ≤ g z → a z ∈ hi)
    (hSlo : S ⊆ lo) (hShi : S ⊆ hi) (hnot : ¬HasFilling a J S) :
    ∃ C ∈ 𝒞, cell C ⊆ cell J ∧ ¬HasFilling a C S ∧
      (HasFilling a C lo ∨ HasFilling a C hi) := by
  classical
  -- a curve of least cell without filling
  obtain ⟨C₀, ⟨hC₀, hC₀J, hC₀n⟩, hmin⟩ :=
    (hfin.subset (sep_subset 𝒞 fun C => cell C ⊆ cell J ∧ ¬HasFilling a C S)).exists_minimalFor
      cell _ ⟨J, hJ, Subset.rfl, hnot⟩
  have hjc := hC C₀ hC₀
  -- curves in its cell fill
  set 𝒲 : Set (Set ℂ) := {C ∈ 𝒞 | C ⊆ inside C₀} with h𝒲
  have hW : ∀ C ∈ 𝒲, cell C ⊆ inside C₀ ∧ HasFilling a C S := by
    rintro C ⟨hC𝒞, hCin⟩
    obtain ⟨x, hx⟩ := (hC C hC𝒞).nonempty
    have hne : C ≠ C₀ := fun h => (disjoint_inside C₀).le_bot ⟨hCin hx, h ▸ hx⟩
    have hsub : cell C ⊆ inside C₀ := hjc.cell_subset_inside_of_mem (hC C hC𝒞)
      (hd hC𝒞 hC₀ hne) hx (inside_subset_cell C₀ (hCin hx))
    refine ⟨hsub, by_contra fun h => ?_⟩
    have hle : cell C ⊆ cell C₀ := hsub.trans (inside_subset_cell C₀)
    have := hmin ⟨hC𝒞, hle.trans hC₀J, h⟩ hle
    obtain ⟨y, hy⟩ := hjc.nonempty
    exact (disjoint_inside C₀).le_bot ⟨hsub (this (subset_cell C₀ hy)), hy⟩
  have h𝒲fin : 𝒲.Finite := hfin.subset (sep_subset 𝒞 _)
  -- the outermost ones
  obtain ⟨ℐ, hℐW, hℐd, hcovW⟩ := exists_outermost h𝒲fin (fun C hC' => hC C hC'.1)
    (hd.subset (sep_subset 𝒞 _))
  have hℐfin : ℐ.Finite := h𝒲fin.subset hℐW
  -- the rest lies on one side
  set D := inside C₀ \ ⋃ C ∈ ℐ, cell C
  have hDc : IsPreconnected D := isPreconnected_diff_cells hjc.isOpen_inside
    hjc.isConnected_inside.isPreconnected hℐfin (fun C hC' => hC C (hℐW hC').1)
    (fun C hC' => (hW C (hℐW hC')).1) hℐd
  have hDt : ∀ z ∈ D, g z ≠ t := by
    rintro z ⟨hz, hzU⟩ hzt
    obtain ⟨C, hC𝒞, hzC⟩ := hlev z (hC₀J (inside_subset_cell C₀ hz)) hzt
    have hne : C ≠ C₀ := fun h => (disjoint_inside C₀).le_bot ⟨hz, h ▸ hzC⟩
    have hCW : C ∈ 𝒲 := ⟨hC𝒞, subset_inside_of_isPreconnected (hC C hC𝒞).isPreconnected
      (hd hC𝒞 hC₀ hne) hzC hz⟩
    obtain ⟨E, hE, hCE⟩ := hcovW C hCW
    exact hzU (mem_biUnion hE (hCE (subset_cell C hzC)))
  have hside : (∀ z ∈ D, g z < t) ∨ ∀ z ∈ D, t < g z := by
    by_contra! h
    obtain ⟨⟨y, hy, hyt⟩, z, hz, hzt⟩ := h
    obtain ⟨w, hw, hwt⟩ := hDc.intermediate_value hz hy
      (hg.mono fun x hx => hC₀J (inside_subset_cell C₀ hx.1)) ⟨hzt, hyt⟩
    exact hDt w hw hwt
  -- the map with the fillings
  have hmaps : ∀ T, S ⊆ T → (∀ z ∈ D ∪ C₀, a z ∈ T) → HasFilling a C₀ T := by
    intro T hST hT
    obtain ⟨F, hF, hFT, hFa⟩ := exists_continuousOn_fillings hjc.isCompact_cell.isClosed
      (ha.mono hC₀J) hℐfin (fun C hC' => hC C (hℐW hC').1) hℐd
      (fun C hC' => (hW C (hℐW hC')).2) hST fun z hz hzU =>
        hT z (hz.imp (fun h => ⟨h, hzU⟩) id)
    refine ⟨F, hF, hFT, fun z hz => hFa ⟨subset_cell C₀ hz, ?_⟩⟩
    simp only [mem_iUnion, not_exists]
    exact fun C hC' hzC => (disjoint_inside C₀).le_bot
      ⟨(hW C (hℐW hC')).1 (inside_subset_cell C hzC), hz⟩
  refine ⟨C₀, hC₀, hC₀J, hC₀n, hside.imp (fun h => hmaps lo hSlo ?_) fun h => hmaps hi hShi ?_⟩
  · rintro z (hz | hz)
    exacts [hlo z (hC₀J (inside_subset_cell C₀ hz.1)) (h z hz).le,
      hlo z (hC₀J (subset_cell C₀ hz)) (hgC C₀ hC₀ z hz).le]
  · rintro z (hz | hz)
    exacts [hhi z (hC₀J (inside_subset_cell C₀ hz.1)) (h z hz).le,
      hhi z (hC₀J (subset_cell C₀ hz)) (hgC C₀ hC₀ z hz).ge]

end Jordan
